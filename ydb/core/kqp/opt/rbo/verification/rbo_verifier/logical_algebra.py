"""Compute one logical bag signature or a fact about one producer.

Every invocation has its own row variables and derived facts. An input fact
or a summary of unstable arithmetic has its own return type and cannot act as
a complete result. Pairwise comparison belongs to logical_congruence.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from enum import Enum
from typing import Mapping, NamedTuple

from . import decimal, join_padding, window_lookup
from .aggregate_inputs import fold_argument_deduplication
from .aggregate_stability import common_rounded_integer, power_of_two_divisor, stable_decimal_sum
from .aggregate_types import order_independent_reduction
from .analysis import closed_single_pick
from .bounds import (
    RowBound, column_decimal_abs_sum, column_integer_range, column_text_limit, requires_value, table_dependencies,
    table_key_row_bounds, table_rows,
)
from .group_cardinality import singleton_numbered_group
from .ir import (
    Aggregate, AggregateTrait, Column, EmptySource, ExistsSubplan, Expr, Filter, InSubplan,
    Join, Limit, MarkJoin, OuterBind, Project, ScalarSubplan, Scan, Snapshot, SnapshotError, Sort,
    UnionAll, WINDOW_FRAME_KINDS, WINDOW_KINDS, WINDOW_PARTITION_KINDS,
    _closed_probe_input, _conjuncts, _plan_descendants, _total_probe_expression, checked_concat_corridor,
    expression_columns, has_bound_body, plan_node_inputs, snapshot_expressions,
)
from .join import Payload, Retain, shape
from .logical_premises import GroupPremises, InitialInputs, RecordedInputs
from .logical_reductions import GroupKind, GroupReductions, MomentSummary, ReductionScope, ScheduledReductions
from .logical_terms import (
    FALSE, LogicalRows, LogicalTerms, OutsideAlgebra, ResultSignature, TRUE, UNFILTERED_TEXT,
    VOID_LITERAL,
)
from .row_cardinality import grouping_subset
from .selected_groups import SelectedGroups
from .types import (
    DOUBLE, FLOAT_TYPES, INTEGER_TYPES, REFLEXIVE_TYPES, STORED_TEXT_BYTES, STRING_TYPES,
    equality_comparison_compatible, integer_bounds, is_exact_group_type,
)


def _direct_membership(left, right):
    """The term algebra uses equality on the two original cell codes."""
    return (equality_comparison_compatible(left, right)
            and not decimal.is_type(left) and not decimal.is_type(right))


class SelectionRule(Enum):
    UNION_INPUTS = "filter_union_inputs"
    GROUP_KEYS = "selected_group_keys"


@dataclass(frozen=True, slots=True, kw_only=True)
class RewriteRules:
    """Optional normalizations. Trying a rule never establishes equality by itself."""

    scan_labels: Mapping[str, int] | None = None
    fold_distinct: bool = False
    fold_deviation: bool = False
    fold_partition_joins: bool = False
    selection: SelectionRule | None = None
    padding_consumers: Mapping[str, frozenset[str]] | None = None
    match_scalar_errors: bool = False
    pick_scalar: bool = False

    def required_columns(self, node_id: str) -> frozenset[str]:
        if self.padding_consumers is None:
            return frozenset()
        return self.padding_consumers.get(node_id, frozenset())


class _GroupInput(NamedTuple):
    node: Aggregate
    source: LogicalRows
    keys: frozenset[int]


def result_signature(snapshot: Snapshot, intern, *, before_evaluation: bool, row_bound: RowBound, schemas,
                     rules: RewriteRules = RewriteRules(),
                     premises: InitialInputs | RecordedInputs = RecordedInputs(),
                     joint_reductions: ScheduledReductions | None = None) -> ResultSignature:
    """Describe the complete result, or decline the structural proof."""
    if not before_evaluation and (joint_reductions is not None or premises != RecordedInputs()):
        raise OutsideAlgebra
    return _Algebra(
        snapshot, intern, before_evaluation=before_evaluation, row_bound=row_bound, schemas=schemas,
        rules=rules, premises=premises, joint_reductions=joint_reductions,
    ).result()


def picked_scalar_signature(snapshot, intern, *, row_bound, schemas):
    """Report the choice domain separately, even if the output loses a field."""
    algebra = _Algebra(snapshot, intern, before_evaluation=True, row_bound=row_bound, schemas=schemas,
                       rules=RewriteRules(pick_scalar=True))
    result = algebra.result()
    if algebra.picked_row is None:
        raise OutsideAlgebra
    return result, algebra.picked_row


def _producer(snapshot, row_bound, schemas):
    # A producer fact can never inherit a comparison's aliases, assumptions,
    # schedule pairing or facts about a consumer.
    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    return _Algebra(snapshot, intern, before_evaluation=True, row_bound=row_bound, schemas=schemas,
                    inputs_only=True)


def moment_summary(side, group: Aggregate, bound: RowBound) -> MomentSummary | None:
    """Classify numeric outputs in one pass over the group input, before any consumer."""
    try:
        return _producer(side.snapshot, bound, side.schemas).summarize(group)
    except OutsideAlgebra:
        return None


def input_cardinality_bound(snapshot: Snapshot, node: str, row_bound: RowBound, schemas, *,
                            checked_columns=(), group_columns=()) -> int | None:
    """Bound producer rows, rows per grouping tuple, or a checked prefix."""
    if checked_columns and group_columns:
        raise ValueError("a cardinality request must choose a checked prefix or a grouping tuple")
    try:
        return _producer(snapshot, row_bound, schemas).cardinality(node, checked_columns, group_columns)
    except OutsideAlgebra:
        return None


def _outer_join_fields(intern, kind, left, right, left_domain, right_domain, matches):
    """Name both relation instances and every padded output by its role.

    LEFT and RIGHT name the preserved input first. FULL and EXCLUSION
    preserve unmatched rows from both inputs. Give them a common order
    by input bag, carrying each padded field with its original side.
    The match predicate retains the bindings of both inputs.
    """
    symmetric = kind in {"full", "exclusion"}
    if kind == "right" or (symmetric and intern(("outer input", left_domain)) > intern(("outer input", right_domain))):
        if kind == "right":
            kind = "left"
        left, right = right, left
        left_domain, right_domain = right_domain, left_domain
    join = intern(("join", kind, left_domain, right_domain, matches))
    fields = {name: intern(("join column", join, side, value))
              for side, source in enumerate((left, right)) for name, value in source.columns.items()}
    return join, fields


def _union_columns(node, sources, intern, layouts):
    # Arm order gives each occurrence its own tag, even for UNION ALL of
    # the same producer twice. Map columns through each arm's own port.
    domains = []
    fields = [[] for _ in node.output]
    for arm, source in zip(node.inputs, sources):
        domain = source.bag()
        values = [source.columns[name] for name in arm.columns]
        factor = next(iter(source.factors)) if len(source.factors) == 1 else None
        if (not source.predicates and factor in layouts
                and all(v in layouts[factor][1] for v in values)):
            domains.extend(layouts[factor][0])
            for dest, v in zip(fields, values):
                dest.extend(layouts[factor][1][v])
        else:
            domains.append(domain)
            for dest, v in zip(fields, values):
                dest.append(v)
    union = intern(("union all", tuple(domains)))
    layout = {}
    columns = {}
    for name, field in zip(node.output, fields):
        key = intern(("union column", union, tuple(field)))
        columns[name] = key
        layout[key] = tuple(field)
    layouts[union] = (tuple(domains), layout)
    return union, columns


def _passive_floating_storage(nodes, schemas):
    """Keep exact IEEE payloads, with peer semantics only for partition and order."""
    if schemas is None:
        return False
    for node in nodes.values():
        if isinstance(node, Scan):
            if node.predicate is not None:
                return False
        elif isinstance(node, Project):
            for c in node.columns:
                expr = c.expression
                if expr.kind == "column":
                    continue
                if expr.kind in {"void", "literal"} and expr.result_type not in FLOAT_TYPES:
                    continue
                if (expr.kind in WINDOW_KINDS and expr.result_type not in FLOAT_TYPES
                        and (expr.window_input is None or expr.kind in {"window_count", "window_frame_count"}
                             or schemas[node.input][expr.window_input].type not in FLOAT_TYPES)):
                    continue
                return False
        elif isinstance(node, Aggregate):
            operands = (*node.keys, *(t.input for t in node.aggregates))
            # A Double result from integer arguments does not inspect a
            # stored Double. It still needs the ordinary stability proof.
            if any(schemas[node.input][k].type in FLOAT_TYPES for k in operands):
                return False
        elif not isinstance(node, (EmptySource, Limit, Sort)):
            return False
    return True


def _scalar_use(expr, columns, intern):
    """Keep operand order and conditional arms at a potentially failing call."""
    if expr.kind == "column":
        return columns[expr.column]
    return intern(("scalar use", replace(expr, args=()), tuple(_scalar_use(a, columns, intern) for a in expr.args)))


def _observes_scalar_site(plan, nodes, node, binding):
    """Every candidate row reaches this invocation when producing the complete result."""
    live = set(plan.output)
    parent = nodes[plan.root]
    while parent.id != node.id:
        if isinstance(parent, Sort) and parent.limit is None and parent.phase == "undefined":
            live.update(k.column for k in parent.order)
        elif isinstance(parent, Project) and not parent.logical_window and all(
                c.expression.kind == "column" and not c.error_on_null and not c.require_total
                and c.require_at_most_one is None for c in parent.columns):
            live = {c.expression.column for c in parent.columns if c.output in live}
        else:
            return False
        parent = nodes[parent.input]
    return (isinstance(node, Filter) or isinstance(node, Project) and not node.logical_window
            and any(c.output in live and c.expression == Expr("column", column=binding) for c in node.columns))


def _correlated_scalar_body(snapshot, nodes, subplan, sites, intern, bound, schemas):
    """Describe the complete deterministic result bag and bound its size for one argument tuple."""
    inside = _plan_descendants(nodes, subplan.root)
    if inside & sites:
        raise OutsideAlgebra
    body_nodes = tuple(n for n in snapshot.plan.nodes if n.id in inside)
    if any(not isinstance(n, (OuterBind, Scan, EmptySource, Project, Filter, Join, Aggregate, UnionAll))
           or isinstance(n, Project) and n.logical_window
           or isinstance(n, Aggregate) and n.phase != "undefined" for n in body_nodes):
        raise OutsideAlgebra
    plan = replace(snapshot.plan, nodes=body_nodes, subplans=(), root=subplan.root, output=(subplan.output.column,))
    body = replace(snapshot, plan=plan)
    if any(e.kind == "checked_concat" or e.kind.startswith("window_") for e in snapshot_expressions(body)):
        # Matching observable failures or choices on one call cannot justify
        # moving that call to a different set of outer rows.
        raise OutsideAlgebra
    formal = {field: i for i, field in enumerate(subplan.dependencies)}
    # Isolate all row, equality and numeric facts from the calling relation.
    # In particular, a filter in the body places no condition on an outer row.
    result, singleton = _Algebra(
        body, intern, before_evaluation=True, row_bound=bound, schemas=schemas,
        rules=RewriteRules(fold_distinct=True), formal_bindings=formal,
    ).scalar_body()
    return intern(("scalar body", result, subplan.output.type)), singleton


class _Algebra:
    """Build one signature in one proof attempt.

    Each edge binds a fresh occurrence. Sharing an IR node does not make
    two uses of a table refer to the same physical row. The two sides of a
    comparison share only term identities and explicit input premises.
    """

    def __init__(self, snapshot, intern, *, before_evaluation, row_bound, schemas, rules=RewriteRules(),
                 premises=RecordedInputs(), joint_reductions=None, formal_bindings=None, inputs_only=False):
        if snapshot.stage_graph is not None:
            raise OutsideAlgebra
        if rules.selection is SelectionRule.GROUP_KEYS and (
                not before_evaluation or schemas is None or snapshot.plan.subplans or snapshot.semantic_mode is not None
                or inputs_only or joint_reductions is not None or premises != RecordedInputs()
                or any(isinstance(n, Project) and n.logical_window for n in snapshot.plan.nodes)):
            # A separately evaluated HAVING must define a fixed set of
            # keys, independent of all choices made by the consumer.
            raise OutsideAlgebra
        if rules.fold_partition_joins:
            snapshot, schemas = window_lookup.share_full_scans(snapshot, schemas)
        self.snapshot = snapshot
        self.nodes = snapshot.plan.node_map()
        self.catalog = snapshot.table_map()
        self.schemas = schemas
        self.intern = intern
        self.before_evaluation = before_evaluation
        self.row_bound = row_bound
        self.rules = rules
        self.premises = premises
        self.formal_bindings = formal_bindings
        self.group_scope = ReductionScope.INPUT if inputs_only else ReductionScope.RESULT
        self.joint_reductions = joint_reductions
        self.instances = Counter()
        self.running_windows = set()
        self.picked_row = None
        self.window_counts = {}
        self.bound_group, self.fixed_keys = None, ()
        self.source_key_bound = None
        self.checked_counts = {
            (node.input, column.require_at_most_one)
            for node in self.nodes.values() if isinstance(node, Project)
            for column in node.columns if column.require_at_most_one is not None
        }
        self.singleton_counts = set()
        self.scalar_errors = set()
        self.bindings = defaultdict(list)
        self.virtual_sites = {c for s in snapshot.plan.subplans for c in s.consumers}
        self.scalar_bodies = {}
        self.formal_values = set()
        self._prepare_subplans()
        self.terms = LogicalTerms(intern, before_evaluation, schemas)
        self.conditions = self.terms.conditions
        self.counts = self.terms.counts
        self.text = self.terms.text
        self.union_layouts = {}
        self.deduplications = {}
        self.alias_chains = self._column_copies()
        self.folded_windows = {}
        if rules.fold_partition_joins:
            lookups = window_lookup.PartitionLookups(snapshot.plan, self.nodes, self.schemas, self.alias_chains)
            self.folded_windows = lookups.projections()
        self._check_scalar_mode()

        # Keep visits linear in the stored graph, even if a chain of
        # shared producers would expand into an exponential tree. This
        # also bounds the bit length of exact products of scan limits.
        # Never clamp a cardinality at Decimal infinity. A SUM certificate
        # distinguishes exactly 10**35 from larger absolute bounds.
        inputs = sum(len(plan_node_inputs(n)) for n in self.nodes.values())
        self.remaining_visits = max(128, 8 * max(len(self.nodes), 1 + inputs))
        self.selected = (SelectedGroups(self.intern, self.conditions)
                         if rules.selection is SelectionRule.GROUP_KEYS else None)

    def _signature(self, root: LogicalRows) -> ResultSignature:
        return ResultSignature(
            root.factors, root.predicates, tuple(root.columns[c] for c in self.snapshot.plan.output),
            frozenset(self.scalar_errors), root.order, root.limit,
        )

    def result(self) -> ResultSignature:
        return self._signature(self.visit(self.snapshot.plan.root))

    def scalar_body(self) -> tuple[ResultSignature, bool]:
        root = self.visit(self.snapshot.plan.root)
        return self._signature(root), self.counts.joined_row_bound(root, self.formal_values) <= 1

    def cardinality(self, node_id, checked_columns, group_columns) -> int:
        if group_columns:
            self.bound_group, self.fixed_keys = grouping_subset(self.nodes, node_id, group_columns)
        rows = self.visit(node_id)
        if group_columns:
            maximum = self.counts.joined_row_bound(rows, {rows.columns[k] for k in group_columns})
            return maximum if self.source_key_bound is None else min(maximum, self.source_key_bound)
        if checked_columns:
            return self.counts.checked_demand(rows, checked_columns)
        return self.counts.product_bound(rows)

    def summarize(self, node: Aggregate) -> MomentSummary:
        self._charge_visit()
        if (not isinstance(node, Aggregate) or node.phase != "undefined"
                or self.nodes.get(node.id) != node):
            raise OutsideAlgebra
        group = self._prepare_group(node)
        if not isinstance(group, _GroupInput):
            raise OutsideAlgebra
        reductions = GroupReductions(self.snapshot, self.nodes, self.terms, *group)
        summary = reductions.assess(ReductionScope.SUMMARY, GroupPremises(), None)
        if not isinstance(summary, MomentSummary):
            raise OutsideAlgebra
        return summary

    def _prepare_subplans(self):
        for subplan in self.snapshot.plan.subplans:
            if has_bound_body(subplan):
                if not self.before_evaluation or self.schemas is None or not isinstance(subplan, ScalarSubplan):
                    raise OutsideAlgebra
                self.scalar_bodies[subplan.binding] = _correlated_scalar_body(
                    self.snapshot, self.nodes, subplan, self.virtual_sites, self.intern, self.row_bound, self.schemas,
                )
            # A projected scalar can be shared across many outer rows. Its value
            # must be deterministic before replacing the binding with a product.
            consumers = (Filter,)
            if self.before_evaluation and (isinstance(subplan, ScalarSubplan) or (
                    any(isinstance(self.nodes[c], Project) for c in subplan.consumers)
                    and _closed_probe_input(subplan.root, self.nodes, self.virtual_sites)
                    and (subplan.predicate is None or _total_probe_expression(subplan.predicate))
                    and (not isinstance(subplan, InSubplan) or subplan.element is None
                         or _total_probe_expression(subplan.element)))):
                consumers = (Project, Filter)
            if any(not isinstance(self.nodes[c], consumers) for c in subplan.consumers):
                raise OutsideAlgebra
            for consumer in subplan.consumers:
                self.bindings[consumer].append(subplan)

    def _check_scalar_mode(self):
        if self.snapshot.semantic_mode is not None:
            nodes = self.nodes
            if self.folded_windows and not self.snapshot.plan.subplans:
                # Check the effective graph. A grouped input is exempt
                # only if the checked partition lookup was its last use.
                active = nodes | self.folded_windows
                nodes = {k: active[k] for k in _plan_descendants(active, self.snapshot.plan.root)}
            if not self.before_evaluation or (
                    any(c.type in FLOAT_TYPES for t in self.snapshot.tables for c in t.columns)
                    and not _passive_floating_storage(nodes, self.schemas)):
                raise OutsideAlgebra
            # A computed Double can occur even with an all-integer catalog.
            # Grouping may choose different payloads for the same key. The
            # exact-value bag algebra cannot substitute one for another.
            if self.schemas is not None and any(
                    isinstance(n, Aggregate) and any(
                        self.schemas[n.input][k].type in FLOAT_TYPES
                        for k in (*n.keys, *(t.input for t in n.aggregates if t.distinct)))
                    for n in nodes.values()):
                raise OutsideAlgebra

    def _column_copies(self):
        # Compile column copies once. An unordered Map on a known bag also
        # forwards its fields. Only the names are reusable: a repeated visit of
        # the underlying relation must still bind fresh row occurrences.
        alias_chains = {}
        # On a separately pruned COUNT(*) branch, a Map can attach a constant
        # unit to each row. None denotes that unit in this private lineage map.
        # Every actual column name is a string, and a unit cannot be a key.
        aliases = {"column", "void"} if self.rules.fold_partition_joins else {"column"}
        bag_sources = set()
        for node in self.snapshot.plan.nodes:
            if (isinstance(node, (EmptySource, Scan, Join, Aggregate))
                    or isinstance(node, UnionAll) and not node.ordered
                    or isinstance(node, (Project, Filter)) and node.input in bag_sources):
                bag_sources.add(node.id)
            if (not isinstance(node, Project) or (not node.ordered and node.input not in bag_sources)
                    or node.logical_window or node.id in self.bindings
                    or any(c.expression.kind not in aliases or c.error_on_null or c.require_total
                           or c.require_at_most_one is not None for c in node.columns)):
                continue
            source = node.input
            names = {c.output: c.expression.column for c in node.columns}
            if source in alias_chains:
                source, previous = alias_chains[source]
                names = {name: previous[k] if k is not None else None for name, k in names.items()}
            alias_chains[node.id] = (source, names)

        return alias_chains

    def _charge_visit(self) -> None:
        self.remaining_visits -= 1
        if self.remaining_visits < 0:
            raise OutsideAlgebra

    def visit(self, node_id: str, *, required=frozenset()) -> LogicalRows:
        if node_id in self.alias_chains:
            source, names = self.alias_chains[node_id]
            # A non-topological snapshot can leave another alias at the end of
            # the chain. Charge the ordinary visit in that case.
            if source not in self.alias_chains:
                forwarded = frozenset(names[c] for c in required if names.get(c) is not None)
                rows = self.visit(source, required=forwarded)
                return replace(rows, columns={name: rows.columns[k] if k is not None else self.terms.scalar(VOID_LITERAL, {})
                                              for name, k in names.items()})
        self._charge_visit()
        # Folded lookups still incur every ordinary window obligation.
        node = self.folded_windows.get(node_id, self.nodes[node_id])
        if isinstance(node, Scan):
            return self.scan_rows(node)
        if isinstance(node, OuterBind) and self.formal_bindings is not None:
            return self.bound_rows(node)
        if isinstance(node, EmptySource):
            return LogicalRows(frozenset(), frozenset(), {}, 1, exactly_one=True)
        if isinstance(node, Project):
            return self.project_rows(node, node_id in self.folded_windows, required)
        if isinstance(node, Filter):
            return self.filter_rows(node, required)
        if isinstance(node, UnionAll) and not node.ordered:
            return self.union_rows(node, required=required)
        if isinstance(node, (Join, MarkJoin)):
            return self.join_rows(node, required)
        if isinstance(node, Aggregate) and node.phase in {"undefined", "final"}:
            return self.group_rows(node, required)
        if isinstance(node, Sort) and node.phase == "undefined":
            return self.sort_rows(node)
        if isinstance(node, Limit) and node.phase == "undefined" and not node.ensure_at_most_one:
            return self.limit_rows(node)
        raise OutsideAlgebra

    def normalized(self, rows: LogicalRows) -> LogicalRows:
        if len(rows.predicates) < 2:
            return rows
        rows = self.terms.normalize_equalities(rows)
        if self.selected is not None:
            rows = replace(rows, predicates=self.selected.normalize(rows.predicates))
        return rows

    def record_factor(self, node, rows: LogicalRows, maximum: int) -> None:
        # Fixing a union, outer join or group row fixes each of its fields.
        # It can determine a row of another factor without a key of its own.
        factor, = rows.factors
        self.counts.factor_fields[factor] = tuple(rows.columns.values())
        self.counts.factor_bounds[factor] = maximum
        if self.schemas is not None:
            self.counts.owners.update({
                value: (factor, self.schemas[node.id][name].type)
                for name, value in rows.columns.items() if self.schemas[node.id][name].type in INTEGER_TYPES
            })

    def record_types(self, node, rows: LogicalRows) -> None:
        if self.schemas is not None:
            self.conditions.equality_types.update({
                value: self.schemas[node.id][name].type for name, value in rows.columns.items()
                if self.schemas[node.id][name].type in REFLEXIVE_TYPES
            })

    def scan_rows(self, node: Scan) -> LogicalRows:
        if not node.can_summarize_as_bag:
            raise OutsideAlgebra
        label = self.rules.scan_labels.get(node.id) if self.rules.scan_labels else None
        occurrence = node.table, label
        number = label, self.instances[occurrence]
        self.instances[occurrence] += 1
        # The storage tag supplies an operation-specific length bound.
        # Both storage types read the same underlying table rows.
        factor = self.intern(("scan", node.table, number, None if self.before_evaluation else node.storage))
        table = self.catalog[node.table]
        maximum = table_rows(self.row_bound, table)
        rows = LogicalRows(frozenset((factor,)), frozenset(),
                           {c.output: self.intern(("field", factor, c.source)) for c in node.columns}, maximum)
        declared = table.column_map()
        self.counts.text_scan_factors.update(
            (rows.columns[c.output], factor) for c in node.columns if declared[c.source].type in STRING_TYPES
        )
        for c in node.columns + node.predicate_columns:
            if declared[c.source].type in STRING_TYPES:
                width = column_text_limit(self.row_bound, table, c.source)
                if node.storage is not None:
                    storage_limit = STORED_TEXT_BYTES[node.storage]
                    width = min(storage_limit, width) if width is not None else storage_limit
                if width is not None:
                    self.text.stored[self.intern(("field", factor, c.source))] = width
        for c in node.columns:
            kind = decimal.parse_type(declared[c.source].type)
            if kind is not None:
                self.terms.finite_bounds[rows.columns[c.output]] = 10**kind.precision - 1
                cap = column_decimal_abs_sum(self.row_bound, table, c.source)
                if cap is not None:
                    value = rows.columns[c.output]
                    self.terms.finite_bounds[value] = min(self.terms.finite_bounds[value], cap)
                    self.terms.finite_totals[factor, value] = cap
                    self.terms.finite_decimals.add(value)
        key_limits = table_key_row_bounds(self.row_bound, table)
        # Even a key column omitted by this projection has a single
        # value per base row. Its finite domain bounds the multiplicity
        # of the other key columns without making it observable.
        names = {c.source for c in node.columns + node.predicate_columns}
        names.update(k for key in (*table.unique_keys, *key_limits) for k in key.columns)
        dependencies = table_dependencies(self.row_bound, table)
        names.update(k for d in dependencies for k in (*d.columns, d.dependent))
        available = {name: self.intern(("field", factor, name)) for name in declared if name in names}
        self.counts.required_values.update(
            value for name, value in available.items() if not declared[name].nullable or requires_value(self.row_bound, table, name)
        )
        fields = {name: value for name, value in available.items() if declared[name].type in REFLEXIVE_TYPES}
        integer_fields = {name: field for name, field in fields.items() if declared[name].type in INTEGER_TYPES}
        for name, value in integer_fields.items():
            low, high = integer_bounds(declared[name].type)
            self.counts.field_domain_sizes[value] = high - low
            interval = column_integer_range(self.row_bound, table, name)
            if interval is not None:
                self.terms.stored_integer_intervals[value] = interval
                self.counts.field_domain_sizes[value] = interval[1] - interval[0] + 1
                self.terms.integral_magnitudes[value] = max(abs(interval[0]), abs(interval[1]))
                converted = common_rounded_integer(*interval)
                if converted is not None:
                    self.terms.converted_constants[value] = converted
                if interval[0] == interval[1]:
                    self.terms.integral_divisors[value] = power_of_two_divisor(interval[0])
        self.conditions.equality_types.update({field: declared[name].type for name, field in fields.items()})
        self.counts.record_scan(factor, maximum, fields, integer_fields, table=table, catalog=self.catalog,
                                key_limits=key_limits, dependencies=dependencies)
        if node.predicate is not None:
            private = {c.output: self.intern(("field", factor, c.source)) for c in node.predicate_columns}
            rows = replace(rows, predicates=self.terms.conjuncts(node.predicate, rows.columns | private))
        return self.normalized(rows)

    def bound_rows(self, node: OuterBind) -> LogicalRows:
        rows = self.visit(node.input)
        if node.dependency not in self.formal_bindings:
            raise OutsideAlgebra
        value = self.intern((
            "formal scalar argument", self.formal_bindings[node.dependency], node.type, node.nullable,
        ))
        self.formal_values.add(value)
        if node.type in REFLEXIVE_TYPES:
            self.conditions.equality_types[value] = node.type
        if not node.nullable:
            self.counts.required_values.add(value)
        rows = replace(rows, columns=rows.columns | {node.local_column: value})
        return self.normalized(rows)

    def project_rows(self, node: Project, partition_join: bool, required) -> LogicalRows:
        if node.id in self.bindings or partition_join:
            required = frozenset()
        source = self.visit(node.input, required=join_padding.project_input(node, required))
        if partition_join and self.running_windows:
            # Reusing a row-number or ROWS result across the two input
            # ports requires a separate proof about their peer choices.
            raise OutsideAlgebra
        if node.id in self.bindings:
            source.bag()
        source, inputs = self.bind_subplans(node, source)
        for c in node.columns:
            if c.error_on_null:
                # Use only a positive IS NOT NULL on this producer bag.
                # A filter above this Project cannot suppress its failure.
                value = inputs[c.expression.column]
                if (not self.before_evaluation or not c.require_total or
                        (value not in self.counts.required_values
                         and self.terms.presence_test(value) not in source.predicates)):
                    raise OutsideAlgebra
            if (c.require_at_most_one is not None and (node.input, c.require_at_most_one) not in self.singleton_counts
                    and self.terms.integral_magnitudes.get(inputs[c.require_at_most_one], 2) > 1):
                raise OutsideAlgebra
        schema = self.schemas[node.input] if self.schemas is not None else None
        if schema is not None and node.id in self.bindings:
            schema = {**schema, **{
                sub.binding: sub.output if isinstance(sub, ScalarSubplan) else
                Column(sub.binding, "Bool", isinstance(sub, InSubplan) and sub.nullable)
                for sub in self.bindings[node.id]}}

        choice = None
        if node.logical_window and any(c.expression.uses_peer_order for c in node.columns):
            # All functions of one native Window see the same tie order.
            # Separate invocations can choose independently. A producer
            # shared by two consumers would have to preserve their joint
            # choices; leave that DAG to the reference evaluator.
            if not self.before_evaluation or node.id in self.running_windows:
                raise OutsideAlgebra
            # The input bag is already part of every ROWS term. Number
            # independent choices within that bag so visiting the other
            # side of a join first cannot rename them. Two windows on
            # the same bag still get distinct choices.
            bag = source.bag()
            choice = self.window_counts.get(bag, 0)
            self.window_counts[bag] = choice + 1
            self.running_windows.add(node.id)

        contexts = (self.text.contexts(source.predicates, self.counts, self.conditions)
                    if self.before_evaluation and source.predicates else UNFILTERED_TEXT)

        def project(expr):
            if expr.kind == "checked_concat":
                if not self.before_evaluation or schema is None or any(a.kind != "column" for a in expr.args):
                    raise OutsideAlgebra
                try:
                    corridor = checked_concat_corridor(self.snapshot)
                except SnapshotError:
                    # A projected subplan may omit the checked result.
                    raise OutsideAlgebra from None
                if corridor is None or corridor.producer.id != node.id:
                    raise OutsideAlgebra
                args = tuple((schema[a.column].type, inputs[a.column]) for a in expr.args)
                value = self.intern(("checked concat", source.bag(), replace(expr, args=()), args))
                if self.premises.bounded_concat(value):
                    return value
                maximum = self.counts.checked_demand(source, [a.column for a in expr.args])
                for selector in corridor.selectors:
                    limit = selector.count if isinstance(selector, Limit) else selector.limit
                    if limit is None or limit.kind != "literal" or type(limit.value) is not int or maximum > limit.value:
                        raise OutsideAlgebra
                # Every eligible argument tuple reaches the result at least
                # once. Its value and failure share the same typed inputs.
                return value
            if expr.kind not in WINDOW_KINDS:
                return self.terms.scalar(expr, inputs, project, schema, contexts)
            if node.id in self.bindings:
                raise OutsideAlgebra
            domain = source.bag()
            partition = frozenset(source.columns[k] for k in expr.partition_by or ())
            order = tuple((source.columns[k.column], k.ascending, k.nulls_first, k.comparison) for k in expr.order_by or ())
            argument = source.columns[expr.window_input] if expr.window_input is not None else None
            if expr.kind == "window_count" and argument is None:
                # The folded lookup saw the unit on the grouped side only.
                argument = self.terms.scalar(VOID_LITERAL, {})
            whole_partition = expr.kind in WINDOW_PARTITION_KINDS
            if whole_partition and expr.result_type in {DOUBLE, "Interval"}:
                raise OutsideAlgebra
            if expr.kind in WINDOW_FRAME_KINDS:
                # The exact frame and key terms below preserve membership.
                # Still require every possible visit order to agree within
                # that frame. Nonzero RANGE offsets use widened integers.
                if not order_independent_reduction(expr.kind.removeprefix("window_frame_"), expr.result_type):
                    raise OutsideAlgebra
                if expr.window_frame.uses_key_distance and (
                        schema is None or schema[expr.order_by[0].column].type not in INTEGER_TYPES):
                    raise OutsideAlgebra
            # Rank, row numbers and COUNT restart in each partition. Even a
            # large join can have a small bound once these keys are fixed.
            if (self.before_evaluation and (not whole_partition or expr.kind == "window_count")
                    and source.max_rows >= 1 << 64
                    and self.counts.joined_row_bound(source, partition) >= 1 << 64):
                raise OutsideAlgebra
            # Integer SUM is modular, so all visit orders give the same total.
            if (self.before_evaluation and expr.kind in {"window_sum", "window_avg", "window_rows_sum"}
                    and expr.result_type not in INTEGER_TYPES):
                # A partition consumes a subset of the input bag. Group
                # totals can share one absolute-sum bound over all groups.
                bound = self.terms.finite_sum_bound(source, node.input, expr.window_input)
                members = source.max_rows
                count_may_wrap = expr.kind == "window_avg" and members >= 1 << 64
                if whole_partition and bound is not None and (bound >= decimal.INF or count_may_wrap):
                    # Only non-NULL arguments in this partition update the
                    # accumulator. A unique nullable key with NULLs distinct
                    # still needs evidence of presence on each contributing row.
                    members = self.counts.joined_row_bound(source, partition, nonnull=(argument,))
                    bound = min(bound, members * self.terms.finite_bound(source, node.input, expr.window_input))
                if not stable_decimal_sum(members, bound, self.terms.finite_bound(source, node.input, expr.window_input)):
                    raise OutsideAlgebra
                if expr.kind == "window_avg" and members >= 1 << 64:
                    raise OutsideAlgebra
            # ANSI Rank gives ties one rank. Whole-partition reductions
            # depend only on this input bag and the current row's keys.
            spec = replace(expr, partition_by=None, order_by=None, window_input=None)
            if expr.uses_peer_order:
                if choice is None or (expr.kind == "window_row_number" and not partition and not order):
                    raise OutsideAlgebra
                # Couple a permutation of this exact bag within each peer
                # group. Every frame uses this row's position as its origin.
                spec = replace(spec, window_name=None, execution_order=None)
                return self.intern(("rows window", domain, spec, partition, order, argument, choice))
            if expr.kind in WINDOW_FRAME_KINDS or expr.kind in {"window_rank", "window_dense_rank"}:
                # RANGE and the two ranks treat all tied rows alike. Their
                # definition slots are local to the Window.
                spec = replace(spec, window_name=None, execution_order=None)
            value = self.intern(("window", domain, spec, partition, order, argument))
            if whole_partition and expr.nullable is False:
                # Each reached row contributes its own required argument. On
                # empty input there is no detail row to evaluate the Unwrap.
                self.counts.required_values.add(value)
            return value

        if node.logical_window:
            source.bag()
        rows = replace(source, columns={c.output: project(c.expression) for c in node.columns})
        return self.normalized(rows)

    def _selected_keys(self, node: Filter, columns) -> int | None:
        if self.selected is None:
            return None
        group = self.nodes[node.input]
        if (not isinstance(group, Aggregate) or not group.keys or group.phase != "undefined" or group.distinct_all
                or expression_columns(node.predicate).issubset(group.keys)
                or not all(self.schemas[group.id][k].type in REFLEXIVE_TYPES for k in group.keys)
                or not _total_probe_expression(node.predicate, decimal_arithmetic=True)):
            return None
        # A fresh numbering starts at this producer. Equal sets need
        # independently stable reductions, with no facts about consumers.
        producer = _Algebra(self.snapshot, self.intern, before_evaluation=True,
                            row_bound=self.row_bound, schemas=self.schemas, inputs_only=True)
        producer.remaining_visits = self.remaining_visits
        selected = producer.visit(node.id)
        self.remaining_visits = producer.remaining_visits
        if producer.scalar_errors or producer.running_windows or producer.picked_row is not None:
            raise OutsideAlgebra
        return self.selected.membership(selected, columns, group.keys)

    def filter_rows(self, node: Filter, required) -> LogicalRows:
        if (self.rules.selection is SelectionRule.UNION_INPUTS and node.id not in self.bindings
                and isinstance(source_node := self.nodes[node.input], UnionAll) and not source_node.ordered
                and _total_probe_expression(node.predicate)):
            self._charge_visit()
            return self.union_rows(source_node, node.predicate)
        if required and (node.id in self.bindings or not join_padding.total_predicate(node.predicate)):
            required = frozenset()
        source = self.visit(node.input, required=required | self.rules.required_columns(node.id))
        source.bag()
        source, columns = self.bind_subplans(node, source)
        test = self._selected_keys(node, columns)
        conditions = self.terms.conjuncts(node.predicate, columns) if test is None else frozenset((test,))
        rows = replace(source, predicates=source.predicates | conditions, exactly_one=False)
        return self.normalized(rows)

    def union_rows(self, node: UnionAll, selection: Expr | None = None, *, required=frozenset()) -> LogicalRows:
        sources = []
        for arm in node.inputs:
            needs = required
            if required:
                needs = frozenset(name for out, name in zip(node.output, arm.columns, strict=True) if out in required)
            source = self.visit(arm.node, required=needs)
            if selection is not None:
                # Keep every validated input port. Only the names change
                # between this occurrence and the union's result.
                source.bag()
                columns = {out: source.columns[name] for out, name in zip(node.output, arm.columns, strict=True)}
                where = self.terms.conjuncts(selection, columns)
                source = self.normalized(replace(source, predicates=source.predicates | where, exactly_one=False))
            sources.append(replace(source, max_rows=self.counts.product_bound(source)))
        union, columns = _union_columns(node, sources, self.intern, self.union_layouts)
        for i, name in enumerate(node.output):
            bounds = [self.terms.finite_bound(source, arm.node, arm.columns[i]) for arm, source in zip(node.inputs, sources)]
            if all(b is not None for b in bounds):
                self.terms.finite_bounds[columns[name]] = max(bounds)
                if all(source.columns[arm.columns[i]] in self.terms.finite_decimals
                       for arm, source in zip(node.inputs, sources)):
                    self.terms.finite_decimals.add(columns[name])
                self.terms.finite_totals[union, columns[name]] = sum(
                    self.terms.finite_sum_bound(source, arm.node, arm.columns[i])
                    for arm, source in zip(node.inputs, sources)
                )
        rows = LogicalRows(frozenset((union,)), frozenset(), columns, sum(s.max_rows for s in sources))
        self.record_factor(node, rows, rows.max_rows)
        self.record_types(node, rows)
        return self.normalized(rows)

    def unique_join_side(self, node, lookup, lookup_left):
        if self.schemas is None:
            return False
        if len(lookup.factors) != 1:
            return False
        factor, = lookup.factors
        matched, present = set(), set()
        for key in node.keys:
            lcol, rcol = self.schemas[node.left][key.left], self.schemas[node.right][key.right]
            if lcol.type != rcol.type or lcol.type not in REFLEXIVE_TYPES:
                continue
            column = lcol if lookup_left else rcol
            value = lookup.columns[column.name]
            matched.add(value)
            if value in self.terms.packed_sources:
                # One encoding determines its source, including a possible
                # NULL. This cannot use a NULL-distinct nullable unique key.
                dtype, source = self.terms.packed_sources[value]
                if dtype in REFLEXIVE_TYPES:
                    matched.add(source)
            if not key.equal_nulls or not column.nullable:
                present.add(value)
        # A nullable UNIQUE key permitting repeated NULLs is sufficient only
        # when each of its components is present on every successful match.
        return any(set(key) <= (present if nulls_distinct else matched)
                   for key, nulls_distinct in self.counts.unique_keys.get(factor, {}).items())

    def marked_left_join(self, node, left, right):
        # A left join against DISTINCT on exactly its join keys emits one row
        # per left row. A projected TRUE from the right becomes NULL on misses.
        if self.schemas is None or node.kind != "left" or node.predicate != TRUE or len(right.factors) != 1:
            return None
        info = self.deduplications.get(next(iter(right.factors)))
        if info is None or not node.keys or any(k.equal_nulls for k in node.keys):
            return None
        source, grouped = info
        links = {}
        for k in node.keys:
            left_type = self.schemas[node.left][k.left].type
            right_type = self.schemas[node.right][k.right].type
            key = right.columns[k.right]
            if left_type != right_type or left_type not in INTEGER_TYPES | STRING_TYPES or key not in grouped:
                return None
            # Repeated aliases of one group key can duplicate an equality.
            # A second, different probe value would add a real restriction.
            probe = left.columns[k.left]
            if key in links and links[key] != probe:
                return None
            links[key] = probe
        if links.keys() != grouped.keys() or any(
                v not in grouped and self.conditions.literals.get(v) != TRUE for v in right.columns.values()):
            return None
        matches = frozenset(self.terms.call(Expr("eq"), (key, grouped[g])) for g, key in links.items())
        # A filter on the distinct keys also constrains the existence probe.
        # Translate it back to the original row's fields before binding them.
        (_, residual), moved = self.conditions.separate(right.bag(), grouped)
        if residual:
            return None
        hit = self.terms.exists(source, matches | self.terms.projected_predicates(moved, grouped))
        marker = self.intern(("optional true", hit))
        self.terms.markers[marker] = hit
        projected = {k: self.intern(("matched field", hit, links[v])) if v in grouped else marker
                     for k, v in right.columns.items()}
        return replace(left, columns=left.columns | projected)

    def join_rows(self, node: Join | MarkJoin, required=frozenset()) -> LogicalRows:
        required = required | self.rules.required_columns(node.id)
        if node.id in self.bindings:
            required = frozenset()
        node, left_need, right_need = join_padding.join_inputs(node, required, self.schemas)
        left = self.visit(node.left, required=left_need)
        right = self.visit(node.right, required=right_need)
        lvars, lp = left.bag()
        rvars, rp = right.bag()
        if lvars & rvars:
            # A collision would bind two row occurrences to one variable.
            raise OutsideAlgebra
        if isinstance(node, Join):
            marked = self.marked_left_join(node, left, right)
            if marked is not None:
                return marked

        present = set()
        if self.before_evaluation and self.schemas is not None and any(k.equal_nulls for k in node.keys):
            for side in (left, right):
                for predicate in self.conditions.comparisons.keys() & side.predicates:
                    op, args = self.conditions.comparisons[predicate]
                    if op.kind in {"eq", "lt", "lte", "gt", "gte"} and not op.null_safe:
                        present.update(args)

        def join_key(k):
            pair = (left.columns[k.left], right.columns[k.right])
            if self.before_evaluation and all(v in self.conditions.literals for v in pair):
                # The optimizer can implement ON TRUE/FALSE with constant
                # keys. Fold only the match, keeping both inputs for padding.
                a, b = (self.conditions.literals[v] for v in pair)
                if a.result_type in INTEGER_TYPES and b.result_type in INTEGER_TYPES:
                    return None if a.value == b.value else self.terms.call(FALSE, ())
            if k.equal_nan:
                # Packed equality includes NaN but rejects NULL. It agrees
                # with SQL equality if even one operand excludes NaN, and
                # with NOT DISTINCT if both cannot be NULL together.
                if any(value in self.terms.finite_decimals or value in self.terms.decimals_without_nan for value in pair):
                    return self.terms.call(Expr("eq"), pair)
                if self.schemas is None:
                    return self.intern(("packed decimal equality", *sorted(pair)))
                a, b = self.schemas[node.left][k.left], self.schemas[node.right][k.right]
                if a.type != b.type or a.nullable and b.nullable:
                    return self.intern(("packed decimal equality", *sorted(pair)))
            if k.equal_nulls or k.equal_nan:
                # For exact scalar keys the two comparisons differ only
                # when both values are NULL. Facts are local to the
                # inputs of this join, before either side is padded.
                if self.before_evaluation and self.schemas is not None:
                    a, b = self.schemas[node.left][k.left], self.schemas[node.right][k.right]
                    if (a.type == b.type and a.type in REFLEXIVE_TYPES
                            and (not a.nullable or not b.nullable or pair[0] in present or pair[1] in present)):
                        return self.terms.call(Expr("eq"), pair)
                # Like a null-safe filter, this fixes one side given
                # the other without proving that either is non-NULL.
                return self.terms.call(Expr("eq", null_safe=True), pair)
            return self.terms.call(Expr("eq"), pair)
        keys = frozenset(term for k in node.keys if (term := join_key(k)) is not None)
        if isinstance(node, MarkJoin):
            if self.schemas is None:
                raise OutsideAlgebra
            pairs = tuple((left.columns[k.left], right.columns[k.right]) for k in node.mark_keys)
            operands = [(self.schemas[node.left][k.left], self.schemas[node.right][k.right]) for k in node.mark_keys]
            if not all(_direct_membership(x.type, y.type) for x, y in operands):
                raise OutsideAlgebra
            nullable = any(c.nullable for pair in operands for c in pair)
            value = self.terms.membership(right, keys, pairs, nullable)
            return replace(left, columns=left.columns | {node.output: value})
        columns = left.columns | right.columns
        matches = keys | self.terms.conjuncts(node.predicate, columns)
        layout = shape(node.kind)
        if node.kind in {"cross", "inner"}:
            maximum = left.max_rows * right.max_rows
            if self.before_evaluation and node.keys:
                if self.unique_join_side(node, right, False):
                    maximum = min(maximum, left.max_rows)
                if self.unique_join_side(node, left, True):
                    maximum = min(maximum, right.max_rows)
            rows = LogicalRows(lvars | rvars, lp | rp | matches, columns, maximum)
        elif Payload.ABSENT in layout.payloads:
            outer, inner = (left, right) if layout.left else (right, left)
            retains = self.terms.exists(inner, matches)
            if (layout.left or layout.right) is Retain.UNMATCHED:
                retains = self.terms.call(Expr("not"), (retains,))
            rows = replace(outer, predicates=outer.predicates | {retains}, exactly_one=False)
        else:
            # Nonpreserved-side filters can enter ON. A predicate on
            # available preserved fields can instead follow the join,
            # since every output carries its original preserved row.
            left_domain, right_domain = left.bag(), right.bag()
            moved = ()
            preserved_columns = {}
            if node.kind == "left":
                right_domain, matches = (rvars, frozenset()), matches | rp
                preserved_columns = left.columns
                left_domain, moved = self.conditions.separate(left_domain, set(preserved_columns.values()))
            elif node.kind == "right":
                left_domain, matches = (lvars, frozenset()), matches | lp
                preserved_columns = right.columns
                right_domain, moved = self.conditions.separate(right_domain, set(preserved_columns.values()))
            if node.kind in {"left", "right"}:
                lookup_left = node.kind == "right"
                kept, probe = (right, left) if lookup_left else (left, right)
                if self.unique_join_side(node, probe, lookup_left):
                    # For each kept occurrence there is at most one matching
                    # row. Its columns are determined by the complete lookup
                    # relation and ON condition; a miss supplies NULLs.
                    match = self.intern(("unique lookup", probe.factors, matches))
                    values = {k: self.intern(("lookup column", match, v)) for k, v in probe.columns.items()}
                    reverse_unique = self.unique_join_side(node, kept, not lookup_left)
                    for k, v in probe.columns.items():
                        if v in self.terms.finite_decimals:
                            self.terms.finite_decimals.add(values[k])
                        if v in self.terms.finite_bounds:
                            self.terms.finite_bounds[values[k]] = self.terms.finite_bounds[v]
                            if reverse_unique:
                                # Each probe row supplies at most one kept
                                # row; unmatched rows contribute NULL.
                                factor, = kept.factors
                                probe_id = node.left if lookup_left else node.right
                                self.terms.finite_totals[factor, values[k]] = self.terms.finite_sum_bound(probe, probe_id, k)
                        if v in self.conditions.equality_types:
                            self.conditions.equality_types[values[k]] = self.conditions.equality_types[v]
                            if len(kept.factors) == 1:
                                # Fixing this row fixes the lookup result,
                                # including a NULL on a miss. A later
                                # equijoin can use it to identify a row.
                                self.counts.owners[values[k]] = (next(iter(kept.factors)), self.conditions.equality_types[v])
                    return replace(kept, columns=kept.columns | values)
            if self.before_evaluation and node.kind == "full" and len(matches) > 1:
                # The accepted pairs determine which rows need padding.
                # Equality facts in ON apply only while choosing pairs.
                matches = self.conditions.normalize(matches, self.terms.call, propagate_ranges=True)
            join, projected = _outer_join_fields(self.intern, node.kind, left, right, left_domain, right_domain, matches)
            lmax, rmax = self.counts.product_bound(left), self.counts.product_bound(right)
            bound = layout.max_rows(lmax, rmax)
            if bound is None:
                raise OutsideAlgebra
            # With a unique left key each right row contributes at most
            # once, even in a FULL JOIN. The unmatched left rows add at
            # most lmax more. The symmetric bound holds for a unique right.
            if (node.kind in {"left", "full"} and self.unique_join_side(node, left, True) or
                    node.kind in {"right", "full"} and self.unique_join_side(node, right, False)):
                bound = min(bound, lmax + rmax)
            lifted = (self.terms.projected_predicates(moved, {v: projected[n] for n, v in preserved_columns.items()})
                      if moved else frozenset())
            rows = LogicalRows(frozenset((join,)), lifted, projected, bound)
            for side, source_id, other_max in ((left, node.left, rmax), (right, node.right, lmax)):
                # A row supplies its value to each match or to a
                # single unmatched row. Padding on the other side
                # supplies NULL. EXCLUSION only emits unmatched rows.
                copies = 1 if node.kind == "exclusion" else max(1, other_max)
                for name, value in side.columns.items():
                    if value in self.terms.finite_decimals:
                        self.terms.finite_decimals.add(projected[name])
                    if value in self.terms.finite_bounds:
                        self.terms.finite_bounds[projected[name]] = self.terms.finite_bounds[value]
                        # The join factor must keep a valid bound even
                        # before a lifted preserved-side filter runs.
                        if not moved and (total := self.terms.finite_sum_bound(side, source_id, name)) is not None:
                            self.terms.finite_totals[join, projected[name]] = copies * total
            # Each produced row fixes all its columns, including NULL extensions.
            # Later joins to unique dimension keys can use those values without
            # assuming that any key of either input survives the outer join.
            self.record_factor(node, rows, rows.max_rows)
        self.record_types(node, rows)
        return self.normalized(rows)

    def _single_pick(self, root, source):
        """One shared row from the first peer group or the entire unordered input."""
        if not self.rules.pick_scalar or source.limit is None:
            return source
        if self.picked_row is not None or closed_single_pick(root, self.nodes, self.virtual_sites) is None:
            raise OutsideAlgebra
        # Compare all sort terms, including hidden keys, direction, NULL
        # position and comparator. Bind every field to the same occurrence.
        domain = replace(source, limit=None, order=None).bag()
        picked = self.intern(("selected row", domain, source.order))
        self.picked_row = picked
        self.counts.factor_bounds[picked] = 1
        columns = {k: self.intern(("selected field", picked, v)) for k, v in source.columns.items()}
        return LogicalRows(frozenset((picked,)), frozenset(), columns, 1)

    def bind_subplans(self, node, source):
        if node.id not in self.bindings:
            return source, source.columns
        columns = dict(source.columns)
        for sub in self.bindings.get(node.id, ()):
            if sub.binding in self.scalar_bodies:
                args = tuple(source.columns[k] for k in sub.dependencies)
                body, singleton = self.scalar_bodies[sub.binding]
                if not singleton:
                    if (not self.rules.match_scalar_errors or len(self.snapshot.plan.subplans) != 1
                            or not _closed_probe_input(node.input, self.nodes, self.bindings)
                            or not _observes_scalar_site(self.snapshot.plan, self.nodes, node, sub.binding)):
                        raise OutsideAlgebra
                    # A second matching row fails iff an actual consumer asks
                    # for this tuple. Preserve that input bag as well as the
                    # formal body and captures before comparing successful values.
                    self.scalar_errors.add(self.intern(("correlated scalar error", source.bag(), body, args)))
                columns[sub.binding] = self.intern(("correlated scalar", body, args))
                continue
            inner = self.visit(sub.root)
            if isinstance(sub, ScalarSubplan) and not sub.dependencies and len(sub.consumers) == 1:
                inner = self._single_pick(sub.root, inner)
            factors, predicates = inner.bag()
            if source.factors & factors:
                raise OutsideAlgebra
            if isinstance(sub, ScalarSubplan):
                value = inner.columns[sub.output.column]
                if not inner.exactly_one:
                    if not self.before_evaluation or not is_exact_group_type(sub.output.type):
                        raise OutsideAlgebra
                    if self.counts.product_bound(inner) > 1:
                        if (not self.rules.match_scalar_errors or not isinstance(node, Filter)
                                or len(self.bindings[node.id]) != 1
                                or not _closed_probe_input(sub.root, self.nodes, self.bindings)
                                or not _closed_probe_input(node.input, self.nodes, self.bindings)):
                            raise OutsideAlgebra
                        # The local error is visible iff the closed body has
                        # multiple rows and the consumer input has any row.
                        # Errors inherited by an enclosing uncorrelated IN or
                        # EXISTS propagate even when its own input is empty.
                        # On success, the value is NULL or the sole row's field.
                        columns[sub.binding] = self.intern(("closed scalar", sub.output.type, inner.bag(), value))
                        # Keep the actual conditional arms and conjunct order
                        # at this call. Successful bag normalization can move
                        # predicates without preserving lazy field demand.
                        use = _scalar_use(node.predicate, columns, self.intern)
                        self.scalar_errors.add(self.intern(("scalar error", inner.bag(), source.bag(), use)))
                        continue
                    # A zero-or-one scalar returns NULL on empty input, just
                    # like a keyless MIN on the sole value, including NULL.
                    group = self.intern(("group", inner.bag(), frozenset()))
                    # The keyless MIN supplies exactly one value, including
                    # NULL for an empty input. It cannot multiply outer rows.
                    self.counts.factor_bounds[group] = 1
                    spec = AggregateTrait("", "min", "", sub.output.type, True, False, False)
                    value = self.intern(("aggregate", group, spec, value))
                    factors, predicates = frozenset((group,)), frozenset()
                source = replace(source, factors=source.factors | factors, predicates=source.predicates | predicates)
                columns[sub.binding] = value
            elif isinstance(sub, ExistsSubplan):
                dependencies = {k: columns[k] for k in sub.dependencies}
                matches = self.terms.conjuncts(sub.predicate, dependencies | inner.columns) if sub.predicate else frozenset()
                columns[sub.binding] = self.terms.membership(inner, matches, (), False)
            else:
                assert isinstance(sub, InSubplan)
                # Only a positive Filter conjunct can identify SQL UNKNOWN with FALSE.
                # Preserve all three outcomes wherever membership itself is observed.
                if not _direct_membership(sub.lookup.type, sub.output.type):
                    raise OutsideAlgebra
                deps = {k: columns[k] for k in sub.dependencies}
                scope = deps | inner.columns
                matches = self.terms.conjuncts(sub.predicate, scope) if sub.predicate else frozenset()
                element = (self.terms.scalar(sub.element, scope) if sub.element is not None
                           else inner.columns[sub.output.column])
                nullable = sub.nullable and (sub.lookup.nullable or sub.output.nullable)
                direct = Expr("column", column=sub.binding)
                if nullable and isinstance(node, Filter) and all(
                        c == direct or sub.binding not in expression_columns(c) for c in _conjuncts(node.predicate)):
                    nullable = False
                pairs = ((columns[sub.lookup.column], element),)
                columns[sub.binding] = self.terms.membership(inner, matches, pairs, nullable)
        return source, columns

    def _prepare_group(self, node: Aggregate, required=frozenset()) -> _GroupInput | LogicalRows:
        """Return the reduction input, or an already complete constant result."""
        if self.rules.fold_distinct and node.phase == "undefined":
            node = fold_argument_deduplication(node, self.nodes, catalog=self.catalog,
                                               recheck_deviation=self.before_evaluation and self.rules.fold_deviation)
        counts_rows = (self.before_evaluation and self.schemas is not None and not node.keys and not node.distinct_all
                       and node.aggregates and all(
                           t.function == "count" and not t.distinct and not t.unwrap and t.state is None
                           and not self.schemas[node.input][t.input].nullable for t in node.aggregates))
        if node.phase == "final" and not counts_rows:
            raise OutsideAlgebra
        if not node.keys and not node.aggregates and _closed_probe_input(node.input, self.nodes, self.virtual_sites):
            # The only result is one empty tuple, including on empty
            # input. Erase only a total subtree, before numbering scans
            # so the remaining UNION ALL arms still match their peers.
            return LogicalRows(frozenset(), frozenset(), {}, 1, exactly_one=True)
        if node.id in self.bindings or node is not self.nodes[node.id]:
            required = frozenset()
        source = self.visit(node.input, required=join_padding.group_input(node, required))
        if (self.rules.pick_scalar and not self.snapshot.plan.subplans
                and not node.keys and node.phase == "undefined" and not node.distinct_all
                and len(node.aggregates) == 2 and {t.function for t in node.aggregates} == {"count", "min"}):
            source = self._single_pick(node.input, source)
        if counts_rows and source.limit is not None and source.limit[1] is None:
            prefix = self.nodes[node.input]
            while (isinstance(prefix, Project) and not prefix.logical_window and prefix.id not in self.bindings
                   and all(_total_probe_expression(c.expression) and not c.error_on_null and not c.require_total
                           and c.require_at_most_one is None for c in prefix.columns)):
                prefix = self.nodes[prefix.input]
            if (isinstance(prefix, Limit) and prefix.offset is None and not prefix.ensure_at_most_one
                    and prefix.count.kind == "literal" and 0 < prefix.count.value < 2**64
                    and _closed_probe_input(prefix.input, self.nodes, self.virtual_sites, allow_full_sort=True)):
                # Every retained row contributes exactly one. A complete
                # sort changes which rows survive but never how many.
                # A global COUNT returns one row even for an empty prefix.
                domain = replace(source, limit=None, order=None)
                size = self.intern(("capped row count", domain.bag(), prefix.count.value))
                self.terms.count_presence[size] = self.terms.exists(domain, frozenset())
                self.terms.integral_magnitudes[size] = prefix.count.value
                self.counts.required_values.add(size)
                return LogicalRows(frozenset(), frozenset(), {t.output: size for t in node.aggregates}, 1, exactly_one=True)
        if node.phase != "undefined":
            raise OutsideAlgebra
        if self.before_evaluation:
            source = replace(source, max_rows=self.counts.product_bound(source))
        keys = frozenset(source.columns[key] for key in node.keys)
        return _GroupInput(node, source, keys)

    def group_rows(self, node: Aggregate, required) -> LogicalRows:
        group_input = self._prepare_group(node, required)
        if isinstance(group_input, LogicalRows):
            return group_input
        node, source, keys = group_input
        schedule = self.joint_reductions
        if schedule is not None and node.id not in schedule.sites:
            schedule = None
        kind = GroupKind.ORDINARY
        reductions = None
        if self.before_evaluation:
            assumptions = self.premises.group(self.snapshot, self.nodes, node, source, keys)
            reductions = GroupReductions(self.snapshot, self.nodes, self.terms, *group_input)
            kind = reductions.assess(self.group_scope, assumptions, schedule)
            if not isinstance(kind, GroupKind):
                raise OutsideAlgebra
        arguments = source.columns
        selected = ()
        if schedule is not None:
            # All lanes see the same row at each visit. Keep the complete
            # unlifted input bag, with every field bound to the same
            # factor occurrences. Identical lanes share all state updates.
            def field(name, values):
                info = self.schemas[node.input][name]
                return values[name], info.type, info.nullable

            domain, moved = source.bag(), ()
            # The complete predicate remains part of this group. If it
            # requires v = w, both inputs are present and identical at
            # every visit. Never transfer this fact above the group.
            leaders = self.conditions.integer_representatives(source.predicates)
            if leaders:
                arguments = {name: leaders.get(value, value) for name, value in source.columns.items()}
            lanes = tuple((replace(t, input="", output=""), field(t.input, arguments)) for t in node.aggregates)
            key_fields = tuple(field(k, source.columns) for k in node.keys)
            group = self.intern(("scheduled group", domain, key_fields, frozenset(lanes)))
            schedule.record(group, node.id, lanes)
        else:
            # A comparison on grouping keys accepts or discards the entire
            # group, including its NULL members. A keyless aggregate always
            # produces a row, so no input predicate moves across it.
            domain, moved = self.conditions.separate(
                source.bag(), keys.intersection(self.conditions.equality_types),
                choices=self.rules.selection is SelectionRule.UNION_INPUTS,
            )
            if self.selected is not None:
                domain, selected = self.selected.separate(domain, keys)
            # Only identify two uses of the relaxed aggregate when both
            # endpoint paths independently established that every group fails HAVING.
            group = self.intern((kind.value, domain, keys))

        def group_key(name):
            value = source.columns[name]
            key = self.intern(("group key", group, value))
            if value in self.terms.finite_decimals:
                self.terms.finite_decimals.add(key)
            if value in self.terms.decimals_without_nan:
                self.terms.decimals_without_nan.add(key)
            if value in self.text.stored:
                self.text.stored[key] = self.text.stored[value]
            if value in self.conditions.equality_types:
                self.conditions.equality_types[key] = self.conditions.equality_types[value]
            if value in self.counts.required_values:
                self.counts.required_values.add(key)
            if value in self.terms.stored_integer_intervals:
                self.terms.stored_integer_intervals[key] = self.terms.stored_integer_intervals[value]
                self.terms.integral_magnitudes[key] = self.terms.integral_magnitudes[value]
            if value in self.counts.field_domain_sizes:
                self.counts.field_domain_sizes[key] = self.counts.field_domain_sizes[value]
            if self.before_evaluation and self.conditions.equality_types.get(value) in INTEGER_TYPES:
                # Only predicates retained in this group's interned input
                # apply to every occurrence of its key. Moved filters
                # constrain their individual consumer bags instead.
                choices = self.terms.integer_choices(value, domain[1])
                if choices is not None:
                    self.terms.group_key_choices[key] = choices
            return key
        columns = {} if node.distinct_all else {name: group_key(name) for name in node.keys}
        if node.keys and not node.aggregates and not node.distinct_all:
            self.deduplications[group] = (source, {columns[k]: source.columns[k] for k in node.keys})
        for trait in node.aggregates:
            if node.distinct_all and trait.function == "distinct":
                columns[trait.output] = group_key(trait.input)
            elif not trait.unwrap and (
                (trait.function in {"count", "min", "max", "sum"} and trait.state is None)
                # Only the pre-evaluation algebra checks group cardinality.
                or (self.before_evaluation and node.phase == "undefined" and trait.function == "some"
                    and trait.state is None and not trait.distinct)
                or (trait.function == "avg" and trait.state is not None
                    and trait.state.kind in {"integral_double_v1", "decimal"})
                or (self.before_evaluation and trait.function == "stddev_samp" and trait.state is not None
                    and trait.state.kind == "binary64_variance_v1")
            ):
                spec = replace(trait, input="", output="")
                if (reductions is not None and kind is GroupKind.ORDINARY
                        and schedule is None and not selected
                        and reductions.redundant_average_distinct(trait, self.group_scope, domain[1])):
                    spec = replace(spec, distinct=False)
                output = self.intern(("aggregate", group, spec, arguments[trait.input]))
                columns[trait.output] = output
                if trait.function == "count":
                    self.counts.required_values.add(output)
                    if self.before_evaluation and not keys:
                        self.terms.integral_magnitudes[output] = source.max_rows
                    if (self.before_evaluation and (node.id, trait.output) in self.checked_counts
                            and ((keys and self.counts.joined_row_bound(source, keys) <= 1)
                                 or singleton_numbered_group(node, self.nodes))):
                        # This bound holds at the actual producer and is
                        # consumed only by a directly attached guard.
                        self.singleton_counts.add((node.id, trait.output))
                bound = self.terms.finite_bound(source, node.input, trait.input)
                if bound is not None and trait.function in {"sum", "avg"}:
                    self.terms.finite_bounds[output] = min(decimal.INF - 1, source.max_rows * bound)
                    if trait.function == "sum":
                        # The groups partition their input bag, so the sum of
                        # their absolute finite totals cannot exceed its bound.
                        total = self.terms.finite_sum_bound(source, node.input, trait.input)
                        self.terms.finite_totals[group, output] = total
                        if not moved and source.columns[trait.input] in self.terms.finite_decimals and total < decimal.INF:
                            self.terms.finite_decimals.add(output)
            else:
                raise OutsideAlgebra
        lifted = (self.terms.projected_predicates(moved, {source.columns[name]: group_key(name) for name in node.keys})
                  if moved else frozenset())
        if selected:
            lifted |= self.selected.project(selected, {source.columns[name]: group_key(name) for name in node.keys})
        rows = LogicalRows(frozenset((group,)), lifted, columns, source.max_rows if keys else 1, exactly_one=not keys)
        if self.before_evaluation and keys:
            rows = replace(rows, max_rows=self.counts.group_bound(source.max_rows, keys, source.predicates))
        # A fixed tuple selects at most one group, including for NULL
        # and Decimal NaN. This does not add SQL equality links.
        if self.schemas is not None and all(is_exact_group_type(self.schemas[node.input][k].type) for k in node.keys):
            projected = {source.columns[k]: group_key(k) for k in node.keys}
            self.counts.record_group(group, source, projected)
            if node.id == self.bound_group:
                # Every emitted group needs a distinct contributing row
                # with this tuple. If it fixes all keys, there is at most
                # one group. Keep this bound local to the requested bag:
                # its input predicates may not hold at other uses.
                fixed_inputs = {source.columns[name] for name in self.fixed_keys}
                maximum, fixed = self.counts.joined_row_facts(source, fixed_inputs, infer_constants=True)
                self.source_key_bound = min(1, maximum) if keys <= fixed else maximum
        # A lifted predicate can restrict the observed bag to one key
        # without restricting the group factor before that predicate.
        maximum = self.counts.group_bound(source.max_rows, keys, domain[1]) if node.keys else rows.max_rows
        self.record_factor(node, rows, maximum)
        self.record_types(node, rows)
        return self.normalized(rows)

    def sort_rows(self, node: Sort) -> LogicalRows:
        source = self.visit(node.input)
        if (self.rules.pick_scalar and node.limit is None and source.limit is not None
                and closed_single_pick(node.input, self.nodes, self.virtual_sites) is not None):
            return source
        source.bag()
        order = tuple((source.columns[k.column], k.ascending, k.nulls_first, k.comparison) for k in node.order)
        limit = None if node.limit is None else (self.terms.scalar(node.limit, {}), None)
        rows = replace(source, order=order, limit=limit)
        return self.normalized(rows)

    def limit_rows(self, node: Limit) -> LogicalRows:
        source = self.visit(node.input)
        count = node.count
        if source.limit is not None:
            # An outer client prefix at least as large as the SQL slice
            # retains it in full, including any earlier offset.
            prior = self.conditions.literals[source.limit[0]]
            if node.offset is None and count.value >= prior.value:
                return source
            inner = self.nodes[node.input]
            if (not isinstance(inner, Limit) or inner.offset is not None or node.offset is not None
                    or inner.count.kind != "literal" or count.kind != "literal"):
                raise OutsideAlgebra
            # Composing two adjacent prefixes keeps the shorter one.
            count = min((prior, count), key=lambda literal: literal.value)
        rows = replace(source, limit=(self.terms.scalar(count, {}),
                                      self.terms.scalar(node.offset, {}) if node.offset else None))
        return self.normalized(rows)
