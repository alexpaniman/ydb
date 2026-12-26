"""A sufficient bag-algebra equality check for validated logical plans.

A product enumerates one occurrence of each independent factor. Filters
constrain those tuples and projections name scalar expressions on them. A
group contributes one row per distinct key, or one row for global aggregation,
with traits computed from the same multiset of selected tuples. Terminal
ORDER BY and LIMIT apply to the resulting rows. Interning uses structural
equality, including the complete scalar operation and its argument bindings.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, field, replace
from typing import Collection, Mapping

from . import decimal
from .aggregate_inputs import fold_argument_deduplication, moment_kind
from .aggregate_stability import (
    AggregateFacts, aggregate_units, bounded_average_sums, common_rounded_integer, decimal_reduction,
    power_of_two_divisor, stable_aggregate, stable_decimal_sum,
)
from .bounds import (
    column_decimal_abs_sum, column_integer_range, column_text_limit, table_dependencies, table_key_row_bounds,
    table_rows,
)
from .group_cardinality import coefficient_filter_rejects, companion_group_rows, singleton_numbered_group
from .integral_average import group_profile, integral_average_input
from .integral_variance import integral_deviation_input, stable_variance_domain
from .ir import (
    Aggregate, AggregateTrait, AverageStateType, Column, EmptySource, ExistsSubplan, Expr, Filter, InSubplan,
    Join, Limit, OuterBind, Project, Projection, ScalarSubplan, Scan, ScanColumn, SnapshotError, Sort, UnionAll,
    WINDOW_FRAME_KINDS, WINDOW_KINDS, WINDOW_PARTITION_KINDS, WINDOW_PEER_ORDER_KINDS, _closed_probe_input,
    _conjuncts, _plan_descendants, _total_probe_expression, checked_concat_corridor, expression_columns,
    has_bound_body, plan_node_inputs, snapshot_expressions,
)
from .logical_terms import (
    LogicalRows, LogicalTerms, OutsideAlgebra, ResultSignature, TRANSITIVE_TYPES, TRUE, UNFILTERED_TEXT,
    VOID_LITERAL,
)
from .output_contract import without_optional_lift
from .row_cardinality import grouping_subset, outer_join_bound
from .scan_matching import match_scan_occurrences, scan_labels_for_aliases
from .types import (
    DOUBLE, INTEGER_TYPES, STORED_TEXT_BYTES, STRING_TYPES, integer_bounds, is_exact_group_type,
    key_matches_itself, partition_reduction_type,
)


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


def _padding_filters(plan, schemas):
    """Find filter uses that discard every NULL-extended row of an outer join."""
    joins = {n.id: n for n in plan.nodes if isinstance(n, Join) and n.kind in {"left", "right", "full"}}
    if not joins:
        return set()
    # A subquery bound at the filter can fail on an unmatched row even
    # when a different conjunct would discard that row.
    calls = {c for s in plan.subplans for c in s.consumers}
    return {f.id for f in plan.nodes if isinstance(f, Filter) and f.input in joins and f.id not in calls
            and _total_probe_expression(f.predicate) and _rejects_padding(joins[f.input], f.predicate, schemas)}


def required_filter_columns(predicate):
    """Direct operands of strict conjuncts must be present for TRUE."""
    # OR, NULL-safe equality and expressions like COALESCE cannot supply
    # this fact about a column nested inside them.
    return {a.column for term in _conjuncts(predicate)
            if term.kind in {"eq", "lt", "lte", "gt", "gte"} and not term.null_safe
            for a in term.args if a.kind == "column"}


def _rejects_padding(join, predicate, schemas):
    required = required_filter_columns(predicate)
    return ((join.kind == "left" or not required.isdisjoint(schemas[join.left]))
            and (join.kind == "right" or not required.isdisjoint(schemas[join.right])))


def _match_filtered_joins(plans, schemas, intern, row_bound, match_scalar_errors):
    """Compare complete results after discarding provably rejected padding.

    Moving a filter through a chain of outer joins can change which join
    lies immediately below it. Each reduction is valid on its own side.
    Try both together, then either alone. Never search subsets of sites.
    """
    filters = tuple(_padding_filters(s.plan, schema) for s, schema in zip(plans, schemas))
    if not any(filters):
        return None

    def signature(side, sites):
        try:
            return _signature(plans[side], intern, before_evaluation=True, fold_distinct=True, row_bound=row_bound,
                              schemas=schemas[side], padding_filters=sites,
                              match_scalar_errors=match_scalar_errors)
        except OutsideAlgebra:
            return None

    reduced = tuple(signature(i, sites) for i, sites in enumerate(filters))
    if reduced[0] is not None and reduced[0] == reduced[1]:
        return reduced[0].observation
    if all(filters):
        for i, result in enumerate(reduced):
            if result is not None and result == signature(1 - i, ()):
                return result.observation
    return None


def _padded_column(expr):
    expr = without_optional_lift(expr)
    return expr if expr.kind in {"column", "null"} else None


def _share_full_scans(snapshot, schemas):
    """Expose the underlying row of independently pruned reads to the partition lookup."""
    reads = defaultdict(list)
    consumers = {c for sub in snapshot.plan.subplans for c in sub.consumers}
    for node in snapshot.plan.nodes:
        if isinstance(node, Scan) and node.predicate is None and node.pushed_limit is None and node.id not in consumers:
            reads[node.table, node.storage].append(node)
    replacements = {}
    common = []
    if all(len(scans) == 1 for scans in reads.values()):
        return snapshot, schemas
    schemas = dict(schemas)
    for scans in reads.values():
        if len(scans) < 2:
            continue
        scan = scans[0]
        source = scan.id + ".full"
        while source in schemas:
            source += ".full"
        fields = {c.source: replace(schemas[n.id][c.output], name=c.source) for n in scans for c in n.columns}
        common.append(replace(scan, id=source, columns=tuple(ScanColumn(k, k) for k in fields), predicate_columns=()))
        schemas[source] = fields
        for n in scans:
            columns = tuple(Projection(c.output, Expr("column", column=c.source)) for c in n.columns)
            replacements[n.id] = Project(n.id, source, columns, False)
    # Each ordinary join port still visits the scan with a fresh row occurrence.
    nodes = (*common, *(replacements.get(n.id, n) for n in snapshot.plan.nodes))
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes)), schemas


def _partition_window_join(join, group, row_input, aliases, schemas):
    """A complete lookup of the row's own partition supplies one aggregate value per row."""
    if (not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all
            or not group.aggregates or len(join.keys) != len(group.keys)):
        return None

    def origin(node_id):
        if node_id in aliases:
            return aliases[node_id]
        return node_id, {k: k for k in schemas[node_id]}

    source, rows = origin(row_input)
    other, grouped = origin(group.input)
    if source != other:
        return None
    links = [(k.left, k.right) if row_input == join.left else (k.right, k.left) for k in join.keys]
    if {key for _, key in links} != set(group.keys):
        return None
    for (field, key), link in zip(links, join.keys):
        column = schemas[group.input][key]
        if (rows[field] != grouped[key] or not is_exact_group_type(column.type)
                or not key_matches_itself(column.type, column.nullable, equal_nulls=link.equal_nulls)):
            return None
    partition = tuple(grouped[key] for key in group.keys)
    columns = {name: VOID_LITERAL if value is None else Expr("column", column=value) for name, value in rows.items()}
    columns.update((key, Expr("column", column=grouped[key])) for key in group.keys)
    for trait in group.aggregates:
        column = schemas[group.input][trait.input]
        result = partition_reduction_type(trait.function, column.type, column.nullable)
        if result is None or trait.distinct or trait.unwrap:
            return None
        dtype, nullable = result
        widened = not group.keys and trait.function != "count"
        if trait.output_type != dtype or trait.output_nullable != (nullable or widened):
            return None
        state = AverageStateType(decimal.sum_type(dtype), "Uint64", column.nullable) if trait.function == "avg" else None
        if trait.state != state:
            return None
        columns[trait.output] = Expr("window_" + trait.function, result_type=dtype, nullable=nullable,
                                     window_input=grouped[trait.input], partition_by=partition)
    return Project(join.id, source, tuple(Projection(name, expr) for name, expr in columns.items()), False, True)


def _passive_storage_double(nodes, schemas):
    """This fragment can copy stored IEEE payloads but never interprets them."""
    if schemas is None:
        return False
    for node in nodes.values():
        if isinstance(node, Scan):
            if node.predicate is not None:
                return False
        elif isinstance(node, Project):
            if any(c.expression.kind != "column" and not (
                    c.expression.kind in {"void", "literal"} and c.expression.result_type != DOUBLE) for c in node.columns):
                return False
        elif isinstance(node, Aggregate):
            operands = (*node.keys, *(t.input for t in node.aggregates))
            # A Double result from integer arguments does not inspect a
            # stored Double. It still needs the ordinary stability proof.
            if any(schemas[node.input][k].type == DOUBLE for k in operands):
                return False
        elif not isinstance(node, (EmptySource, Limit)):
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
    result, singleton = _signature(body, intern, before_evaluation=True, fold_distinct=True, row_bound=bound, schemas=schemas,
                        formal_bindings=formal)
    return intern(("scalar body", result, subplan.output.type)), singleton


@dataclass(frozen=True)
class MomentSummary:
    maximum: int
    unstable: frozenset[str]
    stable_with_multiple_groups: bool


def _stable_with_multiple_groups(counts, source, keys, unstable):
    """Only for a comparison that separately proves the single-group case."""
    if not unstable:
        return True
    # At least one row belongs to another group. Use the complete input
    # bound here. Subtracting from a per-key bound would be unsound.
    remaining = max(0, counts.product_bound(source) - 1)
    if all(stable_aggregate(t, remaining, facts) for t, facts in unstable.values()):
        return True
    # A singleton dimension or a filter can fix every key even when
    # the number of copies of that key is otherwise unrestricted.
    _, fixed = counts.joined_row_facts(source, (), infer_constants=True)
    return keys <= fixed


def _scheduled_trait(t, decimal_only):
    if decimal_only:
        return decimal_reduction(t)
    return integral_average_input(t) or integral_deviation_input(t)


@dataclass
class _ScheduledReductions:
    """Only these sites may use matched visits instead of order independence."""
    sites: set[str]
    decimal_only: bool
    matches: dict[int, tuple[str, tuple]] = field(default_factory=dict)

    def record(self, group, node_id, lanes):
        if group in self.matches:
            raise OutsideAlgebra
        self.matches[group] = node_id, lanes


@dataclass(frozen=True, slots=True)
class _RewriteRules:
    """Optional normalizations. Trying a rule never establishes equality by itself."""

    scan_labels: Mapping[str, int] | None
    fold_distinct: bool
    fold_deviation: bool
    fold_partition_joins: bool
    padding_filters: Collection[str]
    match_scalar_errors: bool


@dataclass(frozen=True, slots=True)
class _InputPremises:
    """Conditional checks may transport only premises recorded on the original input."""

    group_limits: dict[tuple, int] | None
    initial_group_limit: int | None
    moment_inputs: set[tuple] | None
    record_moment_inputs: bool
    include_deviation: bool
    concat_inputs: set[int] | None
    record_concat_inputs: bool


@dataclass(frozen=True, slots=True)
class _Question:
    """A full result, a fact about a particular input, or a correlated body."""

    bound_root: str | None
    checked_columns: tuple[str, ...]
    group_columns: tuple[str, ...]
    summarize_moments: bool
    formal_bindings: Mapping[str, int] | None


class _Algebra:
    """Build one signature in one proof attempt.

    Each edge binds a fresh occurrence. Sharing an IR node does not make
    two uses of a table refer to the same physical row. The two sides of a
    comparison share only term identities and explicit input premises.
    """

    def __init__(self, snapshot, intern, before_evaluation, row_bound, schemas, rules, premises,
                 question, joint_reductions):
        if snapshot.stage_graph is not None:
            raise OutsideAlgebra
        if rules.fold_partition_joins:
            snapshot, schemas = _share_full_scans(snapshot, schemas)
        self.snapshot = snapshot
        self.nodes = snapshot.plan.node_map()
        self.catalog = snapshot.table_map()
        self.schemas = schemas
        self.intern = intern
        self.before_evaluation = before_evaluation
        self.row_bound = row_bound
        self.rules = rules
        self.premises = premises
        self.question = question
        self.joint_reductions = joint_reductions
        self.instances = Counter()
        self.running_windows = set()
        self.bound_group, self.fixed_keys = (
            grouping_subset(self.nodes, question.bound_root, question.group_columns)
            if question.group_columns else (None, ())
        )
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
        self._check_scalar_mode()
        self.terms = LogicalTerms(intern, before_evaluation, schemas)
        self.conditions = self.terms.conditions
        self.counts = self.terms.counts
        self.text = self.terms.text
        self.union_layouts = {}
        self.companion_bounds = {}
        self.deduplications = {}
        self.alias_chains = self._column_copies()

        # Keep visits linear in the stored graph, even if a chain of
        # shared producers would expand into an exponential tree. This
        # also bounds the bit length of exact products of scan limits.
        # Never clamp a cardinality at Decimal infinity. A SUM certificate
        # distinguishes exactly 10**35 from larger absolute bounds.
        inputs = sum(len(plan_node_inputs(n)) for n in self.nodes.values())
        self.remaining_visits = max(128, 8 * max(len(self.nodes), 1 + inputs))

    def result(self):
        if self.question.bound_root is not None:
            rows = self.visit(self.question.bound_root)
            if self.question.summarize_moments:
                return rows if isinstance(rows, MomentSummary) else None
            if self.question.group_columns:
                maximum = self.counts.joined_row_bound(rows, {rows.columns[k] for k in self.question.group_columns})
                return maximum if self.source_key_bound is None else min(maximum, self.source_key_bound)
            return (self.counts.checked_demand(rows, self.question.checked_columns)
                    if self.question.checked_columns else self.counts.product_bound(rows))
        root = self.visit(self.snapshot.plan.root)
        result = ResultSignature(
            root.factors, root.predicates, tuple(root.columns[c] for c in self.snapshot.plan.output),
            frozenset(self.scalar_errors), root.order, root.limit,
        )
        if self.question.formal_bindings is not None:
            return result, self.counts.joined_row_bound(root, self.formal_values) <= 1
        return result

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
            if not self.before_evaluation or (
                    any(c.type == DOUBLE for t in self.snapshot.tables for c in t.columns)
                    and not _passive_storage_double(self.nodes, self.schemas)):
                raise OutsideAlgebra
            # A computed Double can occur even with an all-integer catalog.
            # Grouping may choose different payloads for the same key. The
            # exact-value bag algebra cannot substitute one for another.
            if self.schemas is not None and any(
                    isinstance(n, Aggregate) and any(self.schemas[n.input][k].type == DOUBLE
                        for k in (*n.keys, *(t.input for t in n.aggregates if t.distinct)))
                    for n in self.nodes.values()):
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

    def visit(self, node_id, *, matched_only=False):
        if node_id in self.alias_chains:
            source, names = self.alias_chains[node_id]
            # A non-topological snapshot can leave another alias at the end of
            # the chain. Charge the ordinary visit in that case.
            if source not in self.alias_chains:
                rows = self.visit(source)
                return replace(rows, columns={name: rows.columns[k] if k is not None else self.terms.scalar(VOID_LITERAL, {})
                                              for name, k in names.items()})
        self.remaining_visits -= 1
        if self.remaining_visits < 0:
            raise OutsideAlgebra
        node = self.nodes[node_id]
        if matched_only:
            # Only this use discards every unmatched row. Keep the original
            # join for other consumers and the complete filter for matches.
            node = replace(node, kind="inner")
        partition_join = False
        if (self.rules.fold_partition_joins and isinstance(node, Join) and node.predicate == TRUE
                and (node.kind == "inner" or node.kind == "cross" and not node.keys)):
            window = (_partition_window_join(node, self.nodes[node.right], node.left, self.alias_chains, self.schemas)
                      or _partition_window_join(node, self.nodes[node.left], node.right, self.alias_chains, self.schemas))
            if window is not None:
                # The ordinary window proof below checks finite sums, count
                # capacity and the complete input bag at the current bound.
                node = window
                partition_join = True
        if isinstance(node, Scan) and node.pushed_limit is None:
            return self.scan_rows(node)
        if isinstance(node, OuterBind) and self.question.formal_bindings is not None:
            return self.bound_rows(node)
        if isinstance(node, EmptySource):
            return LogicalRows(frozenset(), frozenset(), {}, 1, exactly_one=True)
        if isinstance(node, Project):
            return self.project_rows(node, partition_join)
        if isinstance(node, Filter):
            return self.filter_rows(node)
        if isinstance(node, UnionAll) and not node.ordered:
            return self.union_rows(node)
        if isinstance(node, Join):
            return self.join_rows(node)
        if isinstance(node, Aggregate) and node.phase in {"undefined", "final"}:
            return self.group_rows(node)
        if isinstance(node, Sort) and node.phase == "undefined":
            return self.sort_rows(node)
        if isinstance(node, Limit) and node.phase == "undefined" and not node.ensure_at_most_one:
            return self.limit_rows(node)
        raise OutsideAlgebra

    def normalized(self, rows: LogicalRows) -> LogicalRows:
        return self.terms.normalize_equalities(rows) if len(rows.predicates) >= 2 else rows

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
                if self.schemas[node.id][name].type in TRANSITIVE_TYPES
            })

    def scan_rows(self, node: Scan) -> LogicalRows:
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
        self.counts.required_values.update(value for name, value in available.items() if not declared[name].nullable)
        fields = {name: value for name, value in available.items() if declared[name].type in TRANSITIVE_TYPES}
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
        if node.dependency not in self.question.formal_bindings:
            raise OutsideAlgebra
        value = self.intern((
            "formal scalar argument", self.question.formal_bindings[node.dependency], node.type, node.nullable,
        ))
        self.formal_values.add(value)
        if node.type in TRANSITIVE_TYPES:
            self.conditions.equality_types[value] = node.type
        if not node.nullable:
            self.counts.required_values.add(value)
        rows = replace(rows, columns=rows.columns | {node.local_column: value})
        return self.normalized(rows)

    def project_rows(self, node: Project, partition_join: bool) -> LogicalRows:
        source = self.visit(node.input)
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
                         and self.terms.call(Expr("exists"), (value,)) not in source.predicates)):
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
        if node.logical_window and any(c.expression.kind in WINDOW_PEER_ORDER_KINDS for c in node.columns):
            # All functions of one native Window see the same tie order.
            # Separate invocations can choose independently. A producer
            # shared by two consumers would have to preserve their joint
            # choices; leave that DAG to the reference evaluator.
            if not self.before_evaluation or node.id in self.running_windows:
                raise OutsideAlgebra
            choice = len(self.running_windows)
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
                if self.premises.concat_inputs is not None:
                    # The caller bounded this typed expression on every row
                    # of its Initial producer. Transfer the premise only to
                    # the same eligible bag and the same ordered arguments.
                    if self.premises.record_concat_inputs:
                        self.premises.concat_inputs.add(value)
                    if value not in self.premises.concat_inputs:
                        raise OutsideAlgebra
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
            if expr.kind in WINDOW_FRAME_KINDS or expr.kind == "window_dense_rank" or (
                    whole_partition and expr.result_type in {DOUBLE, "Interval"}):
                # Keep frame membership, exactness and accumulator
                # obligations in the row evaluator.
                raise OutsideAlgebra
            # Rank, row numbers and COUNT restart in each partition. Even a
            # large join can have a small bound once these keys are fixed.
            if (self.before_evaluation and (not whole_partition or expr.kind == "window_count")
                    and source.max_rows >= 1 << 64
                    and self.counts.joined_row_bound(source, partition) >= 1 << 64):
                raise OutsideAlgebra
            if self.before_evaluation and expr.kind in {"window_sum", "window_avg", "window_rows_sum"}:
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
            if expr.kind in WINDOW_PEER_ORDER_KINDS:
                if choice is None or (expr.kind == "window_row_number" and not partition and not order):
                    raise OutsideAlgebra
                # Couple a permutation of this exact bag within each peer
                # group. The selected prefix includes this row occurrence.
                spec = replace(spec, window_name=None, execution_order=None)
                return self.intern(("rows window", domain, spec, partition, order, argument, choice))
            if expr.kind == "window_rank":
                # The definition name is local to this Project. ANSI ranks
                # use the partition and peer order and emit no ordering.
                spec = replace(spec, window_name=None)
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

    def filter_rows(self, node: Filter) -> LogicalRows:
        source = self.visit(node.input, matched_only=node.id in self.rules.padding_filters)
        source.bag()
        source, columns = self.bind_subplans(node, source)
        rows = replace(source, predicates=source.predicates | self.terms.conjuncts(node.predicate, columns),
                       exactly_one=False)
        return self.normalized(rows)

    def union_rows(self, node: UnionAll) -> LogicalRows:
        sources = []
        for arm in node.inputs:
            source = self.visit(arm.node)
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
            if lcol.type != rcol.type or lcol.type not in TRANSITIVE_TYPES:
                continue
            column = lcol if lookup_left else rcol
            value = lookup.columns[column.name]
            matched.add(value)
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

    def join_rows(self, node: Join) -> LogicalRows:
        left, right = self.visit(node.left), self.visit(node.right)
        lvars, lp = left.bag()
        rvars, rp = right.bag()
        if lvars & rvars:
            # A collision would bind two row occurrences to one variable.
            raise OutsideAlgebra
        marked = self.marked_left_join(node, left, right)
        if marked is not None:
            return marked
        columns = left.columns | right.columns

        present = set()
        if self.before_evaluation and self.schemas is not None and any(k.equal_nulls for k in node.keys):
            for side in (left, right):
                for predicate in self.conditions.comparisons.keys() & side.predicates:
                    op, args = self.conditions.comparisons[predicate]
                    if op.kind in {"eq", "lt", "lte", "gt", "gte"} and not op.null_safe:
                        present.update(args)

        def join_key(k):
            pair = (left.columns[k.left], right.columns[k.right])
            if k.equal_nulls:
                # For exact scalar keys the two comparisons differ only
                # when both values are NULL. Facts are local to the
                # inputs of this join, before either side is padded.
                if self.before_evaluation and self.schemas is not None:
                    a, b = self.schemas[node.left][k.left], self.schemas[node.right][k.right]
                    if (a.type == b.type and a.type in TRANSITIVE_TYPES
                            and (not a.nullable or not b.nullable or pair[0] in present or pair[1] in present)):
                        return self.terms.call(Expr("eq"), pair)
                # Like a null-safe filter, this fixes one side given
                # the other without proving that either is non-NULL.
                key = self.intern(("not distinct", *sorted(pair)))
                self.counts.null_safe_equalities[key] = pair
                return key
            return self.terms.call(Expr("eq"), pair)
        keys = frozenset(join_key(k) for k in node.keys)
        matches = keys | self.terms.conjuncts(node.predicate, columns)
        if node.kind in {"cross", "inner"}:
            maximum = left.max_rows * right.max_rows
            if self.before_evaluation and node.keys:
                if self.unique_join_side(node, right, False):
                    maximum = min(maximum, left.max_rows)
                if self.unique_join_side(node, left, True):
                    maximum = min(maximum, right.max_rows)
            rows = LogicalRows(lvars | rvars, lp | rp | matches, columns, maximum)
        elif node.kind in {"left_semi", "left_anti", "right_semi", "right_anti"}:
            outer, inner = (left, right) if node.kind.startswith("left") else (right, left)
            retains = self.terms.exists(inner, matches)
            if node.kind.endswith("anti"):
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
            bound = outer_join_bound(node.kind, lmax, rmax)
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
                columns[sub.binding] = self.terms.exists(inner, matches)
            else:
                assert isinstance(sub, InSubplan)
                # Only a positive Filter conjunct can identify SQL UNKNOWN with FALSE.
                # Preserve all three outcomes wherever membership itself is observed.
                if decimal.is_type(sub.lookup.type) or sub.lookup.type == DOUBLE:
                    raise OutsideAlgebra
                deps = {k: columns[k] for k in sub.dependencies}
                scope = deps | inner.columns
                matches = self.terms.conjuncts(sub.predicate, scope) if sub.predicate else frozenset()
                element = (self.terms.scalar(sub.element, scope) if sub.element is not None
                           else inner.columns[sub.output.column])
                if sub.nullable and (sub.lookup.nullable or sub.output.nullable):
                    direct = Expr("column", column=sub.binding)
                    if not isinstance(node, Filter) or any(
                            c != direct and sub.binding in expression_columns(c) for c in _conjuncts(node.predicate)):
                        columns[sub.binding] = self.intern((
                            "nullable SQL membership", inner.bag(), matches, columns[sub.lookup.column], element,
                        ))
                        continue
                key = self.terms.call(Expr("eq"), (columns[sub.lookup.column], element))
                columns[sub.binding] = self.terms.exists(inner, matches | {key})
        return source, columns

    def rejected_variance_group(self, group, source, intervals, count, group_constants):
        ranges = {}
        for trait in group.aggregates:
            if (not trait.state or trait.state.kind != "binary64_variance_v1"
                    or trait.state.source_type not in INTEGER_TYPES):
                continue
            field = source.columns[trait.input]
            low, end = integer_bounds(trait.state.source_type)
            lo, hi = self.terms.stored_integer_intervals.get(field, (low, end - 1))
            start, stop = intervals.get(field, (low, end))
            ranges[trait.input] = max(lo, start), min(hi, stop - 1)
        constants = {name for name in ranges if source.columns[name] in group_constants}
        return bool(ranges) and coefficient_filter_rejects(self.snapshot.plan, self.nodes, group, ranges, count, constants)

    def group_rows(self, node: Aggregate) -> LogicalRows | MomentSummary:
        node_id = node.id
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
        source = self.visit(node.input)
        if counts_rows and source.limit is not None and source.limit[1] is None:
            prefix = self.nodes[node.input]
            while (isinstance(prefix, Project) and not prefix.logical_window and prefix.id not in self.bindings
                   and all(_total_probe_expression(c.expression) and not c.error_on_null and not c.require_total
                           and c.require_at_most_one is None for c in prefix.columns)):
                prefix = self.nodes[prefix.input]
            if (isinstance(prefix, Limit) and prefix.offset is None and not prefix.ensure_at_most_one
                    and prefix.count.kind == "literal" and 0 < prefix.count.value < 2**64
                    and _closed_probe_input(prefix.input, self.nodes, self.virtual_sites)):
                # Every retained row contributes exactly one. A global
                # COUNT returns one row even when the prefix is empty.
                domain = replace(source, limit=None)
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
        rejected = None
        scheduled = self.joint_reductions is not None and node.id in self.joint_reductions.sites
        if self.before_evaluation:
            assumed_maximum = None
            if self.premises.group_limits is not None or self.premises.moment_inputs is not None:
                shape = source.bag(), keys
                original = node is self.nodes[node_id]
                # The exact (key, integer) deduplication also used by
                # moment_requirements preserves the DISTINCT histogram.
                # Its input cardinality can be larger than its output.
                deduplicated = (not original and len(node.aggregates) == 1
                                and node.aggregates[0].function == "stddev_samp" and node.aggregates[0].distinct)
                if ((self.premises.initial_group_limit is not None and original)
                        or self.premises.record_moment_inputs and (original or deduplicated)):
                    # Anchor the premise on an actual Initial group over a
                    # positive relational input. A folded deduplication
                    # can consume more rows than the original aggregate.
                    # IN and EXISTS supply predicates over their captured
                    # input bags. Include those inputs in the admission
                    # check. Scalar bindings can instead fail or add a
                    # factor and need their own cardinality proof.
                    inputs = set(_plan_descendants(self.nodes, node.input))
                    for sub in self.snapshot.plan.subplans:
                        inputs.update(_plan_descendants(self.nodes, sub.root))
                    if (all(isinstance(sub, (InSubplan, ExistsSubplan)) for sub in self.snapshot.plan.subplans)
                            and all(isinstance(n, Filter) or isinstance(n, Scan) and n.pushed_limit is None
                                    or isinstance(n, Project) and not n.logical_window
                                    or isinstance(n, Join) and n.kind in {"cross", "inner"}
                                    for n in (self.nodes[k] for k in inputs))):
                        if self.premises.initial_group_limit is not None and original:
                            self.premises.group_limits[shape] = self.premises.initial_group_limit
                        if self.premises.record_moment_inputs and self.snapshot.semantic_mode is not None:
                            for trait in node.aggregates:
                                kind = moment_kind(trait, self.premises.include_deviation)
                                if kind is not None:
                                    self.premises.moment_inputs.add((shape, source.columns[trait.input], kind))
                # The other endpoint needs the identical bag *and* keys,
                # including predicates, aliases and repeated occurrences.
                assumed_maximum = self.premises.group_limits.get(shape) if self.premises.group_limits is not None else None
            intervals = {}
            divisors = {}
            if any(t.function in {"avg", "stddev_samp"} for t in node.aggregates):
                intervals = self.counts.filtered_intervals(source.predicates)
                for predicate in self.terms.predicate_divisors.keys() & source.predicates:
                    field, scale = self.terms.predicate_divisors[predicate]
                    divisors[field] = max(divisors.get(field, 1), scale)
            group_maximum = None
            group_constants = keys
            # Only a request for facts about this exact group can keep
            # going past an unstable lane. It cannot emit a bag signature.
            unstable = {} if self.question.summarize_moments and node.id == self.question.bound_root else None
            for t in node.aggregates:
                value = source.columns[t.input]
                if scheduled and _scheduled_trait(t, self.joint_reductions.decimal_only):
                    if t.function == "avg" and decimal_reduction(t) and source.max_rows >= 1 << 64:
                        if not keys or self.counts.joined_row_bound(source, keys) >= 1 << 64:
                            raise OutsideAlgebra
                    continue
                if (self.premises.moment_inputs is not None
                        and (shape, value, moment_kind(t, self.premises.include_deviation)) in self.premises.moment_inputs):
                    continue
                magnitude = self.terms.integral_magnitudes.get(value)
                divisor = max(self.terms.integral_divisors.get(value, 1), divisors.get(value, 1))
                converted = self.terms.converted_constants.get(value)
                # Scan sizes and half-open filter intervals both bound
                # the number of consecutive integer positions spanned.
                domain_size = self.counts.field_domain_sizes.get(value)
                if value in intervals:
                    low, high = intervals[value]
                    domain_size = min(domain_size, high - low) if domain_size is not None else high - low
                    selected = max(abs(low), abs(high - 1)) if low < high else 0
                    magnitude = min(magnitude, selected) if magnitude is not None else selected
                    if high == low + 1:
                        divisor = max(divisor, power_of_two_divisor(low))
                    if converted is None:
                        converted = common_rounded_integer(low, high - 1)
                units = aggregate_units(t, magnitude, divisor, converted)
                constant = value in group_constants or value in self.conditions.literals or converted is not None
                three_point_span = domain_size is not None and domain_size - 1 <= 2 * divisor
                facts = AggregateFacts(
                    finite_sum_bound=self.terms.finite_sum_bound(source, node.input, t.input), units=units,
                    finite_input_bound=self.terms.finite_bound(source, node.input, t.input),
                    constant_input=constant, three_point_span=three_point_span,
                    finite_inputs=value in self.terms.finite_decimals,
                    one_sided=(t.function in {"sum", "avg"} and decimal.is_type(t.output_type)
                               and self.terms.one_sided_sum(value, source.predicates, keys)),
                )
                if stable_aggregate(t, source.max_rows, facts):
                    continue
                if keys or assumed_maximum is not None:
                    if group_maximum is None:
                        # The legacy integral AVG model has a separate
                        # exact-domain check even for repeated large inputs.
                        group_maximum, group_constants = self.counts.joined_row_facts(
                            source, keys, infer_constants=self.snapshot.semantic_mode is not None)
                        if assumed_maximum is not None:
                            group_maximum = min(group_maximum, assumed_maximum)
                    amount = facts.finite_input_bound
                    if amount is not None:
                        facts = replace(facts, finite_sum_bound=min(facts.finite_sum_bound, group_maximum * amount))
                    # The first trait that needs a tighter bound can
                    # discover a constant via a join or dependency.
                    if value in group_constants:
                        facts = replace(facts, constant_input=True)
                    if stable_aggregate(t, group_maximum, facts):
                        continue
                maximum = source.max_rows if group_maximum is None else group_maximum
                deviation = integral_deviation_input(t, allow_distinct=True)
                if deviation and t.distinct:
                    # The Welford kernel sees each surviving raw integer
                    # once. Only its arithmetic uses the reduced count.
                    # The group identity and signature retain DISTINCT.
                    maximum = min(maximum, 1 if value in keys else self.counts.distinct_nonnull_bound(source, keys, value))
                    if stable_aggregate(replace(t, distinct=False), maximum, facts):
                        continue
                if (maximum == 3 and deviation and not t.distinct
                        and self.counts.distinct_nonnull_bound(source, keys, value) <= 2):
                    facts = replace(facts, at_most_two_values=True)
                    if stable_aggregate(t, maximum, facts):
                        continue
                if self.question.bound_root is not None and unstable is None:
                    raise OutsideAlgebra
                average = integral_average_input(t, allow_distinct=True)
                if average and units is not None and converted is None:
                    # DISTINCT keeps one occurrence of each source integer
                    # before conversion. Different integers can still round
                    # to the same Double and must contribute separately.
                    per_value = 1 if t.distinct else self.counts.joined_row_bound(source, keys | {value}, nonnull=(value,))
                    choices = self.terms.integer_choices(value, source.predicates)
                    if choices is not None and self.snapshot.semantic_mode is not None:
                        lo, end = integer_bounds(t.state.source_type)
                        allowed = ((x, min(per_value, maximum)) for x in choices if lo <= x < end)
                        if group_profile(t.state.source_type, allowed, subbag_row_limit=maximum)["admitted"]:
                            continue
                    if per_value < maximum:
                        lo, hi = self.terms.stored_integer_intervals.get(value, (-units * divisor, units * divisor))
                        start, stop = intervals.get(value, (lo, hi + 1))
                        low = max(-units, (max(lo, start) + divisor - 1) // divisor)
                        high = min(units, min(hi, stop - 1) // divisor)
                        if bounded_average_sums(low, high, maximum, per_value):
                            continue
                # A projection can use all facts about this group's
                # input, including a DISTINCT value bound. It cannot
                # assume a particular HAVING or downstream join.
                if unstable is not None and (average or deviation or decimal_reduction(t)):
                    unstable[t.output] = (t, facts)
                    continue
                if (self.question.bound_root is not None or t.state is None or t.state.kind not in
                        {"binary64_variance_v1", "integral_double_v1"}):
                    raise OutsideAlgebra
                if not t.unwrap and not t.distinct:
                    if rejected is None:
                        rejected = self.rejected_variance_group(node, source, intervals, maximum, group_constants)
                    if rejected:
                        continue
                if node.id not in self.companion_bounds:
                    companion = companion_group_rows(self.snapshot.plan, self.nodes, node, self.schemas)
                    if companion is not None:
                        reserve, shared = companion
                        # Both distinct groups lie in this one slice of the
                        # same input bag. The partner consumes its reserve here.
                        capacity = self.counts.joined_row_bound(source, {source.columns[name] for name in shared})
                        companion = max(0, capacity - reserve)
                    self.companion_bounds[node.id] = companion
                observable = self.companion_bounds[node.id]
                if observable is not None and stable_aggregate(t, observable, facts):
                    continue
                if self.snapshot.semantic_mode is not None and deviation:
                    lo, end = integer_bounds(t.state.source_type)
                    start, stop = intervals.get(value, (lo, end))
                    low, high = self.terms.stored_integer_intervals.get(value, (lo, end - 1))
                    low, high = max(low, start), min(high, stop - 1)
                    choices = self.terms.integer_choices(value, source.predicates)
                    if choices is None and high - low < 8:
                        choices = range(low, high + 1)
                    if choices is not None and len(choices) <= 8:
                        allowed = tuple(sorted(x for x in choices if low <= x <= high and x % divisor == 0))
                        if observable is not None:
                            maximum = min(maximum, observable)
                        copies = 1 if t.distinct else self.counts.joined_row_bound(source, keys | {value}, nonnull=(value,))
                        if stable_variance_domain(allowed, copies, maximum):
                            continue
                raise OutsideAlgebra
            if unstable is not None:
                maximum = self.counts.joined_row_bound(source, keys) if keys else source.max_rows
                return MomentSummary(maximum, frozenset(unstable),
                                     _stable_with_multiple_groups(self.counts, source, keys, unstable))
        arguments = source.columns
        if scheduled:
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
            self.joint_reductions.record(group, node.id, lanes)
        else:
            # A comparison on grouping keys accepts or discards the entire
            # group, including its NULL members. A keyless aggregate always
            # produces a row, so no input predicate moves across it.
            domain, moved = self.conditions.separate(source.bag(), keys.intersection(self.conditions.equality_types))
            # Only identify two uses of the relaxed aggregate when both
            # endpoint paths independently established that every group fails HAVING.
            group = self.intern(("filtered group" if rejected else "group", domain, keys))

        def group_key(name):
            value = source.columns[name]
            key = self.intern(("group key", group, value))
            if value in self.terms.finite_decimals:
                self.terms.finite_decimals.add(key)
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
                or (trait.function == "avg" and trait.state is not None
                    and trait.state.kind in {"integral_double_v1", "decimal"})
                or (self.before_evaluation and trait.function == "stddev_samp" and trait.state is not None
                    and trait.state.kind == "binary64_variance_v1")
            ):
                spec = replace(trait, input="", output="")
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


def _signature(snapshot, intern, *, before_evaluation=False, fold_distinct=False, fold_deviation=False, row_bound=decimal.INF,
               schemas=None, scan_labels=None, bound_root=None, checked_columns=(), group_columns=(),
               group_limits=None, initial_group_limit=None, moment_inputs=None, record_moment_inputs=False, include_deviation=False,
               concat_inputs=None, record_concat_inputs=False, match_scalar_errors=False, fold_partition_joins=False,
               formal_bindings=None, padding_filters=(), joint_reductions=None, summarize_moments=False):
    rules = _RewriteRules(scan_labels, fold_distinct, fold_deviation, fold_partition_joins,
                          padding_filters, match_scalar_errors)
    premises = _InputPremises(group_limits, initial_group_limit, moment_inputs, record_moment_inputs,
                              include_deviation, concat_inputs, record_concat_inputs)
    question = _Question(bound_root, checked_columns, group_columns, summarize_moments, formal_bindings)
    return _Algebra(snapshot, intern, before_evaluation, row_bound, schemas, rules, premises,
                    question, joint_reductions).result()


def moment_summary(side, group: Aggregate, bound) -> MomentSummary | None:
    """Classify numeric outputs in one pass over the group input, before any consumer."""
    identifiers = {}
    try:
        return _signature(side.snapshot, lambda k: identifiers.setdefault(k, len(identifiers)),
                          before_evaluation=True, row_bound=bound, schemas=side.schemas,
                          bound_root=group.id, summarize_moments=True)
    except OutsideAlgebra:
        return None


def input_cardinality_bound(snapshot, node, row_bound, schemas, *, checked_columns=(), group_columns=()):
    """Bound producer rows, rows per grouping tuple, or a checked prefix."""
    identifiers = {}
    try:
        return _signature(snapshot, lambda k: identifiers.setdefault(k, len(identifiers)), before_evaluation=True,
                          row_bound=row_bound, schemas=schemas, bound_root=node,
                          checked_columns=checked_columns, group_columns=group_columns)
    except OutsideAlgebra:
        return None


def _reduction_scan(plan, decimal_only):
    """Find one complete scan feeding an aggregate through total row-local operations."""
    if plan.subplans:
        return None
    nodes = plan.node_map()
    node = nodes[plan.root]
    while isinstance(node, Project):
        if node.logical_window or any(c.expression.kind != "column" for c in node.columns):
            return None
        node = nodes[node.input]
    if (not isinstance(node, Aggregate) or node.phase != "undefined" or node.distinct_all
            or not any(_scheduled_trait(t, decimal_only) for t in node.aggregates)
            or (decimal_only and any(t.distinct or t.unwrap for t in node.aggregates))):
        return None
    site = node.id
    node = nodes[node.input]
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Filter):
            if not _total_probe_expression(node.predicate):
                return None
        elif (node.logical_window or not node.ordered
              or any(c.error_on_null or c.require_total or c.require_at_most_one is not None
                     or not _total_probe_expression(c.expression) for c in node.columns)):
            return None
        node = nodes[node.input]
    if isinstance(node, Scan) and node.pushed_limit is None:
        return replace(node, id=""), site
    return None


def _matching_scan_reductions(before, after, schemas, row_bound, intern, *, decimal_only=False):
    """Transport a single scan's choices in both directions, including duplicate rows.

    The scan itself must match. For each scan occurrence the signatures must
    select the same row and produce the same ordered key and argument tuple.
    Keep the order and multiplicity of the accumulator states as well.
    """
    first = _reduction_scan(before.plan, decimal_only)
    if first is None:
        return False
    second = _reduction_scan(after.plan, decimal_only)
    if second is None or first[0] != second[0]:
        return False

    def signature(snapshot, schema, site):
        sites = _ScheduledReductions({site}, decimal_only)
        result = _signature(snapshot, intern, before_evaluation=True, row_bound=row_bound,
                            schemas=schema, joint_reductions=sites)
        if len(sites.matches) != 1:
            raise OutsideAlgebra
        (group, (_, lanes)), = sites.matches.items()
        return result, group, lanes

    try:
        return signature(before, schemas[0], first[1]) == signature(after, schemas[1], second[1])
    except OutsideAlgebra:
        return False


def matching_decimal_scan_reductions(left, right, row_bound):
    """Match complete outcome languages. A caller cannot assume a unique sum or mean."""
    if left.snapshot.semantic_mode is not None or right.snapshot.semantic_mode is not None:
        return False
    identifiers = {}
    return _matching_scan_reductions(
        left.snapshot, right.snapshot, (left.schemas, right.schemas), row_bound,
        lambda k: identifiers.setdefault(k, len(identifiers)), decimal_only=True)


def _schedule_sites(plan, decimal_only):
    """Keep stable inner groups subject to the ordinary arithmetic checks."""
    nodes = plan.node_map()
    if plan.subplans or any(isinstance(n, Project) and n.logical_window for n in nodes.values()):
        return set()
    groups = [n for n in nodes.values() if isinstance(n, Aggregate)]
    candidates = [n for n in groups if any(_scheduled_trait(t, decimal_only) for t in n.aggregates)]
    # Never transport one scheduled choice through another. Shared inner
    # groups may be copied only if each copy is independently stable.
    inner = set()
    pending = [n.input for n in candidates]
    while pending:
        node_id = pending.pop()
        if node_id not in inner:
            inner.add(node_id)
            pending.extend(plan_node_inputs(nodes[node_id]))
    sites = {n.id for n in candidates if n.id not in inner and n.phase == "undefined"
             and not n.distinct_all and not any(t.distinct or t.unwrap for t in n.aggregates)}
    if not decimal_only and len(sites) != len(groups):
        return set()
    return sites


def joint_reduction_observation(left, right, row_bound):
    """Conditional outcome equality under matching logical reduction schedules.

    Map each occurrence of a complete key/argument tuple to its counterpart.
    Either side's joint visits, flushes and merges then induce the same states
    on the other. Compare all consumers under that one choice per site. This
    does not establish agreement between independently selected schedules.
    """
    from .ir import BINARY64_SEMANTIC_MODE

    mode = left.snapshot.semantic_mode
    if mode != right.snapshot.semantic_mode or mode not in (None, BINARY64_SEMANTIC_MODE):
        return None
    decimal_only = mode is None
    sites = [_schedule_sites(side.snapshot.plan, decimal_only) for side in (left, right)]
    if not all(sites):
        return None

    labels = scan_labels_for_aliases(left.snapshot, right.snapshot)
    for pair in ((labels, (None, None)) if labels[0] else ((None, None),)):
        identifiers = {}

        def intern(key):
            return identifiers.setdefault(key, len(identifiers))

        schedules = [_ScheduledReductions(ids, decimal_only) for ids in sites]
        try:
            first, second = (
                _signature(side.snapshot, intern, before_evaluation=True, row_bound=row_bound,
                           schemas=side.schemas, scan_labels=names,
                           joint_reductions=matched)
                for side, names, matched in zip((left, right), pair, schedules)
            )
        except OutsideAlgebra:
            continue
        a, b = (s.matches for s in schedules)
        if first != second or a.keys() != b.keys():
            continue
        # A shared group feeding a self-join has one result for all uses.
        # Check a bijection of sites, and the same lane alignment at each
        # use. Only single-use sites may reorder or deduplicate traits.
        uses = Counter((a[k][0], b[k][0]) for k in a)
        if (len(uses) != len(sites[0]) or len(uses) != len(sites[1])
                or {x for x, _ in uses} != sites[0] or {y for _, y in uses} != sites[1]
                or any(uses[a[k][0], b[k][0]] > 1 and a[k][1] != b[k][1] for k in a)):
            continue
        return (first.observation,
                [{"before": x, "after": y, "uses": n} for (x, y), n in uses.items()])
    return None


def _distinct_strategies(before, after, before_evaluation):
    if not before_evaluation:
        yield False
    yield True
    if before_evaluation:
        # A standalone MIN over a key-only group can become MIN(DISTINCT x).
        # The same MIN next to a COUNT keeps both groups. If normalization
        # missed, compare the actual two layers on both plans as well.
        for snapshot in (before, after):
            if not any(isinstance(n, Aggregate) and n.keys and not n.aggregates for n in snapshot.plan.nodes):
                continue
            nodes = snapshot.plan.node_map()
            catalog = snapshot.table_map()
            if any(isinstance(n, Aggregate) and n.phase == "undefined"
                   and fold_argument_deduplication(n, nodes, catalog=catalog) is not n for n in nodes.values()):
                yield False
                return


def proven_observation(before, after, *, before_evaluation=False, row_bound=decimal.INF,
                       schemas=(None, None), preserve_scan_order=True, initial_group_limit=None, exact_avg_inputs=False,
                       bounded_concat_inputs=False, exact_moment_inputs=False, match_scalar_errors=False):
    """Return the common observation kind for a sufficient logical proof."""
    if before.semantic_mode != after.semantic_mode:
        return None
    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    labels = scan_labels_for_aliases(before, after)
    strategies = (labels, (None, None)) if labels[0] else ((None, None),)
    fold_deviation = before_evaluation and before.semantic_mode is not None and any(
        t.distinct and t.function == "stddev_samp" for side in (before, after)
        for n in side.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates)
    try:
        for fold_distinct in _distinct_strategies(before, after, before_evaluation):
            for label_pair in strategies:
                group_limits = {} if initial_group_limit is not None else None
                moment_inputs = set() if exact_avg_inputs or exact_moment_inputs else None
                concat_inputs = set() if bounded_concat_inputs else None
                left, right = (
                    _signature(snapshot, intern, before_evaluation=before_evaluation, fold_distinct=fold_distinct,
                               fold_deviation=fold_deviation,
                               row_bound=row_bound, schemas=schema,
                               scan_labels=scan_labels, group_limits=group_limits,
                               initial_group_limit=initial_group_limit if side == 0 else None,
                               moment_inputs=moment_inputs, record_moment_inputs=moment_inputs is not None and side == 0,
                               include_deviation=exact_moment_inputs,
                               concat_inputs=concat_inputs, record_concat_inputs=bounded_concat_inputs and side == 0,
                               match_scalar_errors=match_scalar_errors)
                    for side, (snapshot, schema, scan_labels) in enumerate(zip((before, after), schemas, label_pair))
                )
                if left == right:
                    return left.observation
        # A self-join may read a single shared scan through several ports.
        # The unlabelled signature numbers each independent row occurrence.
        if before_evaluation and not preserve_scan_order and any(
                k[0] == "scan" and k[2][1] > 0 for k in identifiers):
            def signature(side, symbols):
                return _signature((before, after)[side], symbols, before_evaluation=True, fold_distinct=True,
                                  row_bound=row_bound, schemas=schemas[side],
                                  match_scalar_errors=match_scalar_errors)

            if match_scan_occurrences(signature):
                return left.observation
    except OutsideAlgebra:
        pass

    if (before_evaluation and preserve_scan_order and all(s is not None for s in schemas)
            and _matching_scan_reductions(before, after, schemas, row_bound, intern)):
        return "bag"

    def has_window_lookup(window_plan, join_plan):
        groups = {n.id for n in join_plan.nodes if isinstance(n, Aggregate) and n.phase == "undefined"}
        return (groups and any(isinstance(n, Join) and (n.left in groups or n.right in groups) for n in join_plan.nodes)
                and any(isinstance(n, Project) and any(c.expression.kind in WINDOW_PARTITION_KINDS for c in n.columns)
                        for n in window_plan.nodes))

    if (before_evaluation and all(s is not None for s in schemas)
            and (has_window_lookup(before.plan, after.plan) or has_window_lookup(after.plan, before.plan))):
        # A grouped lookup and a Window have different operator trees. Try
        # their shared bag interpretation only after the ordinary proof.
        try:
            left, right = (_signature(snapshot, intern, before_evaluation=True, fold_distinct=True, row_bound=row_bound,
                                      schemas=schema, fold_partition_joins=True,
                                      match_scalar_errors=match_scalar_errors)
                           for snapshot, schema in zip((before, after), schemas))
            if left == right:
                return left.observation
        except OutsideAlgebra:
            pass
    if before_evaluation and all(s is not None for s in schemas):
        return _match_filtered_joins((before, after), schemas, intern, row_bound, match_scalar_errors)
    return None


def equivalent(before, after, *, before_evaluation=False):
    return proven_observation(before, after, before_evaluation=before_evaluation) is not None
