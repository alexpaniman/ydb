"""A sufficient bag-algebra equality check for validated logical plans.

A product enumerates one occurrence of each independent factor. Filters
constrain those tuples and projections name scalar expressions on them. A
group contributes one row per distinct key, or one row for global aggregation,
with traits computed from the same multiset of selected tuples. Terminal
ORDER BY and LIMIT apply to the resulting rows. Interning uses structural
equality, including the complete scalar operation and its argument bindings.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass, field, replace
from functools import cache
from math import prod

from . import decimal, smt
from .output_contract import without_optional_lift
from .predicate_facts import PredicateFacts, integer_comparison_interval
from .row_cardinality import RowCardinality, grouping_subset, outer_join_bound
from .aggregate_inputs import fold_argument_deduplication, moment_kind
from .aggregate_stability import (
    AggregateFacts, aggregate_units, bounded_average_sums, common_rounded_integer, decimal_reduction, power_of_two_divisor, stable_aggregate,
    stable_decimal_sum,
)
from .bounds import column_decimal_abs_sum, column_integer_range, column_text_limit, table_dependencies, table_key_row_bounds, table_rows
from .group_cardinality import (
    coefficient_filter_rejects, companion_group_rows, singleton_numbered_group,
)
from .integral_average import group_profile, integral_average_input, rounded_integer
from .integral_variance import integral_deviation_input, stable_variance_domain
from .scalar import Encoder, decimal_additive_finite_abs_bound, decimal_integral_arithmetic_finite_abs_bound
from .scan_matching import match_scan_occurrences, scan_labels_for_aliases
from .text_bounds import TextBounds
from .types import (
    BIT_OPERATIONS,
    SCALAR_EXTREMA,
    TEMPORAL_UNARY,
    TEXT_CONVERSIONS,
    TOTAL_TEXT_PREDICATES,
    UNICODE_CASE,
    UNICODE_TEXT,
    DATE_TIME_BOUNDS, DOUBLE, INTEGER_TYPES, MAX_STORED_TEXT_BYTES, STORED_TEXT_BYTES, STRING_TYPES, VOID,
    integer_bounds, is_exact_group_type, key_matches_itself, partition_reduction_type,
)
from .ir import (
    DOUBLE_UNARY,
    Aggregate, AggregateTrait, AverageStateType, Column, EmptySource, ExistsSubplan, Expr, Filter, InSubplan, Join, Limit, OuterBind, Project, Projection,
    ScalarSubplan, Scan, ScanColumn, SnapshotError, Sort, UnionAll, WINDOW_FRAME_KINDS, WINDOW_KINDS,
    WINDOW_PARTITION_KINDS, WINDOW_PEER_ORDER_KINDS,
    _closed_probe_input, _conjuncts, _disjuncts,
    _plan_descendants, _total_probe_expression, checked_concat_corridor, expression_columns, has_bound_body, plan_node_inputs,
    snapshot_expressions,
)


class _OutsideAlgebra(Exception):
    pass


# The post-evaluation signature may use operations whose domain was checked by
# the row evaluator. The pre-evaluation signature admits a narrower fragment.
_PURE = frozenset({
    *BIT_OPERATIONS,
    *SCALAR_EXTREMA,
    "literal", "null", "void", "parameter", "bound", "exists", "not", "and", "or", "eq",
    "lt", "lte", "gt", "gte", "in", "add", "sub", "mul", "div", "rem", "if", "if_present",
    "utf8_bytes", "widen_integral", "wrap_integral", "cast_integral", "decimal_to_int", "decimal_abs", "integer_abs",
    "cast_decimal", *TEMPORAL_UNARY, "stable_pickle", "cast_double", *DOUBLE_UNARY, "opaque_double",
    "double_to_int", "round_double",
})
_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
_VOID = Expr("void", result_type=VOID, nullable=False)
_FALSE = replace(_TRUE, value=False)
_TRANSITIVE_TYPES = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys()


@dataclass(frozen=True)
class _Rows:
    factors: frozenset[int]
    predicates: frozenset[int]
    columns: dict[str, int]
    max_rows: int
    order: tuple | None = None
    limit: tuple | None = None
    exactly_one: bool = False

    def bag(self):
        if self.order is not None or self.limit is not None:
            raise _OutsideAlgebra
        return self.factors, self.predicates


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
        except _OutsideAlgebra:
            return None

    reduced = tuple(signature(i, sites) for i, sites in enumerate(filters))
    if reduced[0] is not None and reduced[0] == reduced[1]:
        return "sequence" if reduced[0][-2] is not None else "bag"
    if all(filters):
        for i, result in enumerate(reduced):
            if result is not None and result == signature(1 - i, ()):
                return "sequence" if result[-2] is not None else "bag"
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
    columns = {name: _VOID if value is None else Expr("column", column=value) for name, value in rows.items()}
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
        raise _OutsideAlgebra
    body_nodes = tuple(n for n in snapshot.plan.nodes if n.id in inside)
    if any(not isinstance(n, (OuterBind, Scan, EmptySource, Project, Filter, Join, Aggregate, UnionAll))
           or isinstance(n, Project) and n.logical_window
           or isinstance(n, Aggregate) and n.phase != "undefined" for n in body_nodes):
        raise _OutsideAlgebra
    plan = replace(snapshot.plan, nodes=body_nodes, subplans=(), root=subplan.root, output=(subplan.output.column,))
    body = replace(snapshot, plan=plan)
    if any(e.kind == "checked_concat" or e.kind.startswith("window_") for e in snapshot_expressions(body)):
        # Matching observable failures or choices on one call cannot justify
        # moving that call to a different set of outer rows.
        raise _OutsideAlgebra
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
            raise _OutsideAlgebra
        self.matches[group] = node_id, lanes


def _signature(snapshot, intern, *, before_evaluation=False, fold_distinct=False, fold_deviation=False, row_bound=decimal.INF,
               schemas=None, scan_labels=None, bound_root=None, checked_columns=(), group_columns=(),
               group_limits=None, initial_group_limit=None, moment_inputs=None, record_moment_inputs=False, include_deviation=False,
               concat_inputs=None, record_concat_inputs=False, match_scalar_errors=False, fold_partition_joins=False,
               formal_bindings=None, padding_filters=(), joint_reductions=None, summarize_moments=False):
    if snapshot.stage_graph is not None:
        raise _OutsideAlgebra
    if fold_partition_joins:
        snapshot, schemas = _share_full_scans(snapshot, schemas)
    instances = Counter()
    running_windows = set()
    nodes = snapshot.plan.node_map()
    bound_group, fixed_keys = grouping_subset(nodes, bound_root, group_columns) if group_columns else (None, ())
    source_key_bound = None
    checked_counts = {(n.input, c.require_at_most_one) for n in nodes.values() if isinstance(n, Project)
                      for c in n.columns if c.require_at_most_one is not None}
    singleton_counts = set()
    scalar_errors = set()
    bindings = defaultdict(list)
    virtual_sites = {c for s in snapshot.plan.subplans for c in s.consumers}
    scalar_bodies = {}
    formal_values = set()
    for subplan in snapshot.plan.subplans:
        if has_bound_body(subplan):
            if not before_evaluation or schemas is None or not isinstance(subplan, ScalarSubplan):
                raise _OutsideAlgebra
            scalar_bodies[subplan.binding] = _correlated_scalar_body(snapshot, nodes, subplan, virtual_sites, intern, row_bound, schemas)
        # A projected scalar can be shared across many outer rows. Its value
        # must be deterministic before replacing the binding with a product.
        consumers = (Filter,)
        if before_evaluation and (isinstance(subplan, ScalarSubplan) or (
                any(isinstance(nodes[c], Project) for c in subplan.consumers)
                and _closed_probe_input(subplan.root, nodes, virtual_sites)
                and (subplan.predicate is None or _total_probe_expression(subplan.predicate))
                and (not isinstance(subplan, InSubplan) or subplan.element is None or _total_probe_expression(subplan.element)))):
            consumers = (Project, Filter)
        if any(not isinstance(nodes[c], consumers) for c in subplan.consumers):
            raise _OutsideAlgebra
        for consumer in subplan.consumers:
            bindings[consumer].append(subplan)
    if snapshot.semantic_mode is not None:
        if not before_evaluation or (any(c.type == DOUBLE for t in snapshot.tables for c in t.columns)
                                     and not _passive_storage_double(nodes, schemas)):
            raise _OutsideAlgebra
        # A computed Double can occur even with an all-integer catalog.
        # Grouping may choose different payloads for the same key. The
        # exact-value bag algebra cannot substitute one for another.
        if schemas is not None and any(
                isinstance(n, Aggregate) and any(schemas[n.input][k].type == DOUBLE
                    for k in (*n.keys, *(t.input for t in n.aggregates if t.distinct)))
                for n in nodes.values()):
            raise _OutsideAlgebra
    literal_encoder = Encoder(smt.Script())
    conditions = PredicateFacts()
    counts = RowCardinality(conditions, before_evaluation)
    finite_bounds = {}
    finite_totals = {}
    absolute_decimals = set()
    finite_decimals = set()
    sum_bound_terms = {}
    union_layouts = {}
    catalog = snapshot.table_map()
    companion_bounds = {}
    deduplications = {}
    markers = {}
    count_presence = {}
    empty_count_tests = {}
    text = TextBounds()
    integral_magnitudes = {}
    stored_integer_intervals = {}
    integral_divisors = {}
    converted_constants = {}
    predicate_divisors = {}
    group_key_choices = {}

    def integer_choices(field, predicates):
        choices = group_key_choices.get(field)
        for predicate in conditions.disjunctions.keys() & predicates:
            arms = conditions.disjunctions[predicate]
            if len(arms) > 128:
                continue
            values = set()
            for arm in arms:
                if len(arm) != 1:
                    break
                interval = conditions.integer_ranges.get(next(iter(arm)))
                if interval is None or interval[0] != field or interval[2] != interval[1] + 1:
                    break
                values.add(interval[1])
            else:
                choices = values if choices is None else choices & values
        return choices

    # Each input reference binds its own row occurrence. Allow for explicit
    # fan-out while keeping visits linear in the stored graph, even if a
    # chain of shared producers would expand into an exponential tree.
    # This also bounds the bit length of exact products of scan limits.
    # Never clamp a cardinality at Decimal infinity. A SUM certificate
    # distinguishes an absolute bound of exactly 10**35 from larger bounds.
    input_count = sum(len(plan_node_inputs(n)) for n in nodes.values())
    remaining_visits = max(128, 8 * max(len(nodes), 1 + input_count))

    def unique_join_side(node, lookup, lookup_left):
        if schemas is None:
            return False
        if len(lookup.factors) != 1:
            return False
        factor, = lookup.factors
        matched, present = set(), set()
        for key in node.keys:
            lcol, rcol = schemas[node.left][key.left], schemas[node.right][key.right]
            if lcol.type != rcol.type or lcol.type not in _TRANSITIVE_TYPES:
                continue
            column = lcol if lookup_left else rcol
            value = lookup.columns[column.name]
            matched.add(value)
            if not key.equal_nulls or not column.nullable:
                present.add(value)
        # A nullable UNIQUE key permitting repeated NULLs is sufficient only
        # when each of its components is present on every successful match.
        return any(set(key) <= (present if nulls_distinct else matched)
                   for key, nulls_distinct in counts.unique_keys.get(factor, {}).items())

    def finite_bound(source, node_id, name):
        if schemas is None:
            return None
        kind = decimal.parse_type(schemas[node_id][name].type)
        if kind is None:
            return None
        return finite_bounds.get(source.columns[name], 10**kind.precision - 1)

    def rejected_variance_group(group, source, intervals, count, group_constants):
        ranges = {}
        for trait in group.aggregates:
            if (not trait.state or trait.state.kind != "binary64_variance_v1"
                    or trait.state.source_type not in INTEGER_TYPES):
                continue
            field = source.columns[trait.input]
            low, end = integer_bounds(trait.state.source_type)
            lo, hi = stored_integer_intervals.get(field, (low, end - 1))
            start, stop = intervals.get(field, (low, end))
            ranges[trait.input] = max(lo, start), min(hi, stop - 1)
        constants = {name for name in ranges if source.columns[name] in group_constants}
        return bool(ranges) and coefficient_filter_rejects(snapshot.plan, nodes, group, ranges, count, constants)

    def one_sided_sum(value, predicates, keys):
        # A group constant has just one sign. Abs also permits NaN, which
        # absorbs every addition. Once all other terms have the same sign,
        # overflow can only saturate in that direction, in any merge tree.
        if value in keys or value in conditions.literals or value in absolute_decimals:
            return True
        for predicate in predicates:
            if predicate not in conditions.comparisons:
                continue
            op, (left, right) = conditions.comparisons[predicate]
            if op.null_safe or value not in (left, right):
                continue
            other = conditions.literals.get(right if left == value else left)
            if other is None or not isinstance(other.value, decimal.Literal) or other.value.kind != decimal.FINITE:
                continue
            lower = op.kind in {"gt", "gte"} if left == value else op.kind in {"lt", "lte"}
            upper = op.kind in {"lt", "lte"} if left == value else op.kind in {"gt", "gte"}
            if op.kind == "eq" or (lower and other.value.scaled >= 0) or (upper and other.value.scaled <= 0):
                return True
        return False

    def finite_sum_bound(source, node_id, name):
        bound = finite_bound(source, node_id, name)
        if bound is None:
            return None

        @cache
        def total(value, magnitude):
            upper = source.max_rows * magnitude
            for factor in source.factors:
                amount = finite_totals.get((factor, value))
                if amount is not None:
                    # In a product each occurrence can repeat at most once
                    # per tuple of rows from the other factors.
                    copies = prod(counts.factor_bounds.get(f, source.max_rows) for f in source.factors if f != factor)
                    if before_evaluation and copies > 1 and len(source.factors) > 1 and source.predicates:
                        # Fix the contributing row. Joins to unique keys
                        # still supply at most one copy through each lookup.
                        copies = min(copies, counts.joined_row_bound(source, fixed_factor=factor))
                    upper = min(upper, amount * copies)
            if value in sum_bound_terms:
                upper = min(upper, sum(total(v, finite_bounds[v]) for v in sum_bound_terms[value]))
            return upper

        return total(source.columns[name], bound)

    def call(expr, args, input_schema=None):
        if expr.kind == "not" and args[0] in empty_count_tests:
            return empty_count_tests[args[0]]
        if count_presence and expr.kind in {"eq", "gt", "lt"} and not expr.null_safe:
            value, zero = args if args[0] in count_presence else args[::-1]
            literal = conditions.literals.get(zero)
            if value in count_presence and literal and literal.result_type in INTEGER_TYPES and literal.value == 0:
                present = count_presence[value]
                if expr.kind == "eq":
                    empty = call(Expr("not"), (present,))
                    empty_count_tests[empty] = present
                    return empty
                if expr.kind == ("gt" if value == args[0] else "lt"):
                    return present
        if before_evaluation and expr.kind in {"eq", "lt", "lte", "gt", "gte"} and not expr.null_safe:
            left, right = args
            if left in conditions.literals and right not in conditions.literals:
                reverse = {"eq": "eq", "lt": "gt", "lte": "gte", "gt": "lt", "gte": "lte"}
                if (conditions.literals[left].result_type in INTEGER_TYPES
                        and conditions.equality_types.get(right) in INTEGER_TYPES):
                    expr, args = replace(expr, kind=reverse[expr.kind]), (right, left)
            field, literal = args
            key_type = conditions.equality_types.get(field)
            value = conditions.literals.get(literal)
            if (field not in conditions.literals and key_type in INTEGER_TYPES and value is not None
                    and value.result_type in INTEGER_TYPES and value.result_type != key_type):
                low, end = integer_bounds(key_type)
                if low <= value.value < end:
                    # Ordinary integer comparisons use mathematical values.
                    # A physical key range may carry the literal at key width.
                    args = field, call(replace(value, result_type=key_type), ())
                elif field in counts.required_values:
                    # A nullable key can still return UNKNOWN in a scalar
                    # observation. Fold only when it is known present.
                    matches = expr.kind in {"lt", "lte"} if value.value >= end else expr.kind in {"gt", "gte"}
                    return call(_TRUE if matches else _FALSE, ())
        if expr.kind == "eq":
            args = tuple(sorted(args))
        key = intern(("call", replace(expr, args=()), args))
        conditions.record_test(key, expr, args)
        if expr.kind in {"add", "sub", "mul"} and expr.result_type in INTEGER_TYPES:
            left, right = (integral_divisors.get(a, 1) for a in args)
            # Wrapping to the result width preserves these factors of two.
            divisor = min(left * right, 1 << 64) if expr.kind == "mul" else min(left, right)
            if divisor > 1:
                integral_divisors[key] = divisor
        if expr.kind in {"add", "sub"} and expr.result_type in INTEGER_TYPES:
            for source, constant in (args, args[::-1]):
                if constant in conditions.literals and conditions.literals[constant].result_type in INTEGER_TYPES:
                    # Including overflow and NULL, a deterministic image of one
                    # column cannot contain more distinct values than its input.
                    counts.integer_images[key] = counts.integer_images.get(source, source)
        if before_evaluation and expr.kind in {"utf8_bytes", "if_present", "text_call", "widen_integral", "add"}:
            text.record(key, expr, args, conditions.literals)
        if expr.kind == "text_call" and expr.fingerprint == "Size":
            field = text.sources.get(args[0], args[0])
            if field in text.stored:
                integral_magnitudes[key] = text.stored[field]
        if expr.kind in {"eq", "lt", "lte", "gt", "gte"}:
            conditions.comparisons[key] = (expr, args)
            if all(conditions.equality_types.get(a) in INTEGER_TYPES
                   and (a in counts.required_values or a in conditions.literals) for a in args):
                counts.required_values.add(key)
            if before_evaluation and expr.kind != "eq":
                for field, literal, reverse in ((*args, False), (*args[::-1], True)):
                    if (field not in conditions.literals and conditions.equality_types.get(field) in INTEGER_TYPES
                            and literal in conditions.literals
                            and conditions.literals[literal].result_type in INTEGER_TYPES):
                        low, high = integer_comparison_interval(
                            conditions.equality_types[field], expr.kind, conditions.literals[literal].value,
                            reverse=reverse)
                        conditions.integer_ranges[key] = field, low, high
        if expr.result_type in _TRANSITIVE_TYPES:
            conditions.equality_types[key] = expr.result_type
        kind = decimal.parse_type(expr.result_type) if expr.result_type is not None else None
        if kind is not None:
            if expr.kind == "decimal_abs":
                absolute_decimals.add(key)
                # Taking the absolute value preserves each finite magnitude
                # and the sum of those magnitudes over the same occurrences.
                if args[0] in finite_bounds:
                    finite_bounds[key] = finite_bounds[args[0]]
                    sum_bound_terms[key] = args
                if args[0] in finite_decimals:
                    finite_decimals.add(key)
            elif expr.kind == "literal":
                finite_bounds[key] = abs(expr.value.scaled) if expr.value.kind == decimal.FINITE else 0
                if expr.value.kind == decimal.FINITE:
                    finite_decimals.add(key)
            elif expr.kind == "null":
                finite_bounds[key] = 0
                finite_decimals.add(key)
            elif expr.kind in {"add", "sub"} and all(a in finite_bounds for a in args):
                sum_bound_terms[key] = args
                finite_bounds[key] = decimal_additive_finite_abs_bound(
                    finite_bounds[args[0]], finite_bounds[args[1]], expr.result_type)
            elif expr.kind == "rem":
                divisor = conditions.literals.get(args[1])
                literal = divisor.value if divisor is not None and divisor.result_type in INTEGER_TYPES else None
                finite_bounds[key] = decimal.remainder_bound(
                    expr.result_type, finite_bounds.get(args[0]), finite_bounds.get(args[1]), literal)
                if args[0] in finite_bounds:
                    sum_bound_terms[key] = (args[0],)
            elif expr.kind in {"mul", "div"}:
                right = expr.args[1]
                right_type = input_schema[right.column].type if input_schema is not None and right.kind == "column" else right.result_type
                bound = decimal_integral_arithmetic_finite_abs_bound(
                    expr.kind, finite_bounds.get(args[0]), right_type, expr.result_type)
                if bound is not None:
                    finite_bounds[key] = bound
                    if expr.kind == "div":
                        sum_bound_terms[key] = (args[0],)
            elif expr.kind in {"if", "if_present"}:
                present = args[0] if expr.kind == "if_present" and expr.args[1] == Expr("bound", depth=0) else args[1]
                if present in finite_bounds and args[2] in finite_bounds:
                    finite_bounds[key] = max(finite_bounds[present], finite_bounds[args[2]])
                    # Selecting a finite value or zero cannot increase the
                    # sum of absolute contributions from that value.
                    if finite_bounds[args[2]] == 0:
                        sum_bound_terms[key] = (present,)
                    elif finite_bounds[present] == 0:
                        sum_bound_terms[key] = (args[2],)
        if expr.kind == "literal":
            conditions.literals[key] = expr
            if expr.result_type in INTEGER_TYPES:
                integral_magnitudes[key] = abs(expr.value)
                integral_divisors[key] = power_of_two_divisor(expr.value)
                converted_constants[key] = rounded_integer(expr.value)
        elif expr.kind == "eq" and expr.null_safe:
            counts.null_safe_equalities[key] = args
        elif expr.kind == "eq":
            conditions.equalities[key] = args
            if before_evaluation:
                for field, literal in (args, args[::-1]):
                    if literal not in conditions.literals:
                        continue
                    kind = conditions.equality_types.get(field)
                    literal_type = conditions.literals[literal].result_type
                    if (kind in INTEGER_TYPES and literal_type in INTEGER_TYPES
                            or kind in _TRANSITIVE_TYPES and literal_type == kind):
                        counts.finite_key_domains[key] = (field, 1)
                        if kind in INTEGER_TYPES and field not in conditions.literals:
                            value = conditions.literals[literal].value
                            conditions.integer_ranges[key] = field, value, value + 1
                            predicate_divisors[key] = field, power_of_two_divisor(value)
        return key

    unfiltered_text = (((), {}),)

    def scalar(expr, columns, project_window=None, input_schema=None, contexts=unfiltered_text):
        if project_window is not None and expr.kind in WINDOW_PARTITION_KINDS | {"window_rank"}:
            return project_window(expr)
        if expr.kind == "column":
            return columns[expr.column]
        pure_text = expr.kind == "text_call" and expr.fingerprint in {
            "StartsWith", "EndsWith", "StringContains", "Substring", "Size", "ValidateUtf8",
            "ParseDate", "ParseTimestamp", *TOTAL_TEXT_PREDICATES, *TEXT_CONVERSIONS, *UNICODE_TEXT}
        if expr.kind == "text_call" and expr.fingerprint in UNICODE_CASE:
            # A stored string is at most 2**31-1 bytes. Changing the case of a valid
            # Utf8 input can at most double its byte length.
            arg, = expr.args
            pure_text = not before_evaluation or all(text.bound(arg, columns, env, limits) <= MAX_STORED_TEXT_BYTES
                                                     for env, limits in contexts)
        if expr.kind == "text_call" and expr.fingerprint == "Concat":
            # Before evaluation, every admitted result must fit the native ui32 length.
            pure_text = not before_evaluation or all(text.concat_fits(expr, columns, env, limits)
                                                     for env, limits in contexts)
        # Validated opaque calls use one deterministic function per typed
        # fingerprint. The call signature retains all operands and their scope.
        if expr.kind not in _PURE and not pure_text and expr.kind != "opaque":
            raise _OutsideAlgebra
        if expr.kind == "if_present":
            optional, present, missing = expr.args
            known = tuple(((text.bound(optional, columns, env, limits), *env), limits) for env, limits in contexts)
            args = (scalar(optional, columns, project_window, input_schema, contexts),
                    scalar(present, columns, project_window, input_schema, known),
                    scalar(missing, columns, project_window, input_schema, contexts))
        else:
            args = tuple(scalar(arg, columns, project_window, input_schema, contexts) for arg in expr.args)
        if expr.kind == "eq":
            # Only after checking both argument trees for admissible evaluation.
            # A total, required pure call is reflexive on these exact types.
            # Nullable results can be UNKNOWN and NaN need not equal itself.
            left, right = expr.args
            if (left.kind == right.kind == "column" and args[0] == args[1]
                    and args[0] in counts.required_values
                    and conditions.equality_types.get(args[0]) in _TRANSITIVE_TYPES):
                return call(_TRUE, ())
            if (left.kind == "opaque" and left == right and args[0] == args[1] and left.nullable is False
                    and left.result_type in _TRANSITIVE_TYPES):
                return call(_TRUE, ())
        if expr.kind == "exists" and args[0] in markers:
            return markers[args[0]]
        if (expr.kind == "if_present" and args[0] in markers
                and expr.args[1] == Expr("bound", depth=0) and expr.args[2] == _FALSE):
            return markers[args[0]]
        if expr.kind == "if_present" and args[0] in counts.required_values and expr.args[1] == Expr("bound", depth=0):
            return args[0]
        if expr.kind == "exists" and args[0] in counts.required_values:
            return call(_TRUE, ())
        if (expr.kind in {"add", "sub", "mul", "div", "rem", "widen_integral", "wrap_integral",
                          "cast_integral", "cast_decimal"}
                and (expr.result_type in INTEGER_TYPES or expr.result_type in DATE_TIME_BOUNDS
                     or (expr.result_type is not None and decimal.is_type(expr.result_type)))
                and all(a in conditions.literals for a in args)):
            value = literal_encoder.evaluate(replace(expr, args=tuple(conditions.literals[a] for a in args)), {})
            if value.is_null == smt.FALSE and value.value.operation == "int":
                literal = value.value.atom
                kind = decimal.parse_type(expr.result_type)
                if kind is not None:
                    if abs(literal) >= 10**kind.precision:
                        return call(expr, args)
                    literal = decimal.Literal(decimal.FINITE, literal)
                return call(Expr("literal", value=literal, result_type=expr.result_type, nullable=False), ())
        if expr.kind == "if" and conditions.literals.get(args[0]) == _TRUE:
            return args[1]
        return call(expr, args, input_schema)

    def conjuncts(expr, columns, positive=True):
        # A filter observes SQL TRUE. In negative positions it needs SQL FALSE,
        # which still excludes UNKNOWN. A Boolean default can be elided only
        # when that default would fail the observation at this position.
        if expr.kind == "not":
            return conjuncts(expr.args[0], columns, not positive)
        # A checked cast preserves membership in a list of integers within
        # its target range at positive filter polarity. Missing and
        # out-of-range operands both fail the guarded predicate.
        if positive and expr.kind == "if" and expr.args[0].kind == "exists" and expr.args[2] == _FALSE:
            original, = expr.args[0].args
            guarded = expr.args[1]
            if guarded.kind == "if_present" and guarded.args[2] == _FALSE:
                optional, test, _ = guarded.args
                if (test.kind == "in" and test.args[0] == Expr("bound", depth=0)
                        and all(x.kind == "literal" for x in test.args[1:])
                        and (optional == original or (
                            optional.kind == "cast_integral" and optional.args == (original,)
                            and all(x.result_type == optional.result_type for x in test.args[1:])))):
                    expr = replace(test, args=(original, *test.args[1:]))
        if expr.kind == "in":
            lookup, *items = expr.args
            folded = [conditions.literals.get(scalar(item, columns)) for item in items]
            if all(x is not None and x.result_type in INTEGER_TYPES | {"String", "Utf8"} for x in folded):
                expr = Expr("or", args=tuple(Expr("eq", args=(lookup, item)) for item in folded))
        if expr.kind in {"and", "or"}:
            # Factor common terms after collecting all branches of the same
            # connective, independently of the parser's binary grouping.
            operands = _disjuncts(expr) if expr.kind == "or" else _conjuncts(expr)
            parts = [conjuncts(arg, columns, positive) for arg in operands]
            if (expr.kind == "and") == positive:
                return frozenset().union(*parts)
            alternatives = set()
            for part in parts:
                if not part:
                    return frozenset()
                nested = conditions.disjunctions.get(next(iter(part))) if len(part) == 1 else None
                alternatives.update(nested if nested is not None else (part,))
            if not alternatives:
                return frozenset((call(_FALSE, ()),))
            common = frozenset.intersection(*alternatives)
            terms = frozenset(part - common for part in alternatives)
            if frozenset() in terms:
                return common
            terms = frozenset(nested for part in terms for nested in (
                conditions.disjunctions.get(next(iter(part)), (part,)) if len(part) == 1 else (part,)
            ))
            union = intern(("any condition", terms))
            conditions.disjunctions[union] = terms
            if before_evaluation and all(len(part) == 1 for part in terms):
                choices = [counts.finite_key_domains[p] for part in terms for p in part if p in counts.finite_key_domains]
                if len(choices) == len(terms) and len({field for field, _ in choices}) == 1:
                    counts.finite_key_domains[union] = (choices[0][0], sum(size for _, size in choices))
                intervals = [conditions.integer_ranges[p] for part in terms for p in part if p in conditions.integer_ranges]
                if len(intervals) == len(terms) and len({field for field, _, _ in intervals}) == 1:
                    conditions.integer_ranges[union] = (intervals[0][0], min(low for _, low, _ in intervals),
                                             max(high for _, _, high in intervals))
                    divisor = min(predicate_divisors.get(p, (None, 1))[1] for part in terms for p in part)
                    if divisor > 1:
                        predicate_divisors[union] = intervals[0][0], divisor
            return common | {union}
        if expr.kind == "if_present":
            optional, present, missing = expr.args
            if (present == Expr("bound", depth=0) and missing.kind == "literal"
                    and missing.result_type == "Bool" and missing.value is not positive):
                return conjuncts(optional, columns, positive)
        if expr.kind == "literal" and expr.result_type == "Bool" and expr.value is positive:
            return frozenset()
        value = scalar(expr, columns)
        if positive and value in markers:
            return frozenset((markers[value],))
        if positive and conditions.literals.get(value) == _TRUE:
            return frozenset()
        if positive:
            predicate = value
        elif (inverse := conditions.integer_complement(value)) is not None:
            predicate = call(*inverse)
        else:
            predicate = call(Expr("not"), (value,))
        if before_evaluation:
            if expr.kind == "column":
                # WHERE b and WHERE NOT b each select one present Boolean.
                counts.finite_key_domains.setdefault(predicate, (value, 1))
            elif expr.kind == "exists" and not positive:
                # GROUP BY includes one NULL group. Nullable UNIQUE keys
                # can admit many NULL rows, so keep this out of key_domains.
                counts.null_conditions[predicate] = scalar(expr.args[0], columns)
        return frozenset((predicate,))

    def normalize_equalities(rows):
        normalized = conditions.normalize(rows.predicates, call, propagate_ranges=before_evaluation)
        return replace(rows, predicates=normalized)

    def projected_predicates(predicates, aliases):
        return frozenset(test.project(aliases, conditions.literals, call) for test in predicates)

    def exists(inner, matches):
        rows = normalize_equalities(replace(inner, predicates=inner.predicates | matches))
        factors, predicates = rows.bag()
        return intern(("exists rows", factors, predicates))

    def marked_left_join(node, left, right):
        # A left join against DISTINCT on exactly its join keys emits one row
        # per left row. A projected TRUE from the right becomes NULL on misses.
        if schemas is None or node.kind != "left" or node.predicate != _TRUE or len(right.factors) != 1:
            return None
        info = deduplications.get(next(iter(right.factors)))
        if info is None or not node.keys or any(k.equal_nulls for k in node.keys):
            return None
        source, grouped = info
        links = {}
        for k in node.keys:
            left_type = schemas[node.left][k.left].type
            right_type = schemas[node.right][k.right].type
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
                v not in grouped and conditions.literals.get(v) != _TRUE for v in right.columns.values()):
            return None
        matches = frozenset(call(Expr("eq"), (key, grouped[g])) for g, key in links.items())
        # A filter on the distinct keys also constrains the existence probe.
        # Translate it back to the original row's fields before binding them.
        (_, residual), moved = conditions.separate(right.bag(), grouped)
        if residual:
            return None
        hit = exists(source, matches | projected_predicates(moved, grouped))
        marker = intern(("optional true", hit))
        markers[marker] = hit
        projected = {k: intern(("matched field", hit, links[v])) if v in grouped else marker
                     for k, v in right.columns.items()}
        return replace(left, columns=left.columns | projected)

    def bind_subplans(node, source):
        if node.id not in bindings:
            return source, source.columns
        columns = dict(source.columns)
        for sub in bindings.get(node.id, ()):
            if sub.binding in scalar_bodies:
                args = tuple(source.columns[k] for k in sub.dependencies)
                body, singleton = scalar_bodies[sub.binding]
                if not singleton:
                    if (not match_scalar_errors or len(snapshot.plan.subplans) != 1
                            or not _closed_probe_input(node.input, nodes, bindings)
                            or not _observes_scalar_site(snapshot.plan, nodes, node, sub.binding)):
                        raise _OutsideAlgebra
                    # A second matching row fails iff an actual consumer asks
                    # for this tuple. Preserve that input bag as well as the
                    # formal body and captures before comparing successful values.
                    scalar_errors.add(intern(("correlated scalar error", source.bag(), body, args)))
                columns[sub.binding] = intern(("correlated scalar", body, args))
                continue
            inner = visit(sub.root)
            factors, predicates = inner.bag()
            if source.factors & factors:
                raise _OutsideAlgebra
            if isinstance(sub, ScalarSubplan):
                value = inner.columns[sub.output.column]
                if not inner.exactly_one:
                    if not before_evaluation or not is_exact_group_type(sub.output.type):
                        raise _OutsideAlgebra
                    if counts.product_bound(inner) > 1:
                        if (not match_scalar_errors or not isinstance(node, Filter) or len(bindings[node.id]) != 1
                                or not _closed_probe_input(sub.root, nodes, bindings)
                                or not _closed_probe_input(node.input, nodes, bindings)):
                            raise _OutsideAlgebra
                        # The local error is visible iff the closed body has
                        # multiple rows and the consumer input has any row.
                        # Errors inherited by an enclosing uncorrelated IN or
                        # EXISTS propagate even when its own input is empty.
                        # On success, the value is NULL or the sole row's field.
                        columns[sub.binding] = intern(("closed scalar", sub.output.type, inner.bag(), value))
                        # Keep the actual conditional arms and conjunct order
                        # at this call. Successful bag normalization can move
                        # predicates without preserving lazy field demand.
                        use = _scalar_use(node.predicate, columns, intern)
                        scalar_errors.add(intern(("scalar error", inner.bag(), source.bag(), use)))
                        continue
                    # A zero-or-one scalar returns NULL on empty input, just
                    # like a keyless MIN on the sole value, including NULL.
                    group = intern(("group", inner.bag(), frozenset()))
                    # The keyless MIN supplies exactly one value, including
                    # NULL for an empty input. It cannot multiply outer rows.
                    counts.factor_bounds[group] = 1
                    spec = AggregateTrait("", "min", "", sub.output.type, True, False, False)
                    value = intern(("aggregate", group, spec, value))
                    factors, predicates = frozenset((group,)), frozenset()
                source = replace(source, factors=source.factors | factors, predicates=source.predicates | predicates)
                columns[sub.binding] = value
            elif isinstance(sub, ExistsSubplan):
                dependencies = {k: columns[k] for k in sub.dependencies}
                matches = conjuncts(sub.predicate, dependencies | inner.columns) if sub.predicate else frozenset()
                columns[sub.binding] = exists(inner, matches)
            else:
                assert isinstance(sub, InSubplan)
                # Only a positive Filter conjunct can identify SQL UNKNOWN with FALSE.
                # Preserve all three outcomes wherever membership itself is observed.
                if decimal.is_type(sub.lookup.type) or sub.lookup.type == DOUBLE:
                    raise _OutsideAlgebra
                deps = {k: columns[k] for k in sub.dependencies}
                scope = deps | inner.columns
                matches = conjuncts(sub.predicate, scope) if sub.predicate else frozenset()
                element = scalar(sub.element, scope) if sub.element is not None else inner.columns[sub.output.column]
                if sub.nullable and (sub.lookup.nullable or sub.output.nullable):
                    direct = Expr("column", column=sub.binding)
                    if not isinstance(node, Filter) or any(
                            c != direct and sub.binding in expression_columns(c) for c in _conjuncts(node.predicate)):
                        columns[sub.binding] = intern(("nullable SQL membership", inner.bag(), matches, columns[sub.lookup.column],
                                                      element))
                        continue
                key = call(Expr("eq"), (columns[sub.lookup.column], element))
                columns[sub.binding] = exists(inner, matches | {key})
        return source, columns

    # Compile column copies once. An unordered Map on a known bag also
    # forwards its fields. Only the names are reusable: a repeated visit of
    # the underlying relation must still bind fresh row occurrences.
    alias_chains = {}
    # On a separately pruned COUNT(*) branch, a Map can attach a constant
    # unit to each row. None denotes that unit in this private lineage map.
    # Every actual column name is a string, and a unit cannot be a key.
    aliases = {"column", "void"} if fold_partition_joins else {"column"}
    bag_sources = set()
    for node in snapshot.plan.nodes:
        if (isinstance(node, (EmptySource, Scan, Join, Aggregate))
                or isinstance(node, UnionAll) and not node.ordered
                or isinstance(node, (Project, Filter)) and node.input in bag_sources):
            bag_sources.add(node.id)
        if (not isinstance(node, Project) or (not node.ordered and node.input not in bag_sources)
                or node.logical_window or node.id in bindings
                or any(c.expression.kind not in aliases or c.error_on_null or c.require_total
                       or c.require_at_most_one is not None for c in node.columns)):
            continue
        source = node.input
        names = {c.output: c.expression.column for c in node.columns}
        if source in alias_chains:
            source, previous = alias_chains[source]
            names = {name: previous[k] if k is not None else None for name, k in names.items()}
        alias_chains[node.id] = (source, names)

    def visit(node_id, *, matched_only=False):
        nonlocal remaining_visits, source_key_bound
        if node_id in alias_chains:
            source, names = alias_chains[node_id]
            # A non-topological snapshot can leave another alias at the end of
            # the chain. Charge the ordinary visit in that case.
            if source not in alias_chains:
                rows = visit(source)
                return replace(rows, columns={name: rows.columns[k] if k is not None else scalar(_VOID, {})
                                              for name, k in names.items()})
        remaining_visits -= 1
        if remaining_visits < 0:
            raise _OutsideAlgebra
        node = nodes[node_id]
        if matched_only:
            # Only this use discards every unmatched row. Keep the original
            # join for other consumers and the complete filter for matches.
            node = replace(node, kind="inner")
        partition_join = False
        if (fold_partition_joins and isinstance(node, Join) and node.predicate == _TRUE
                and (node.kind == "inner" or node.kind == "cross" and not node.keys)):
            window = (_partition_window_join(node, nodes[node.right], node.left, alias_chains, schemas)
                      or _partition_window_join(node, nodes[node.left], node.right, alias_chains, schemas))
            if window is not None:
                # The ordinary window proof below checks finite sums, count
                # capacity and the complete input bag at the current bound.
                node = window
                partition_join = True
        if isinstance(node, Scan) and node.pushed_limit is None:
            label = scan_labels.get(node.id) if scan_labels else None
            occurrence = node.table, label
            number = label, instances[occurrence]
            instances[occurrence] += 1
            # The storage tag supplies an operation-specific length bound.
            # Both storage types read the same underlying table rows.
            factor = intern(("scan", node.table, number, None if before_evaluation else node.storage))
            table = catalog[node.table]
            maximum = table_rows(row_bound, table)
            rows = _Rows(frozenset((factor,)), frozenset(),
                         {c.output: intern(("field", factor, c.source)) for c in node.columns}, maximum)
            declared = table.column_map()
            counts.text_scan_factors.update((rows.columns[c.output], factor) for c in node.columns
                                            if declared[c.source].type in STRING_TYPES)
            for c in node.columns + node.predicate_columns:
                if declared[c.source].type in STRING_TYPES:
                    width = column_text_limit(row_bound, table, c.source)
                    if node.storage is not None:
                        storage_limit = STORED_TEXT_BYTES[node.storage]
                        width = min(storage_limit, width) if width is not None else storage_limit
                    if width is not None:
                        text.stored[intern(("field", factor, c.source))] = width
            for c in node.columns:
                kind = decimal.parse_type(declared[c.source].type)
                if kind is not None:
                    finite_bounds[rows.columns[c.output]] = 10**kind.precision - 1
                    cap = column_decimal_abs_sum(row_bound, table, c.source)
                    if cap is not None:
                        value = rows.columns[c.output]
                        finite_bounds[value] = min(finite_bounds[value], cap)
                        finite_totals[factor, value] = cap
                        finite_decimals.add(value)
            key_limits = table_key_row_bounds(row_bound, table)
            # Even a key column omitted by this projection has a single
            # value per base row. Its finite domain bounds the multiplicity
            # of the other key columns without making it observable.
            names = {c.source for c in node.columns + node.predicate_columns}
            names.update(k for key in (*table.unique_keys, *key_limits) for k in key.columns)
            dependencies = table_dependencies(row_bound, table)
            names.update(k for d in dependencies for k in (*d.columns, d.dependent))
            available = {name: intern(("field", factor, name)) for name in declared if name in names}
            counts.required_values.update(value for name, value in available.items() if not declared[name].nullable)
            fields = {name: value for name, value in available.items() if declared[name].type in _TRANSITIVE_TYPES}
            integer_fields = {name: field for name, field in fields.items() if declared[name].type in INTEGER_TYPES}
            for name, value in integer_fields.items():
                low, high = integer_bounds(declared[name].type)
                counts.field_domain_sizes[value] = high - low
                interval = column_integer_range(row_bound, table, name)
                if interval is not None:
                    stored_integer_intervals[value] = interval
                    counts.field_domain_sizes[value] = interval[1] - interval[0] + 1
                    integral_magnitudes[value] = max(abs(interval[0]), abs(interval[1]))
                    converted = common_rounded_integer(*interval)
                    if converted is not None:
                        converted_constants[value] = converted
                    if interval[0] == interval[1]:
                        integral_divisors[value] = power_of_two_divisor(interval[0])
            conditions.equality_types.update({field: declared[name].type for name, field in fields.items()})
            counts.record_scan(factor, maximum, fields, integer_fields, table=table, catalog=catalog,
                               key_limits=key_limits, dependencies=dependencies)
            if node.predicate is not None:
                private = {c.output: intern(("field", factor, c.source)) for c in node.predicate_columns}
                rows = replace(rows, predicates=conjuncts(node.predicate, rows.columns | private))
        elif isinstance(node, OuterBind) and formal_bindings is not None:
            rows = visit(node.input)
            if node.dependency not in formal_bindings:
                raise _OutsideAlgebra
            value = intern(("formal scalar argument", formal_bindings[node.dependency], node.type, node.nullable))
            formal_values.add(value)
            if node.type in _TRANSITIVE_TYPES:
                conditions.equality_types[value] = node.type
            if not node.nullable:
                counts.required_values.add(value)
            rows = replace(rows, columns=rows.columns | {node.local_column: value})
        elif isinstance(node, EmptySource):
            rows = _Rows(frozenset(), frozenset(), {}, 1, exactly_one=True)
        elif isinstance(node, Project):
            source = visit(node.input)
            if partition_join and running_windows:
                # Reusing a row-number or ROWS result across the two input
                # ports requires a separate proof about their peer choices.
                raise _OutsideAlgebra
            if node.id in bindings:
                source.bag()
            source, inputs = bind_subplans(node, source)
            for c in node.columns:
                if c.error_on_null:
                    # Use only a positive IS NOT NULL on this producer bag.
                    # A filter above this Project cannot suppress its failure.
                    value = inputs[c.expression.column]
                    if (not before_evaluation or not c.require_total or
                            (value not in counts.required_values and call(Expr("exists"), (value,)) not in source.predicates)):
                        raise _OutsideAlgebra
                if (c.require_at_most_one is not None and (node.input, c.require_at_most_one) not in singleton_counts
                        and integral_magnitudes.get(inputs[c.require_at_most_one], 2) > 1):
                    raise _OutsideAlgebra
            schema = schemas[node.input] if schemas is not None else None
            if schema is not None and node.id in bindings:
                schema = {**schema, **{
                    sub.binding: sub.output if isinstance(sub, ScalarSubplan) else
                    Column(sub.binding, "Bool", isinstance(sub, InSubplan) and sub.nullable)
                    for sub in bindings[node.id]}}

            choice = None
            if node.logical_window and any(c.expression.kind in WINDOW_PEER_ORDER_KINDS for c in node.columns):
                # All functions of one native Window see the same tie order.
                # Separate invocations can choose independently. A producer
                # shared by two consumers would have to preserve their joint
                # choices; leave that DAG to the reference evaluator.
                if not before_evaluation or node.id in running_windows:
                    raise _OutsideAlgebra
                choice = len(running_windows)
                running_windows.add(node.id)

            contexts = (text.contexts(source.predicates, counts, conditions)
                        if before_evaluation and source.predicates else unfiltered_text)

            def project(expr):
                if expr.kind == "checked_concat":
                    if not before_evaluation or schema is None or any(a.kind != "column" for a in expr.args):
                        raise _OutsideAlgebra
                    try:
                        corridor = checked_concat_corridor(snapshot)
                    except SnapshotError:
                        # A projected subplan may omit the checked result.
                        raise _OutsideAlgebra from None
                    if corridor is None or corridor.producer.id != node.id:
                        raise _OutsideAlgebra
                    args = tuple((schema[a.column].type, inputs[a.column]) for a in expr.args)
                    value = intern(("checked concat", source.bag(), replace(expr, args=()), args))
                    if concat_inputs is not None:
                        # The caller bounded this typed expression on every row
                        # of its Initial producer. Transfer the premise only to
                        # the same eligible bag and the same ordered arguments.
                        if record_concat_inputs:
                            concat_inputs.add(value)
                        if value not in concat_inputs:
                            raise _OutsideAlgebra
                        return value
                    maximum = counts.checked_demand(source, [a.column for a in expr.args])
                    for selector in corridor.selectors:
                        limit = selector.count if isinstance(selector, Limit) else selector.limit
                        if limit is None or limit.kind != "literal" or type(limit.value) is not int or maximum > limit.value:
                            raise _OutsideAlgebra
                    # Every eligible argument tuple reaches the result at least
                    # once. Its value and failure share the same typed inputs.
                    return value
                if expr.kind not in WINDOW_KINDS:
                    return scalar(expr, inputs, project, schema, contexts)
                if node.id in bindings:
                    raise _OutsideAlgebra
                domain = source.bag()
                partition = frozenset(source.columns[k] for k in expr.partition_by or ())
                order = tuple((source.columns[k.column], k.ascending, k.nulls_first, k.comparison) for k in expr.order_by or ())
                argument = source.columns[expr.window_input] if expr.window_input is not None else None
                if expr.kind == "window_count" and argument is None:
                    # The folded lookup saw the unit on the grouped side only.
                    argument = scalar(_VOID, {})
                whole_partition = expr.kind in WINDOW_PARTITION_KINDS
                if expr.kind in WINDOW_FRAME_KINDS or expr.kind == "window_dense_rank" or (
                        whole_partition and expr.result_type in {DOUBLE, "Interval"}):
                    # Keep frame membership, exactness and accumulator
                    # obligations in the row evaluator.
                    raise _OutsideAlgebra
                # Rank, row numbers and COUNT restart in each partition. Even a
                # large join can have a small bound once these keys are fixed.
                if (before_evaluation and (not whole_partition or expr.kind == "window_count") and source.max_rows >= 1 << 64
                        and counts.joined_row_bound(source, partition) >= 1 << 64):
                    raise _OutsideAlgebra
                if before_evaluation and expr.kind in {"window_sum", "window_avg", "window_rows_sum"}:
                    # A partition consumes a subset of the input bag. Group
                    # totals can share one absolute-sum bound over all groups.
                    bound = finite_sum_bound(source, node.input, expr.window_input)
                    members = source.max_rows
                    count_may_wrap = expr.kind == "window_avg" and members >= 1 << 64
                    if whole_partition and bound is not None and (bound >= decimal.INF or count_may_wrap):
                        # Only non-NULL arguments in this partition update the
                        # accumulator. A unique nullable key with NULLs distinct
                        # still needs evidence of presence on each contributing row.
                        members = counts.joined_row_bound(source, partition, nonnull=(argument,))
                        bound = min(bound, members * finite_bound(source, node.input, expr.window_input))
                    if not stable_decimal_sum(members, bound, finite_bound(source, node.input, expr.window_input)):
                        raise _OutsideAlgebra
                    if expr.kind == "window_avg" and members >= 1 << 64:
                        raise _OutsideAlgebra
                # ANSI Rank gives ties one rank. Whole-partition reductions
                # depend only on this input bag and the current row's keys.
                spec = replace(expr, partition_by=None, order_by=None, window_input=None)
                if expr.kind in WINDOW_PEER_ORDER_KINDS:
                    if choice is None or (expr.kind == "window_row_number" and not partition and not order):
                        raise _OutsideAlgebra
                    # Couple a permutation of this exact bag within each peer
                    # group. The selected prefix includes this row occurrence.
                    spec = replace(spec, window_name=None, execution_order=None)
                    return intern(("rows window", domain, spec, partition, order, argument, choice))
                if expr.kind == "window_rank":
                    # The definition name is local to this Project. ANSI ranks
                    # use the partition and peer order and emit no ordering.
                    spec = replace(spec, window_name=None)
                value = intern(("window", domain, spec, partition, order, argument))
                if whole_partition and expr.nullable is False:
                    # Each reached row contributes its own required argument. On
                    # empty input there is no detail row to evaluate the Unwrap.
                    counts.required_values.add(value)
                return value

            if node.logical_window:
                source.bag()
            rows = replace(source, columns={c.output: project(c.expression) for c in node.columns})
        elif isinstance(node, Filter):
            source = visit(node.input, matched_only=node.id in padding_filters)
            source.bag()
            source, columns = bind_subplans(node, source)
            rows = replace(source, predicates=source.predicates | conjuncts(node.predicate, columns), exactly_one=False)
        elif isinstance(node, UnionAll) and not node.ordered:
            sources = []
            for arm in node.inputs:
                source = visit(arm.node)
                sources.append(replace(source, max_rows=counts.product_bound(source)))
            union, columns = _union_columns(node, sources, intern, union_layouts)
            for i, name in enumerate(node.output):
                bounds = [finite_bound(source, arm.node, arm.columns[i]) for arm, source in zip(node.inputs, sources)]
                if all(b is not None for b in bounds):
                    finite_bounds[columns[name]] = max(bounds)
                    if all(source.columns[arm.columns[i]] in finite_decimals for arm, source in zip(node.inputs, sources)):
                        finite_decimals.add(columns[name])
                    finite_totals[union, columns[name]] = sum(finite_sum_bound(source, arm.node, arm.columns[i])
                                                              for arm, source in zip(node.inputs, sources))
            rows = _Rows(frozenset((union,)), frozenset(), columns, sum(s.max_rows for s in sources))
        elif isinstance(node, Join):
            left, right = visit(node.left), visit(node.right)
            lvars, lp = left.bag()
            rvars, rp = right.bag()
            if lvars & rvars:
                # A collision would bind two row occurrences to one variable.
                raise _OutsideAlgebra
            marked = marked_left_join(node, left, right)
            if marked is not None:
                return marked
            columns = left.columns | right.columns

            present = set()
            if before_evaluation and schemas is not None and any(k.equal_nulls for k in node.keys):
                for side in (left, right):
                    for predicate in conditions.comparisons.keys() & side.predicates:
                        op, args = conditions.comparisons[predicate]
                        if op.kind in {"eq", "lt", "lte", "gt", "gte"} and not op.null_safe:
                            present.update(args)

            def join_key(k):
                pair = (left.columns[k.left], right.columns[k.right])
                if k.equal_nulls:
                    # For exact scalar keys the two comparisons differ only
                    # when both values are NULL. Facts are local to the
                    # inputs of this join, before either side is padded.
                    if before_evaluation and schemas is not None:
                        a, b = schemas[node.left][k.left], schemas[node.right][k.right]
                        if (a.type == b.type and a.type in _TRANSITIVE_TYPES
                                and (not a.nullable or not b.nullable or pair[0] in present or pair[1] in present)):
                            return call(Expr("eq"), pair)
                    # Like a null-safe filter, this fixes one side given
                    # the other without proving that either is non-NULL.
                    key = intern(("not distinct", *sorted(pair)))
                    counts.null_safe_equalities[key] = pair
                    return key
                return call(Expr("eq"), pair)
            keys = frozenset(join_key(k) for k in node.keys)
            matches = keys | conjuncts(node.predicate, columns)
            if node.kind in {"cross", "inner"}:
                maximum = left.max_rows * right.max_rows
                if before_evaluation and node.keys:
                    if unique_join_side(node, right, False):
                        maximum = min(maximum, left.max_rows)
                    if unique_join_side(node, left, True):
                        maximum = min(maximum, right.max_rows)
                rows = _Rows(lvars | rvars, lp | rp | matches, columns, maximum)
            elif node.kind in {"left_semi", "left_anti", "right_semi", "right_anti"}:
                outer, inner = (left, right) if node.kind.startswith("left") else (right, left)
                retains = exists(inner, matches)
                if node.kind.endswith("anti"):
                    retains = call(Expr("not"), (retains,))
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
                    left_domain, moved = conditions.separate(left_domain, set(preserved_columns.values()))
                elif node.kind == "right":
                    left_domain, matches = (lvars, frozenset()), matches | lp
                    preserved_columns = right.columns
                    right_domain, moved = conditions.separate(right_domain, set(preserved_columns.values()))
                if node.kind in {"left", "right"}:
                    lookup_left = node.kind == "right"
                    kept, probe = (right, left) if lookup_left else (left, right)
                    if unique_join_side(node, probe, lookup_left):
                        # For each kept occurrence there is at most one matching
                        # row. Its columns are determined by the complete lookup
                        # relation and ON condition; a miss supplies NULLs.
                        match = intern(("unique lookup", probe.factors, matches))
                        values = {k: intern(("lookup column", match, v)) for k, v in probe.columns.items()}
                        reverse_unique = unique_join_side(node, kept, not lookup_left)
                        for k, v in probe.columns.items():
                            if v in finite_decimals:
                                finite_decimals.add(values[k])
                            if v in finite_bounds:
                                finite_bounds[values[k]] = finite_bounds[v]
                                if reverse_unique:
                                    # Each probe row supplies at most one kept
                                    # row; unmatched rows contribute NULL.
                                    factor, = kept.factors
                                    probe_id = node.left if lookup_left else node.right
                                    finite_totals[factor, values[k]] = finite_sum_bound(probe, probe_id, k)
                            if v in conditions.equality_types:
                                conditions.equality_types[values[k]] = conditions.equality_types[v]
                                if len(kept.factors) == 1:
                                    # Fixing this row fixes the lookup result,
                                    # including a NULL on a miss. A later
                                    # equijoin can use it to identify a row.
                                    counts.owners[values[k]] = (next(iter(kept.factors)), conditions.equality_types[v])
                        return replace(kept, columns=kept.columns | values)
                if before_evaluation and node.kind == "full" and len(matches) > 1:
                    # The accepted pairs determine which rows need padding.
                    # Equality facts in ON apply only while choosing pairs.
                    matches = conditions.normalize(matches, call, propagate_ranges=True)
                join, projected = _outer_join_fields(intern, node.kind, left, right, left_domain, right_domain, matches)
                lmax, rmax = counts.product_bound(left), counts.product_bound(right)
                bound = outer_join_bound(node.kind, lmax, rmax)
                # With a unique left key each right row contributes at most
                # once, even in a FULL JOIN. The unmatched left rows add at
                # most lmax more. The symmetric bound holds for a unique right.
                if (node.kind in {"left", "full"} and unique_join_side(node, left, True) or
                        node.kind in {"right", "full"} and unique_join_side(node, right, False)):
                    bound = min(bound, lmax + rmax)
                lifted = (projected_predicates(moved, {v: projected[n] for n, v in preserved_columns.items()})
                          if moved else frozenset())
                rows = _Rows(frozenset((join,)), lifted, projected, bound)
                for side, source_id, other_max in ((left, node.left, rmax), (right, node.right, lmax)):
                    # A row supplies its value to each match or to a
                    # single unmatched row. Padding on the other side
                    # supplies NULL. EXCLUSION only emits unmatched rows.
                    copies = 1 if node.kind == "exclusion" else max(1, other_max)
                    for name, value in side.columns.items():
                        if value in finite_decimals:
                            finite_decimals.add(projected[name])
                        if value in finite_bounds:
                            finite_bounds[projected[name]] = finite_bounds[value]
                            # The join factor must keep a valid bound even
                            # before a lifted preserved-side filter runs.
                            if not moved and (total := finite_sum_bound(side, source_id, name)) is not None:
                                finite_totals[join, projected[name]] = copies * total
                # Each produced row fixes all its columns, including NULL extensions.
                # Later joins to unique dimension keys can use those values without
                # assuming that any key of either input survives the outer join.
                counts.factor_bounds[join] = rows.max_rows
                counts.factor_fields[join] = tuple(projected.values())
                if schemas is not None:
                    counts.owners.update({value: (join, schemas[node.id][name].type) for name, value in projected.items()
                                   if schemas[node.id][name].type in INTEGER_TYPES})
        elif isinstance(node, Aggregate) and node.phase in {"undefined", "final"}:
            if fold_distinct and node.phase == "undefined":
                node = fold_argument_deduplication(node, nodes, catalog=catalog,
                                                   recheck_deviation=before_evaluation and fold_deviation)
            counts_rows = (before_evaluation and schemas is not None and not node.keys and not node.distinct_all
                           and node.aggregates and all(t.function == "count" and not t.distinct and not t.unwrap and t.state is None
                                                       and not schemas[node.input][t.input].nullable for t in node.aggregates))
            if node.phase == "final" and not counts_rows:
                raise _OutsideAlgebra
            if not node.keys and not node.aggregates and _closed_probe_input(node.input, nodes, virtual_sites):
                # The only result is one empty tuple, including on empty
                # input. Erase only a total subtree, before numbering scans
                # so the remaining UNION ALL arms still match their peers.
                return _Rows(frozenset(), frozenset(), {}, 1, exactly_one=True)
            source = visit(node.input)
            if counts_rows and source.limit is not None and source.limit[1] is None:
                prefix = nodes[node.input]
                while (isinstance(prefix, Project) and not prefix.logical_window and prefix.id not in bindings
                       and all(_total_probe_expression(c.expression) and not c.error_on_null and not c.require_total
                               and c.require_at_most_one is None for c in prefix.columns)):
                    prefix = nodes[prefix.input]
                if (isinstance(prefix, Limit) and prefix.offset is None and not prefix.ensure_at_most_one
                        and prefix.count.kind == "literal" and 0 < prefix.count.value < 2**64
                        and _closed_probe_input(prefix.input, nodes, virtual_sites)):
                    # Every retained row contributes exactly one. A global
                    # COUNT returns one row even when the prefix is empty.
                    domain = replace(source, limit=None)
                    size = intern(("capped row count", domain.bag(), prefix.count.value))
                    count_presence[size] = exists(domain, frozenset())
                    integral_magnitudes[size] = prefix.count.value
                    counts.required_values.add(size)
                    return _Rows(frozenset(), frozenset(), {t.output: size for t in node.aggregates}, 1, exactly_one=True)
            if node.phase != "undefined":
                raise _OutsideAlgebra
            if before_evaluation:
                source = replace(source, max_rows=counts.product_bound(source))
            keys = frozenset(source.columns[key] for key in node.keys)
            rejected = None
            scheduled = joint_reductions is not None and node.id in joint_reductions.sites
            if before_evaluation:
                assumed_maximum = None
                if group_limits is not None or moment_inputs is not None:
                    shape = source.bag(), keys
                    original = node is nodes[node_id]
                    # The exact (key, integer) deduplication also used by
                    # moment_requirements preserves the DISTINCT histogram.
                    # Its input cardinality can be larger than its output.
                    deduplicated = (not original and len(node.aggregates) == 1
                                    and node.aggregates[0].function == "stddev_samp" and node.aggregates[0].distinct)
                    if ((initial_group_limit is not None and original)
                            or record_moment_inputs and (original or deduplicated)):
                        # Anchor the premise on an actual Initial group over a
                        # positive relational input. A folded deduplication
                        # can consume more rows than the original aggregate.
                        # IN and EXISTS supply predicates over their captured
                        # input bags. Include those inputs in the admission
                        # check. Scalar bindings can instead fail or add a
                        # factor and need their own cardinality proof.
                        inputs = set(_plan_descendants(nodes, node.input))
                        for sub in snapshot.plan.subplans:
                            inputs.update(_plan_descendants(nodes, sub.root))
                        if (all(isinstance(sub, (InSubplan, ExistsSubplan)) for sub in snapshot.plan.subplans)
                                and all(isinstance(n, Filter) or isinstance(n, Scan) and n.pushed_limit is None
                                        or isinstance(n, Project) and not n.logical_window
                                        or isinstance(n, Join) and n.kind in {"cross", "inner"}
                                        for n in (nodes[k] for k in inputs))):
                            if initial_group_limit is not None and original:
                                group_limits[shape] = initial_group_limit
                            if record_moment_inputs and snapshot.semantic_mode is not None:
                                for trait in node.aggregates:
                                    kind = moment_kind(trait, include_deviation)
                                    if kind is not None:
                                        moment_inputs.add((shape, source.columns[trait.input], kind))
                    # The other endpoint needs the identical bag *and* keys,
                    # including predicates, aliases and repeated occurrences.
                    assumed_maximum = group_limits.get(shape) if group_limits is not None else None
                intervals = {}
                divisors = {}
                if any(t.function in {"avg", "stddev_samp"} for t in node.aggregates):
                    intervals = counts.filtered_intervals(source.predicates)
                    for predicate in predicate_divisors.keys() & source.predicates:
                        field, scale = predicate_divisors[predicate]
                        divisors[field] = max(divisors.get(field, 1), scale)
                group_maximum = None
                group_constants = keys
                # Only a request for facts about this exact group can keep
                # going past an unstable lane. It cannot emit a bag signature.
                unstable = {} if summarize_moments and node.id == bound_root else None
                for t in node.aggregates:
                    value = source.columns[t.input]
                    if scheduled and _scheduled_trait(t, joint_reductions.decimal_only):
                        if t.function == "avg" and decimal_reduction(t) and source.max_rows >= 1 << 64:
                            if not keys or counts.joined_row_bound(source, keys) >= 1 << 64:
                                raise _OutsideAlgebra
                        continue
                    if moment_inputs is not None and (shape, value, moment_kind(t, include_deviation)) in moment_inputs:
                        continue
                    magnitude = integral_magnitudes.get(value)
                    divisor = max(integral_divisors.get(value, 1), divisors.get(value, 1))
                    converted = converted_constants.get(value)
                    # Scan sizes and half-open filter intervals both bound
                    # the number of consecutive integer positions spanned.
                    domain_size = counts.field_domain_sizes.get(value)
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
                    constant = value in group_constants or value in conditions.literals or converted is not None
                    three_point_span = domain_size is not None and domain_size - 1 <= 2 * divisor
                    facts = AggregateFacts(
                        finite_sum_bound=finite_sum_bound(source, node.input, t.input), units=units,
                        finite_input_bound=finite_bound(source, node.input, t.input),
                        constant_input=constant, three_point_span=three_point_span, finite_inputs=value in finite_decimals,
                        one_sided=(t.function in {"sum", "avg"} and decimal.is_type(t.output_type)
                                   and one_sided_sum(value, source.predicates, keys)),
                    )
                    if stable_aggregate(t, source.max_rows, facts):
                        continue
                    if keys or assumed_maximum is not None:
                        if group_maximum is None:
                            # The legacy integral AVG model has a separate
                            # exact-domain check even for repeated large inputs.
                            group_maximum, group_constants = counts.joined_row_facts(
                                source, keys, infer_constants=snapshot.semantic_mode is not None)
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
                        maximum = min(maximum, 1 if value in keys else counts.distinct_nonnull_bound(source, keys, value))
                        if stable_aggregate(replace(t, distinct=False), maximum, facts):
                            continue
                    if (maximum == 3 and deviation and not t.distinct
                            and counts.distinct_nonnull_bound(source, keys, value) <= 2):
                        facts = replace(facts, at_most_two_values=True)
                        if stable_aggregate(t, maximum, facts):
                            continue
                    if bound_root is not None and unstable is None:
                        raise _OutsideAlgebra
                    average = integral_average_input(t, allow_distinct=True)
                    if average and units is not None and converted is None:
                        # DISTINCT keeps one occurrence of each source integer
                        # before conversion. Different integers can still round
                        # to the same Double and must contribute separately.
                        per_value = 1 if t.distinct else counts.joined_row_bound(source, keys | {value}, nonnull=(value,))
                        choices = integer_choices(value, source.predicates)
                        if choices is not None and snapshot.semantic_mode is not None:
                            lo, end = integer_bounds(t.state.source_type)
                            allowed = ((x, min(per_value, maximum)) for x in choices if lo <= x < end)
                            if group_profile(t.state.source_type, allowed, subbag_row_limit=maximum)["admitted"]:
                                continue
                        if per_value < maximum:
                            lo, hi = stored_integer_intervals.get(value, (-units * divisor, units * divisor))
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
                    if (bound_root is not None or t.state is None or t.state.kind not in
                            {"binary64_variance_v1", "integral_double_v1"}):
                        raise _OutsideAlgebra
                    if not t.unwrap and not t.distinct:
                        if rejected is None:
                            rejected = rejected_variance_group(node, source, intervals, maximum, group_constants)
                        if rejected:
                            continue
                    if node.id not in companion_bounds:
                        companion = companion_group_rows(snapshot.plan, nodes, node, schemas)
                        if companion is not None:
                            reserve, shared = companion
                            # Both distinct groups lie in this one slice of the
                            # same input bag. The partner consumes its reserve here.
                            capacity = counts.joined_row_bound(source, {source.columns[name] for name in shared})
                            companion = max(0, capacity - reserve)
                        companion_bounds[node.id] = companion
                    observable = companion_bounds[node.id]
                    if observable is not None and stable_aggregate(t, observable, facts):
                        continue
                    if snapshot.semantic_mode is not None and deviation:
                        lo, end = integer_bounds(t.state.source_type)
                        start, stop = intervals.get(value, (lo, end))
                        low, high = stored_integer_intervals.get(value, (lo, end - 1))
                        low, high = max(low, start), min(high, stop - 1)
                        choices = integer_choices(value, source.predicates)
                        if choices is None and high - low < 8:
                            choices = range(low, high + 1)
                        if choices is not None and len(choices) <= 8:
                            allowed = tuple(sorted(x for x in choices if low <= x <= high and x % divisor == 0))
                            if observable is not None:
                                maximum = min(maximum, observable)
                            copies = 1 if t.distinct else counts.joined_row_bound(source, keys | {value}, nonnull=(value,))
                            if stable_variance_domain(allowed, copies, maximum):
                                continue
                    raise _OutsideAlgebra
                if unstable is not None:
                    maximum = counts.joined_row_bound(source, keys) if keys else source.max_rows
                    return MomentSummary(maximum, frozenset(unstable),
                                         _stable_with_multiple_groups(counts, source, keys, unstable))
            arguments = source.columns
            if scheduled:
                # All lanes see the same row at each visit. Keep the complete
                # unlifted input bag, with every field bound to the same
                # factor occurrences. Identical lanes share all state updates.
                def field(name, values):
                    info = schemas[node.input][name]
                    return values[name], info.type, info.nullable

                domain, moved = source.bag(), ()
                # The complete predicate remains part of this group. If it
                # requires v = w, both inputs are present and identical at
                # every visit. Never transfer this fact above the group.
                leaders = conditions.integer_representatives(source.predicates)
                if leaders:
                    arguments = {name: leaders.get(value, value) for name, value in source.columns.items()}
                lanes = tuple((replace(t, input="", output=""), field(t.input, arguments)) for t in node.aggregates)
                key_fields = tuple(field(k, source.columns) for k in node.keys)
                group = intern(("scheduled group", domain, key_fields, frozenset(lanes)))
                joint_reductions.record(group, node.id, lanes)
            else:
                # A comparison on grouping keys accepts or discards the entire
                # group, including its NULL members. A keyless aggregate always
                # produces a row, so no input predicate moves across it.
                domain, moved = conditions.separate(source.bag(), keys.intersection(conditions.equality_types))
                # Only identify two uses of the relaxed aggregate when both
                # endpoint paths independently established that every group fails HAVING.
                group = intern(("filtered group" if rejected else "group", domain, keys))

            def group_key(name):
                value = source.columns[name]
                key = intern(("group key", group, value))
                if value in finite_decimals:
                    finite_decimals.add(key)
                if value in text.stored:
                    text.stored[key] = text.stored[value]
                if value in conditions.equality_types:
                    conditions.equality_types[key] = conditions.equality_types[value]
                if value in counts.required_values:
                    counts.required_values.add(key)
                if value in stored_integer_intervals:
                    stored_integer_intervals[key] = stored_integer_intervals[value]
                    integral_magnitudes[key] = integral_magnitudes[value]
                if value in counts.field_domain_sizes:
                    counts.field_domain_sizes[key] = counts.field_domain_sizes[value]
                if before_evaluation and conditions.equality_types.get(value) in INTEGER_TYPES:
                    # Only predicates retained in this group's interned input
                    # apply to every occurrence of its key. Moved filters
                    # constrain their individual consumer bags instead.
                    choices = integer_choices(value, domain[1])
                    if choices is not None:
                        group_key_choices[key] = choices
                return key
            columns = {} if node.distinct_all else {name: group_key(name) for name in node.keys}
            if node.keys and not node.aggregates and not node.distinct_all:
                deduplications[group] = (source, {columns[k]: source.columns[k] for k in node.keys})
            for trait in node.aggregates:
                if node.distinct_all and trait.function == "distinct":
                    columns[trait.output] = group_key(trait.input)
                elif not trait.unwrap and (
                    (trait.function in {"count", "min", "max", "sum"} and trait.state is None)
                    or (trait.function == "avg" and trait.state is not None and trait.state.kind in {"integral_double_v1", "decimal"})
                    or (before_evaluation and trait.function == "stddev_samp" and trait.state is not None
                        and trait.state.kind == "binary64_variance_v1")
                ):
                    spec = replace(trait, input="", output="")
                    output = intern(("aggregate", group, spec, arguments[trait.input]))
                    columns[trait.output] = output
                    if trait.function == "count":
                        counts.required_values.add(output)
                        if before_evaluation and not keys:
                            integral_magnitudes[output] = source.max_rows
                        if (before_evaluation and (node.id, trait.output) in checked_counts
                                and ((keys and counts.joined_row_bound(source, keys) <= 1) or singleton_numbered_group(node, nodes))):
                            # This bound holds at the actual producer and is
                            # consumed only by a directly attached guard.
                            singleton_counts.add((node.id, trait.output))
                    bound = finite_bound(source, node.input, trait.input)
                    if bound is not None and trait.function in {"sum", "avg"}:
                        finite_bounds[output] = min(decimal.INF - 1, source.max_rows * bound)
                        if trait.function == "sum":
                            # The groups partition their input bag, so the sum of
                            # their absolute finite totals cannot exceed its bound.
                            total = finite_sum_bound(source, node.input, trait.input)
                            finite_totals[group, output] = total
                            if not moved and source.columns[trait.input] in finite_decimals and total < decimal.INF:
                                finite_decimals.add(output)
                else:
                    raise _OutsideAlgebra
            lifted = (projected_predicates(moved, {source.columns[name]: group_key(name) for name in node.keys})
                      if moved else frozenset())
            rows = _Rows(frozenset((group,)), lifted, columns, source.max_rows if keys else 1, exactly_one=not keys)
            if before_evaluation and keys:
                rows = replace(rows, max_rows=counts.group_bound(source.max_rows, keys, source.predicates))
            # A fixed tuple selects at most one group, including for NULL
            # and Decimal NaN. This does not add SQL equality links.
            if schemas is not None and all(is_exact_group_type(schemas[node.input][k].type) for k in node.keys):
                projected = {source.columns[k]: group_key(k) for k in node.keys}
                counts.record_group(group, source, projected)
                if node.id == bound_group:
                    # Every emitted group needs a distinct contributing row
                    # with this tuple. If it fixes all keys, there is at most
                    # one group. Keep this bound local to the requested bag:
                    # its input predicates may not hold at other uses.
                    fixed_inputs = {source.columns[name] for name in fixed_keys}
                    maximum, fixed = counts.joined_row_facts(source, fixed_inputs, infer_constants=True)
                    source_key_bound = min(1, maximum) if keys <= fixed else maximum
        elif isinstance(node, Sort) and node.phase == "undefined":
            source = visit(node.input)
            source.bag()
            order = tuple((source.columns[k.column], k.ascending, k.nulls_first, k.comparison) for k in node.order)
            limit = None if node.limit is None else (scalar(node.limit, {}), None)
            rows = replace(source, order=order, limit=limit)
        elif isinstance(node, Limit) and node.phase == "undefined" and not node.ensure_at_most_one:
            source = visit(node.input)
            count = node.count
            if source.limit is not None:
                # An outer client prefix at least as large as the SQL slice
                # retains it in full, including any earlier offset.
                prior = conditions.literals[source.limit[0]]
                if node.offset is None and count.value >= prior.value:
                    return source
                inner = nodes[node.input]
                if (not isinstance(inner, Limit) or inner.offset is not None or node.offset is not None
                        or inner.count.kind != "literal" or count.kind != "literal"):
                    raise _OutsideAlgebra
                # Composing two adjacent prefixes keeps the shorter one.
                count = min((prior, count), key=lambda literal: literal.value)
            rows = replace(source, limit=(scalar(count, {}), scalar(node.offset, {}) if node.offset else None))
        else:
            raise _OutsideAlgebra
        if isinstance(node, (UnionAll, Aggregate)):
            # Fixing a union or group row fixes each of its fields. It can
            # determine a unique row of another factor without a key of its own.
            factor, = rows.factors
            counts.factor_fields[factor] = tuple(rows.columns.values())
            # A predicate lifted onto a grouped row can restrict this observed
            # bag to one key without restricting the unfiltered group factor.
            counts.factor_bounds[factor] = (counts.group_bound(source.max_rows, keys, domain[1])
                                     if isinstance(node, Aggregate) and node.keys else rows.max_rows)
            if schemas is not None:
                counts.owners.update({value: (factor, schemas[node.id][name].type) for name, value in rows.columns.items()
                               if schemas[node.id][name].type in INTEGER_TYPES})
        if schemas is not None and isinstance(node, (UnionAll, Aggregate, Join)):
            conditions.equality_types.update({value: schemas[node.id][name].type for name, value in rows.columns.items()
                                   if schemas[node.id][name].type in _TRANSITIVE_TYPES})
        return normalize_equalities(rows) if len(rows.predicates) >= 2 else rows

    if bound_root is not None:
        rows = visit(bound_root)
        if summarize_moments:
            return rows if isinstance(rows, MomentSummary) else None
        if group_columns:
            maximum = counts.joined_row_bound(rows, {rows.columns[k] for k in group_columns})
            return maximum if source_key_bound is None else min(maximum, source_key_bound)
        return counts.checked_demand(rows, checked_columns) if checked_columns else counts.product_bound(rows)
    root = visit(snapshot.plan.root)
    result = root.factors, root.predicates, tuple(root.columns[c] for c in snapshot.plan.output), frozenset(scalar_errors), root.order, root.limit
    if formal_bindings is not None:
        return result, counts.joined_row_bound(root, formal_values) <= 1
    return result


def moment_summary(side, group: Aggregate, bound) -> MomentSummary | None:
    """Classify numeric outputs in one pass over the group input, before any consumer."""
    identifiers = {}
    try:
        return _signature(side.snapshot, lambda k: identifiers.setdefault(k, len(identifiers)),
                          before_evaluation=True, row_bound=bound, schemas=side.schemas,
                          bound_root=group.id, summarize_moments=True)
    except _OutsideAlgebra:
        return None


def input_cardinality_bound(snapshot, node, row_bound, schemas, *, checked_columns=(), group_columns=()):
    """Bound producer rows, rows per grouping tuple, or a checked prefix."""
    identifiers = {}
    try:
        return _signature(snapshot, lambda k: identifiers.setdefault(k, len(identifiers)), before_evaluation=True,
                          row_bound=row_bound, schemas=schemas, bound_root=node,
                          checked_columns=checked_columns, group_columns=group_columns)
    except _OutsideAlgebra:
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
            raise _OutsideAlgebra
        (group, (_, lanes)), = sites.matches.items()
        return result, group, lanes

    try:
        return signature(before, schemas[0], first[1]) == signature(after, schemas[1], second[1])
    except _OutsideAlgebra:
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
        except _OutsideAlgebra:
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
        return ("sequence" if first[-2] is not None else "bag",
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
                    return "sequence" if left[-2] is not None else "bag"
        # A self-join may read a single shared scan through several ports.
        # The unlabelled signature numbers each independent row occurrence.
        if before_evaluation and not preserve_scan_order and any(
                k[0] == "scan" and k[2][1] > 0 for k in identifiers):
            def signature(side, symbols):
                return _signature((before, after)[side], symbols, before_evaluation=True, fold_distinct=True,
                                  row_bound=row_bound, schemas=schemas[side],
                                  match_scalar_errors=match_scalar_errors)

            if match_scan_occurrences(signature):
                return "sequence" if left[-2] is not None else "bag"
    except _OutsideAlgebra:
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
                return "sequence" if left[-2] is not None else "bag"
        except _OutsideAlgebra:
            pass
    if before_evaluation and all(s is not None for s in schemas):
        return _match_filtered_joins((before, after), schemas, intern, row_bound, match_scalar_errors)
    return None


def equivalent(before, after, *, before_evaluation=False):
    return proven_observation(before, after, before_evaluation=before_evaluation) is not None
