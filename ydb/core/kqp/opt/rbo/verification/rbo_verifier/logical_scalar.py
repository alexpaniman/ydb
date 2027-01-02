"""Local proof rules for logical scalar expressions and subqueries.

Order erasure is a validated plan transformation before evaluation.
Read conditions identify the probes that require a checked result.
The later scalar_failures pass applies them to the modeled joined rows.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass, replace

from . import smt
from .analysis import ValidatedPlan
from .ir import (
    Aggregate, Column, Expr, Filter, Join, LateralApply, Limit, PlanNode, Project, Projection,
    ScalarSubplan, Scan, Snapshot, Sort, SortOrder, _conjuncts, _total_probe_expression, expression_columns,
    plan_node_inputs,
)
from .outcomes import GuardKind, MismatchBranch, ScalarGuard, Side
from .rows import Relation, RelationFamily, live_row_count
from .scalar_decision import ReadConditions, ScalarDecision, supports_decision
from .scalar_inputs import bounded_page, has_only_blocking_limits
from .types import INTEGER_TYPES, is_exact_group_type


def _bag_input(node: PlanNode) -> str | None:
    """Only these edges consume all their rows without observing their order."""
    if isinstance(node, LateralApply):
        # A domain invocation emits the body bag. LIMIT in the body would
        # observe a sequence and must stop the walk below.
        return node.right
    if (isinstance(node, Aggregate) and node.phase == "undefined" and node.aggregates
            and all(t.function in {"count", "min", "max"} and not t.floating_reduction for t in node.aggregates)):
        return node.input
    return None


def _plain_value(c: Projection) -> bool:
    return (c.expression.kind in {"column", "literal"} and not c.error_on_null
            and not c.require_total and c.require_at_most_one is None)


def _plain_projection(node: PlanNode) -> bool:
    return isinstance(node, Project) and not node.logical_window and all(map(_plain_value, node.columns))


def unordered_inputs(validated: ValidatedPlan) -> ValidatedPlan:
    """Remove only complete integer sorts private to an order-insensitive input."""
    snapshot = validated.snapshot
    nodes = snapshot.plan.node_map()
    uses = Counter(key for node in nodes.values() for key in plan_node_inputs(node))
    uses.update(s.root for s in snapshot.plan.subplans)
    exposed = {snapshot.plan.root}
    exposed.update(consumer for s in snapshot.plan.subplans for consumer in s.consumers)
    # Scalarization returns NULL for zero rows, the only value for one row
    # and a cardinality error for more. No permutation changes these cases.
    inputs = [s.root for s in snapshot.plan.subplans if isinstance(s, ScalarSubplan)]
    inputs.extend(key for node in nodes.values() if (key := _bag_input(node)) is not None)
    replacements = {}
    for key in inputs:
        while uses.get(key) == 1 and key not in exposed:
            child = nodes[key]
            if _plain_projection(child):
                key = child.input
                continue
            if (isinstance(child, Sort) and child.limit is None and child.phase == "undefined"
                    and all(validated.schemas[key][o.column].type in INTEGER_TYPES for o in child.order)):
                columns = tuple(Projection(name, Expr("column", column=name)) for name in validated.schemas[key])
                replacements[key] = Project(key, child.input, columns, False)
            break
    if not replacements:
        return validated
    plan = replace(snapshot.plan, nodes=tuple(replacements.get(n.id, n) for n in snapshot.plan.nodes))
    return ValidatedPlan(replace(snapshot, plan=plan))


def _visible_inputs(node: Project, visible):
    return {c.expression.column for c in node.columns
            if c.output in visible and _plain_value(c) and c.expression.kind == "column"}


def result_source(nodes, plan, *, through_computed=False):
    """Trace visible copies to the operator that supplies every result row.

    In demand analysis, a computed sibling cannot hide a direct copy.
    Never infer a read from an argument inside a computed expression.
    Structural comparison still stops at the entire computed map.
    """
    node, visible, consumer, _ = _trace_outputs(nodes, plan, through_computed=through_computed)
    return node, visible, consumer


def _trace_outputs(nodes, plan, *, through_computed=False, count_pages=False):
    node = nodes[plan.root]
    visible = set(plan.output)
    consumer = None
    capacity = None
    while True:
        if isinstance(node, Project) and not node.logical_window:
            if not through_computed and not _plain_projection(node):
                break
            visible = _visible_inputs(node, visible)
            consumer = node.id
        elif isinstance(node, Sort) and node.limit is None:
            pass
        elif count_pages and isinstance(node, (Sort, Limit)) and node.phase == "undefined":
            if isinstance(node, Limit) and (node.offset is not None or node.ensure_at_most_one):
                break
            count = node.limit if isinstance(node, Sort) else node.count
            if count.kind != "literal" or not count.value:
                break
            capacity = count.value if capacity is None else min(capacity, count.value)
        else:
            break
        node = nodes[node.input]
    return node, visible, consumer, capacity


@dataclass(frozen=True)
class ResultDemand:
    """Fields required on every row if all of them fit the original page."""
    producer: Project
    columns: frozenset[str]
    capacity: int | None

    def required(self, node: Project, inputs: RelationFamily) -> frozenset[str]:
        if node != self.producer:
            return frozenset()
        # The path consists only of copies, sorts and unoffset pages.
        # Count actual slots, including every possible join match. When
        # they all fit, each present row must contribute its result. No
        # claim about a request for end-of-input is needed here.
        if self.capacity is not None and any(live_row_count(o.relation) > self.capacity for o in inputs.outcomes):
            return frozenset()
        return self.columns


def returned_unwraps(snapshot: Snapshot) -> ResultDemand | None:
    """Trace returned Unwraps before stripping any terminal operators.

    All guarded projections at this site must be direct copies demanded
    by the result. Name the checked input columns, just as the totality
    observer does. The Project still raises an error on a present NULL.
    """
    if snapshot.stage_graph is not None or snapshot.plan.subplans:
        return None
    producer, visible, _, capacity = _trace_outputs(snapshot.plan.node_map(), snapshot.plan, count_pages=True)
    if not isinstance(producer, Project) or producer.logical_window:
        return None
    checked = set()
    for column in producer.columns:
        if _plain_value(column):
            continue
        if (column.expression.kind != "column" or column.output not in visible
                or not column.error_on_null or not column.require_total or column.require_at_most_one is not None):
            return None
        checked.add(column.expression.column)
    return ResultDemand(producer, frozenset(checked), capacity) if checked else None


def result_concats(snapshot: Snapshot, nodes: Mapping[str, PlanNode]) -> ResultDemand | None:
    """Identify directly visible Concat calls in a complete logical result.

    Demand concerns the output of this Project only. The operators below
    it determine which rows reach it. Nested calls still get their own
    size exclusions, as do calls in a hidden sibling.
    """
    if snapshot.stage_graph is not None or snapshot.plan.subplans:
        return None
    producer, visible, _, capacity = _trace_outputs(nodes, snapshot.plan, count_pages=True)
    if not isinstance(producer, Project) or producer.logical_window:
        return None
    required = set()
    for column in producer.columns:
        if _plain_value(column):
            continue
        expr = column.expression
        if (column.error_on_null or column.require_total or column.require_at_most_one is not None
                or expr.kind != "text_call" or expr.fingerprint != "Concat"):
            return None
        if column.output in visible:
            required.add(column.output)
    return ResultDemand(producer, frozenset(required), capacity) if required else None


def blocking_filter(snapshot: Snapshot) -> Filter | None:
    """Find a filter that must finish before a positive sorted prefix can return.

    Sorting needs every qualifying row. This forces the filter to test all
    its inputs, but does not force any projected value on a discarded row.
    """

    if snapshot.stage_graph is not None:
        return None
    nodes = snapshot.plan.node_map()
    site = nodes[snapshot.plan.root]
    ordered = False
    offset = None
    while _plain_projection(site) or isinstance(site, (Sort, Limit)):
        if isinstance(site, (Sort, Limit)) and site.phase != "undefined":
            return None
        if isinstance(site, Limit):
            if site.ensure_at_most_one:
                return None
            if site.offset is not None:
                if offset is not None:
                    return None
                offset = site.id
        if isinstance(site, Sort):
            if not site.order:
                return None
            ordered = True
        site = nodes[site.input]
    if not ordered or not isinstance(site, Filter) or not has_only_blocking_limits(snapshot, page_offset=offset):
        return None
    return site


@dataclass(frozen=True, slots=True)
class GuardReduction:
    """The small database is complete only for these exact exclusions."""
    rows: int
    sites: frozenset[ScalarGuard]

    def __post_init__(self):
        if type(self.rows) is not int or self.rows <= 0:
            raise ValueError("a guard reduction needs positive support")
        object.__setattr__(self, "sites", frozenset(self.sites))
        keys = {(g.side, g.node) for g in self.sites if g.node is not None}
        if not keys or len(keys) != len(self.sites):
            raise ValueError("each logical producer must have exactly one residual")

    def preserves_page(self, side: Side) -> bool:
        return any(g.side == side and g.kind is GuardKind.UNREAD_PAGE for g in self.sites)

    def covers(self, exclusions: list[MismatchBranch]) -> bool:
        # Reject duplicates, unrelated exclusions and even a different
        # demand condition at the very same producer.
        return len(exclusions) == len(self.sites) and {e.scalar_guard for e in exclusions} == self.sites


@dataclass(frozen=True)
class ReturnedPage:
    """A literal slice of a left join with direct copies in the result."""
    join: str
    visible: frozenset[str]
    skip: int
    count: int
    order: tuple[SortOrder, ...]

    def probe_order(self, probe: Mapping[str, Column]) -> tuple[SortOrder, ...]:
        """A failing lookup has no defined payload to order by."""
        if all(k.column in probe and probe[k.column].type in INTEGER_TYPES and k.comparison is None
               for k in self.order):
            return self.order
        return ()


def _page_order(nodes, source) -> tuple[SortOrder, ...]:
    """Use only the sort directly selecting the page, following copies to the join."""
    if not isinstance(source, Sort):
        return ()
    order, node = source.order, nodes[source.input]
    while isinstance(node, Project) and not node.logical_window:
        aliases = {c.output: c.expression.column for c in node.columns
                   if _plain_value(c) and c.expression.kind == "column"}
        if not all(key.column in aliases for key in order):
            return ()
        order = tuple(replace(key, column=aliases[key.column]) for key in order)
        node = nodes[node.input]
    return order if isinstance(node, Join) else ()


def _retains_inner_page(node: Limit, nodes) -> bool:
    """A plain outer Take at least as large as the SQL page is an identity."""
    if node.offset is not None:
        return False
    source = nodes[node.input]
    while _plain_projection(source):
        source = nodes[source.input]
    if not isinstance(source, Limit) or source.ensure_at_most_one or source.phase != "undefined":
        return False
    outer, inner = node.count, source.count
    return (all(n.kind == "literal" and n.result_type == "Uint64" and type(n.value) is int
                for n in (inner, outer)) and 0 < inner.value <= outer.value)


def returned_page(original: Snapshot) -> ReturnedPage | None:
    """Read the original slice even when the comparison stripped a common sort."""
    if original.stage_graph is not None or original.plan.subplans:
        return None
    nodes = original.plan.node_map()
    node, visible = nodes[original.plan.root], set(original.plan.output)
    skip, count = 0, None
    order = ()
    page_input = None
    while (isinstance(node, Project) and not node.logical_window) or isinstance(node, (Sort, Limit)):
        if isinstance(node, Project):
            visible = _visible_inputs(node, visible)
        else:
            if node.phase != "undefined":
                return None
            if isinstance(node, Limit):
                if node.ensure_at_most_one:
                    return None
                if count is None and _retains_inner_page(node, nodes):
                    node = nodes[node.input]
                    continue
                if node.offset is not None:
                    if not bounded_page(node):
                        return None
                    skip = node.offset.value
                cap = node.count
                page_input = node.input
            else:
                cap = node.limit
            if cap is not None:
                if (cap.kind != "literal" or cap.result_type != "Uint64"
                        or type(cap.value) is not int or cap.value <= 0):
                    return None
                if count is not None:
                    # TopSort(K) directly below Skip/Take selects the same
                    # ordered prefix, including all permitted choices at ties.
                    # Another sort or slice in between needs its own proof.
                    if not isinstance(node, Sort) or node.id != page_input or cap.value <= skip:
                        return None
                    count = min(count, cap.value - skip)
                else:
                    count = cap.value
                    order = _page_order(nodes, node if isinstance(node, Sort) else nodes[node.input])
        node = nodes[node.input]
    if count is None or not visible or not isinstance(node, Join) or node.kind != "left":
        return None
    return ReturnedPage(node.id, frozenset(visible), skip, count, order)


def preserves_filter_demand(snapshot: Snapshot) -> bool:
    """Can the evaluator read the filter after stripping a terminal slice?"""
    return has_only_blocking_limits(snapshot) or blocking_filter(snapshot) is not None


_COMPARISONS = {"eq", "lt", "lte", "gt", "gte"}


def comparison_input(nodes, test: Filter):
    """Trace simultaneous aliases and at most one layer of integer computations."""
    def substitute(term, copies):
        if term.kind == "column":
            return copies[term.column]
        if not term.args:
            return term
        return replace(term, args=tuple(substitute(a, copies) for a in term.args))

    node, predicate = nodes[test.input], test.predicate
    computed = False
    while isinstance(node, Project) and not node.logical_window:
        if not _plain_projection(node):
            # Substitution through repeated computed aliases can grow
            # exponentially. Limit the extra work to one operation per use.
            if computed or any(not _filter_operand(c) for c in node.columns):
                break
            computed = True
        aliases = {c.output: c.expression for c in node.columns}
        if not _total_probe_expression(predicate) or not expression_columns(predicate) <= aliases.keys():
            break
        predicate = substitute(predicate, aliases)
        node = nodes[node.input]
    return node, predicate


def _filter_operand(column: Projection) -> bool:
    if _plain_value(column):
        return True
    expr = column.expression
    return (not column.error_on_null and not column.require_total and column.require_at_most_one is None
            and expr.kind in {"add", "sub", "mul", "div", "rem", "cast_integral", "wrap_integral", "widen_integral"}
            and expr.result_type in INTEGER_TYPES
            and all(a.kind in {"column", "literal", "parameter"} for a in expr.args))


def _other_operand(predicate: Expr, value: str) -> Expr | None:
    if predicate.kind not in _COMPARISONS or len(predicate.args) != 2:
        return None
    probe, lookup = predicate.args
    if probe.kind == "column" and probe.column == value:
        probe, lookup = lookup, probe
    return probe if lookup.kind == "column" and lookup.column == value else None


def comparison_probe(predicate, value, left):
    """Return the probe column in a direct comparison with a checked field."""
    other = _other_operand(predicate, value)
    return left.get(other.column) if other is not None and other.kind == "column" else None


def _read_path(term: Expr, value: str) -> list[tuple[Expr, int]] | None:
    """Find the first occurrence, recording the child port at each operation.

    The caller checks all siblings for other uses. The path and its
    disjoint siblings together cover the expression in linear time.
    """
    if term.kind == "column":
        return [] if term.column == value else None
    for index, child in enumerate(term.args):
        path = _read_path(child, value)
        if path is not None:
            path.append((term, index))
            return path
    return None


def _gate(term: Expr, positive: bool) -> tuple[Expr, ...]:
    """Require TRUE or FALSE. Neither condition accepts SQL NULL."""
    if not positive:
        term = Expr("not", (term,))
    while term.kind == "not" and term.args[0].kind == "not":
        term = term.args[0].args[0]
    return _conjuncts(term)


def _choice_gate(term: Expr, index: int) -> tuple[Expr, ...] | None:
    """Require the selected arm or a test whose two alternatives disagree."""
    condition, yes, no = term.args
    if term.kind == "if_present":
        if index == 2:
            return _gate(Expr("exists", (condition,)), False)
        # COALESCE returns the optional payload unchanged when present.
        # Never extract a condition from a bound lambda body.
        if index == 0 and yes == Expr("bound", depth=0):
            return ()
        return None
    if index == 0:
        # With opposite present Booleans the filter needs the decision.
        if term.result_type != "Bool":
            return None
        return _gate(Expr("eq", (yes, no)), False)
    if condition.kind == "literal":
        return () if condition.value == (index == 1) else None
    return _gate(condition, index == 1)


def read_conditions(predicate: Expr, field: Column, probe_columns: Mapping[str, Column]) -> ReadConditions | None:
    """Sufficient conditions on one probe for a checked filter input.

    Follow the selected expression all the way to the checked field.
    Every condition must be evaluable before attaching the lookup.
    Use the field's nullability before any outer join padding.
    """
    if not _total_probe_expression(predicate):
        return None
    if not (expression_columns(predicate) - {field.name}).issubset(probe_columns):
        return None
    path = _read_path(predicate, field.name)
    if path is None:
        return None
    gates = _path_conditions(path, field, probe_columns)
    if gates is None and any(term.kind in {"if", "if_present"} and _choice_gate(term, port) is None
                             for term, port in path):
        # Leave dead branches and unrecognized lambda handlers at the producer.
        return None
    # Preserve the inexpensive checks for a simple comparison.
    # A conditional can also distinguish TRUE from a missing result.
    if path and gates != () and supports_decision(field.type) and (
            field.type == "Bool" or gates is None or any(term.kind == "if" and port == 0 for term, port in path)):
        return ScalarDecision(predicate, field, gates, tuple(path))
    return gates


def _path_conditions(path, field, probe_columns):
    conditions = []
    tested = False
    for term, index in reversed(path):
        siblings = [arg for i, arg in enumerate(term.args) if i != index]
        if any(field.name in expression_columns(arg) for arg in siblings):
            return None
        if term.kind == "not":
            continue
        if term.kind in {"and", "or"}:
            for sibling in siblings:
                conditions.extend(_gate(sibling, term.kind == "and"))
        elif term.kind in {"if", "if_present"}:
            gate = _choice_gate(term, index)
            if gate is None:
                return None
            conditions.extend(gate)
        elif term.kind == "exists":
            # A left join can know a required payload is present from
            # the match flag alone. Inspect nullability before padding.
            if tested or not field.nullable or term.args[0].kind != "column":
                return None
            tested = True
        elif term.kind in _COMPARISONS and not tested:
            tested = True
            other, = siblings
            direct = term.args[index].kind == "column"
            if term.null_safe and direct and field.nullable:
                continue  # Even a NULL probe needs the checked NULL flag.
            if other.kind == "literal" and other.value is not None:
                continue
            if other.kind == "column" and not probe_columns[other.column].nullable:
                continue
            present = Expr("exists", (other,))
            if present not in conditions:
                conditions.append(present)
        else:
            return None
    # A Bool can supply the predicate itself, including through NOT,
    # neutral siblings and selected branches. An empty path is a direct
    # read. Every other type needs an explicit comparison or NULL test.
    return tuple(conditions) if tested or field.type == "Bool" else None


def _requires_read(row, scalar, conditions):
    changed = smt.FALSE
    if isinstance(conditions, ScalarDecision):
        changed = conditions.changes(row, scalar)
        conditions = conditions.gates
    forced = smt.FALSE if conditions is None else smt.and_(
        *(scalar.is_true(scalar.evaluate(term, row.values)) for term in conditions))
    return smt.and_(row.present, smt.or_(changed, forced))


@dataclass(frozen=True)
class FilteredLookup:
    """The parameter match before testing the checked scalar value."""
    match: Join
    predicate: Expr
    filter_id: str | None

    def demand(self, field: Column) -> ReadConditions | None:
        if self.filter_id is not None:
            return read_conditions(self.predicate, field, {})
        # A same-type ordinary equality can accept a present copy of
        # this probe and reject another value. Neither a missing probe
        # nor a Decimal NaN gives that evidence.
        probe, _ = self.predicate.args
        return (Expr("eq", (probe, probe)),)


def _rejects_missing(term: Expr, field: str) -> bool:
    # NOT UNKNOWN stays UNKNOWN. Do not descend through OR or through a
    # null-safe comparison, either of which could admit the padded row.
    while term.kind == "not":
        term, = term.args
    return (term.kind in _COMPARISONS and not term.null_safe
            and Expr("column", column=field) in term.args)


def filtered_lookup(snapshot, checked, field, schemas) -> FilteredLookup | None:
    """Separate the parameter match from a strict test of a private lookup.

    The test may have been pushed into the right input or absorbed into
    one additional inner join key. It rejects a NULL-padded row, so for
    bags we may attach every count by left join before that same test.
    """
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or plan.subplans or not snapshot.unordered_result:
        return None
    nodes = plan.node_map()
    join, visible, _ = result_source(nodes, plan)
    if (not isinstance(join, Join) or join.kind != "inner" or not join.keys
            or join.predicate != Expr("literal", result_type="Bool", nullable=False, value=True)
            or visible.intersection(c.output for c in checked.columns)):
        return None
    group = nodes[checked.input]
    if not isinstance(group, Aggregate) or not group.keys:
        return None
    keys = {c.output for c in checked.columns
            if c.expression.kind == "column" and c.expression.column in group.keys}
    test = nodes[join.right]
    private = {test.id, checked.id}
    if join.left in private or any(
            n.id not in {join.id, test.id} and private.intersection(plan_node_inputs(n)) for n in plan.nodes):
        return None
    if isinstance(test, Filter) and test.input == checked.id:
        if (any(k.right not in keys for k in join.keys)
                or not _total_probe_expression(test.predicate) or expression_columns(test.predicate) != {field}
                or not any(_rejects_missing(t, field) for t in _conjuncts(test.predicate))):
            return None
        return FilteredLookup(replace(join, right=checked.id), test.predicate, test.id)
    if test.id != checked.id:
        return None
    matches = tuple(k for k in join.keys if k.right in keys)
    tests = [k for k in join.keys if k.right not in keys]
    if not matches or len(tests) != 1:
        return None
    key, = tests
    dtype = schemas[checked.id][field].type
    if (key.right != field or not key.sql_equality or not is_exact_group_type(dtype)
            or dtype != schemas[join.left][key.left].type):
        return None
    predicate = Expr("eq", (Expr("column", column=key.left), Expr("column", column=field)))
    return FilteredLookup(replace(join, keys=matches), predicate, None)


def matched_failure(relation: Relation, count: str, scalar, conditions: ReadConditions = ()):
    """Only a present probe row with a matching, failing group demands an error."""
    return smt.or_(*(smt.and_(
        _requires_read(row, scalar, conditions),
        smt.not_(row.values[count].is_null),
        smt.lt(smt.ONE, row.values[count].value),
    ) for row in relation.rows))
