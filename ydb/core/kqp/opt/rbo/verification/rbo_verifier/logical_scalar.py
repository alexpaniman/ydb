"""Local proof rules for logical scalar expressions and subqueries.

Order erasure is a validated plan transformation before evaluation.
Demand analysis operates afterwards on the original error guards and
the modeled joined rows. It cannot infer demand from a producer alone.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING

from . import smt
from .analysis import ValidatedPlan
from .ir import (
    Aggregate, Column, Expr, Filter, Join, LateralApply, Limit, PlanNode, Project, Projection,
    ScalarSubplan, Scan, Snapshot, Sort, SortOrder, _conjuncts, _total_probe_expression, expression_columns,
    plan_node_inputs,
)
from .relation import (
    Evaluator, MismatchBranch, Relation, RelationFamily, combine_families, slice_can_avoid, successful_family_reachable,
)
from .scalar_decision import ReadConditions, ScalarDecision, supports_decision
from .types import INTEGER_TYPES, family

if TYPE_CHECKING:
    from .global_scalar import GlobalUse


def _bag_input(node: PlanNode) -> str | None:
    """Only these edges consume all their rows without observing their order."""
    if isinstance(node, LateralApply):
        # A domain invocation emits the body bag. LIMIT in the body would
        # observe a sequence and must stop the walk below.
        return node.right
    if (isinstance(node, Aggregate) and node.phase == "undefined" and node.aggregates
            and all(t.function in {"count", "min", "max"} and not t.binary64_reduction for t in node.aggregates)):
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
                    and all(family(validated.schemas[key][o.column].type) == "int" for o in child.order)):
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
    node = nodes[plan.root]
    visible = set(plan.output)
    consumer = None
    while ((isinstance(node, Project) and not node.logical_window)
           or (isinstance(node, Sort) and node.limit is None)):
        if isinstance(node, Project):
            if not through_computed and not _plain_projection(node):
                break
            visible = _visible_inputs(node, visible)
            consumer = node.id
        node = nodes[node.input]
    return node, visible, consumer


def result_concats(snapshot: Snapshot, nodes: Mapping[str, PlanNode]) -> Mapping[str, frozenset[str]]:
    """Find Concat outputs read on every row of a complete logical result.

    Walk back only through direct copies and full sorts. A filter below
    the producer defines its input. A filter above it can skip its value.
    Restrict the input to a single scan with no other consumers or slices.
    """
    if snapshot.stage_graph is not None or snapshot.plan.subplans:
        return {}
    producer, visible, _ = result_source(nodes, snapshot.plan)
    if not isinstance(producer, Project) or producer.logical_window:
        return {}
    required = set()
    for column in producer.columns:
        if _plain_value(column):
            continue
        expr = column.expression
        if (column.error_on_null or column.require_total or column.require_at_most_one is not None
                or expr.kind != "text_call" or expr.fingerprint != "Concat"
                or any(arg.kind not in {"column", "literal", "parameter"} for arg in expr.args)):
            return {}
        if column.output in visible:
            required.add(column.output)
    source = nodes[producer.input]
    while isinstance(source, Filter) or _plain_projection(source):
        source = nodes[source.input]
    if not isinstance(source, Scan) or source.pushed_limit is not None or not required:
        return {}
    return {producer.id: frozenset(required)}


def blocking_filter(snapshot: Snapshot) -> Filter | None:
    """Find a filter that must finish before a positive sorted prefix can return.

    Sorting needs every qualifying row. This forces the filter to test all
    its inputs, but does not force any projected value on a discarded row.
    """
    from .physical_congruence import _has_only_blocking_limits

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
    if not ordered or not isinstance(site, Filter) or not _has_only_blocking_limits(snapshot, filter_offset=offset):
        return None
    return site


def bounded_page(limit: Limit, top: Expr | None = None) -> bool:
    """A positive Uint64 interval with at least one position below the sort cap."""
    skip, count = limit.offset, limit.count
    return (skip is not None and all(x.kind == "literal" and x.result_type == "Uint64"
                                     and type(x.value) is int for x in (skip, count))
            and 0 <= skip.value < skip.value + count.value < 2**64
            and (top is None or (top.kind == "literal" and top.result_type == "Uint64"
                                 and type(top.value) is int and top.value > skip.value)))


@dataclass(frozen=True)
class GuardReduction:
    """The small database is complete only for these exact exclusions."""
    rows: int
    matched: frozenset[tuple[str, str]]
    producers: frozenset[tuple[str, str]] = frozenset()
    pages: frozenset[tuple[str, str]] = frozenset()

    def covers(self, exclusions: list[MismatchBranch]) -> bool:
        # A matched group can be absent from a page. A producer can
        # also fail without a match. Keep all three obligations distinct.
        actual = {(e.scalar_guard_side, e.matched_guard_node, e.logical_guard_node, e.page_guard_node)
                  for e in exclusions}
        expected = {(side, node, None, None) for side, node in self.matched}
        expected.update((side, None, node, None) for side, node in self.producers)
        expected.update((side, None, None, node) for side, node in self.pages)
        return bool(expected) and len(exclusions) == len(expected) and actual == expected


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
        if all(k.column in probe and family(probe[k.column].type) == "int" and k.comparison is None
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
    from .physical_congruence import _has_only_blocking_limits

    return _has_only_blocking_limits(snapshot) or blocking_filter(snapshot) is not None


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


def filtered_lookup(snapshot, checked, field):
    """Find a private checked group filtered before a keyed inner join.

    Only the probe is visible. A strict comparison on the checked field
    rejects a NULL-padded row, so for bags we may equivalently attach
    every count by left join before testing this same predicate.
    """
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or plan.subplans or not snapshot.unordered_result:
        return None
    nodes = plan.node_map()
    join = nodes[plan.root]
    visible = set(plan.output)
    while _plain_projection(join):
        visible = _visible_inputs(join, visible)
        join = nodes[join.input]
    if (not isinstance(join, Join) or join.kind != "inner" or not join.keys
            or join.predicate != Expr("literal", result_type="Bool", nullable=False, value=True)):
        return None
    test = nodes[join.right]
    if not isinstance(test, Filter) or test.input != checked.id:
        return None
    if any(n.id not in {join.id, test.id} and {test.id, checked.id}.intersection(plan_node_inputs(n))
           for n in plan.nodes):
        return None
    if join.left in {test.id, checked.id} or visible.intersection(c.output for c in checked.columns):
        return None
    group = nodes[checked.input]
    if not isinstance(group, Aggregate) or not group.keys:
        return None
    keys = {c.output for c in checked.columns if c.expression.kind == "column" and c.expression.column in group.keys}
    if any(k.right not in keys for k in join.keys):
        return None
    predicate = test.predicate
    if not _total_probe_expression(predicate) or expression_columns(predicate) != {field}:
        return None
    if not any(t.kind in _COMPARISONS and not t.null_safe and Expr("column", column=field) in t.args
               for t in _conjuncts(predicate)):
        return None
    return join, test


def matched_failure(relation: Relation, count: str, scalar, conditions: ReadConditions = ()):
    """Only a present probe row with a matching, failing group demands an error."""
    return smt.or_(*(smt.and_(
        _requires_read(row, scalar, conditions),
        smt.not_(row.values[count].is_null),
        smt.lt(smt.ONE, row.values[count].value),
    ) for row in relation.rows))


def _can_avoid_failure(evaluator, checked, side, complete_output, page, global_page):
    """Return a successful escape condition, or None without a demand proof."""
    from .global_scalar import global_use
    from .physical_congruence import _counted_scalar

    nodes = evaluator.nodes
    values = [c for c in checked.columns if c.require_at_most_one is not None]
    if len(values) != 1 or not _counted_scalar(nodes, checked, values[0], evaluator.schemas, allow_group_keys=True):
        return None
    if page is None and not nodes[checked.input].keys:
        use = global_page or global_use(evaluator.snapshot, evaluator.schemas)
        if use is not None and use.guard == checked.id:
            probe = use.probe.plan.root

            def no_read(relation):
                if use.skip:
                    # Every returned probe carries this same checked value.
                    # Tie order cannot change whether the page is empty.
                    size = smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in relation.rows))
                    return smt.not_(smt.lt(smt.int_value(use.skip), size))
                return smt.not_(smt.or_(*(_requires_read(row, evaluator.scalar, use.conditions)
                                          for row in relation.rows)))

            return successful_family_reachable(
                evaluator.node(probe), evaluator.scalar.script, f"{side}:empty_probe:{probe}",
                no_read,
            )
    value, count = values[0].output, values[0].require_at_most_one
    if not any(c.output == count and c.expression.kind == "column" and c.expression.column == count
               for c in checked.columns):
        return None
    if page is not None:
        join = nodes.get(page.join)
        if (not isinstance(join, Join) or join.kind != "left"
                or join.right != checked.id or value not in page.visible):
            return None
        order = page.probe_order(evaluator.schemas[join.left])

        def fails(row):
            cell = row.values[count]
            return smt.and_(smt.not_(cell.is_null), smt.lt(smt.ONE, cell.value))

        return successful_family_reachable(
            evaluator.node(join.id), evaluator.scalar.script, f"{side}:returned_page:{join.id}",
            lambda relation: slice_can_avoid(relation, order, page.skip, page.count, fails))
    if lookup := filtered_lookup(evaluator.snapshot, checked, value):
        # Evaluate the original plan for its output. For demand only,
        # match probes with the producer *before* its filter. The MIN
        # of two rows could otherwise erase the failing match itself.
        join, test = lookup
        conditions = read_conditions(test.predicate, evaluator.schemas[checked.id][value], {})
        if conditions is None:
            return None
        matches = combine_families(
            (evaluator.node(join.left), evaluator.node(checked.id)),
            lambda pair: evaluator._join(replace(join, right=checked.id), *pair, encoding="baseline"),
        )
        return successful_family_reachable(
            matches, evaluator.scalar.script, f"{side}:unfiltered_matches:{join.id}",
            lambda relation: smt.not_(matched_failure(relation, count, evaluator.scalar, conditions)))
    current, visible, _ = result_source(nodes, evaluator.snapshot.plan, through_computed=True)
    if isinstance(current, (Sort, Limit)):
        current = blocking_filter(evaluator.snapshot)
        if current is None:
            return None
    test = current if isinstance(current, Filter) else None
    join, predicate = comparison_input(nodes, test) if test else (current, None)
    if not isinstance(join, Join) or join.kind != "left" or join.right != checked.id:
        return None
    conditions = ()
    if test is not None:
        conditions = read_conditions(predicate, evaluator.schemas[checked.id][value], evaluator.schemas[join.left])
        if conditions is None:
            return None
    elif not complete_output or value not in visible:
        # A returned value must be read even if its payload is NULL.
        # A terminal slice could keep only rows from other groups.
        return None

    def safe_probe(relation: Relation):
        return smt.not_(matched_failure(relation, count, evaluator.scalar, conditions))

    # A sort in the scalar input can introduce several possible visit orders.
    # Count the error as inevitable only if none can successfully avoid it.
    return successful_family_reachable(evaluator.node(join.id), evaluator.scalar.script,
                                       f"{side}:unconditional_probe:{join.id}", safe_probe)


def demanded_error(
    evaluator: Evaluator,
    result: RelationFamily,
    exclusions: list[MismatchBranch],
    side: str,
    *,
    complete_output: bool,
    page: ReturnedPage | None = None,
    global_page: GlobalUse | None = None,
) -> RelationFamily:
    """Turn a matched checked lookup into a query error, irrespective of timing.

    The producer may also enforce cardinality before any probe, so retain
    the exclusion unless some failing lookup is unconditionally consumed.
    """
    relevant = [(i, b) for i, b in enumerate(exclusions)
                if b.scalar_guard_side == side and b.logical_guard_node is not None]
    if not relevant or evaluator.snapshot.plan.subplans:
        return result
    if len(relevant) > 1:
        if not complete_output or page is not None or global_page is not None:
            return result
        from .returned_scalars import required_failures
        demanded = required_failures(evaluator, side, {g.logical_guard_node: g for _, g in relevant})
        if demanded is None:
            return result
        # A mandatory error already determines the complete result.
        # Otherwise retain every possible failure at an unused producer.
        for index, guard in relevant:
            exclusions[index] = replace(
                guard, predicate=smt.and_(guard.predicate, smt.not_(demanded)), logical_guard_node=None,
                matched_guard_node=guard.logical_guard_node, domain_reason="an unprobed scalar group may fail cardinality")
        return RelationFamily(tuple(replace(o, error=smt.or_(o.error, demanded)) for o in result.outcomes))
    index, guard = relevant[0]
    safe = _can_avoid_failure(evaluator, evaluator.nodes[guard.logical_guard_node], side,
                              complete_output, page, global_page)
    if safe is None:
        return result
    demanded = smt.and_(guard.predicate, smt.not_(safe))
    # Do not let a conditional congruence assume a total producer from
    # discharging just the unused-key exclusion.
    # A keyed page may hide even a matched group. Its own reduction
    # must preserve the prefix through the last requested position.
    # A global page can miss the shared value only if it is empty.
    exclusions[index] = replace(
        guard, predicate=smt.and_(guard.predicate, smt.not_(demanded)), logical_guard_node=None,
        matched_guard_node=guard.logical_guard_node if page is None else None,
        page_guard_node=guard.logical_guard_node if page is not None else None,
        domain_reason=("an unprobed scalar group may fail cardinality" if page is None else
                       "the result slice may omit a failing scalar group"))
    return RelationFamily(tuple(replace(o, error=smt.or_(o.error, demanded)) for o in result.outcomes))
