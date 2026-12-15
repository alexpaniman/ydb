"""Local proof rules for logical scalar subqueries.

Order erasure is a validated plan transformation before evaluation.
Demand analysis operates afterwards on the original error guards and
the modeled joined rows. It cannot infer demand from a producer alone.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import replace

from . import smt
from .analysis import ValidatedPlan
from .ir import (
    Aggregate, Expr, Filter, Join, LateralApply, Limit, PlanNode, Project, Projection,
    ScalarSubplan, Snapshot, Sort, plan_node_inputs,
)
from .relation import Evaluator, MismatchBranch, Relation, RelationFamily, successful_family_reachable
from .types import family


def _bag_input(node: PlanNode) -> str | None:
    """Only these edges consume all their rows without observing their order."""
    if isinstance(node, LateralApply):
        # A domain invocation emits the body bag. LIMIT in the body would
        # observe a sequence and must stop the walk below.
        return node.right
    if (isinstance(node, Aggregate) and node.phase == "undefined" and node.aggregates
            and all(t.function in {"count", "min", "max"} for t in node.aggregates)):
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
            visible = {c.expression.column for c in node.columns
                       if c.output in visible and _plain_value(c) and c.expression.kind == "column"}
            consumer = node.id
        node = nodes[node.input]
    return node, visible, consumer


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
                if offset is not None or not _bounded_page(site):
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


def _bounded_page(limit: Limit) -> bool:
    """Keep both ends of a literal Skip/Take interval representable in Uint64."""
    skip, count = limit.offset, limit.count
    return (skip is not None and all(x.kind == "literal" and x.result_type == "Uint64"
                                     and type(x.value) is int for x in (skip, count))
            and 0 <= skip.value < skip.value + count.value < 2**64)


def preserves_filter_demand(snapshot: Snapshot) -> bool:
    """Can the evaluator read the filter after stripping a terminal slice?"""
    from .physical_congruence import _has_only_blocking_limits

    return _has_only_blocking_limits(snapshot) or blocking_filter(snapshot) is not None


def comparison_input(nodes, test: Filter):
    """Trace both operands simultaneously, including swaps and repeated aliases."""
    node = nodes[test.input]
    predicate = test.predicate
    while _plain_projection(node):
        if len(predicate.args) != 2 or any(arg.kind != "column" for arg in predicate.args):
            break
        aliases = {c.output: c.expression for c in node.columns}
        if any(arg.column not in aliases for arg in predicate.args):
            break
        predicate = replace(predicate, args=tuple(aliases[arg.column] for arg in predicate.args))
        node = nodes[node.input]
    return node, predicate


def comparison_probe(predicate, value, left):
    """Return the probe column in a direct comparison with a checked field."""
    if (predicate.kind not in {"eq", "lt", "lte", "gt", "gte"} or len(predicate.args) != 2
            or any(a.kind != "column" for a in predicate.args)):
        return None
    probe, lookup = predicate.args
    if probe.column == value:
        probe, lookup = lookup, probe
    return left.get(probe.column) if lookup.column == value else None


def matched_failure(relation: Relation, count: str, *, nonnull_probe: str | None = None):
    """Only a present probe row with a matching, failing group demands an error."""
    return smt.or_(*(smt.and_(
        row.present,
        smt.not_(row.values[nonnull_probe].is_null) if nonnull_probe is not None else smt.TRUE,
        smt.not_(row.values[count].is_null),
        smt.lt(smt.ONE, row.values[count].value),
    ) for row in relation.rows))


def _can_avoid_failure(evaluator, checked, side, complete_output):
    """Return a successful escape condition, or None without a demand proof."""
    from .global_scalar import global_use
    from .physical_congruence import _counted_scalar

    nodes = evaluator.nodes
    values = [c for c in checked.columns if c.require_at_most_one is not None]
    if len(values) != 1 or not _counted_scalar(nodes, checked, values[0], evaluator.schemas, allow_group_keys=True):
        return None
    if not nodes[checked.input].keys:
        use = global_use(evaluator.snapshot, evaluator.schemas)
        if use is not None and use.guard == checked.id:
            probe = use.probe.plan.root

            def no_read(relation):
                return smt.not_(smt.or_(*(smt.and_(
                    row.present,
                    smt.not_(row.values[use.nullable_operand].is_null) if use.nullable_operand is not None else smt.TRUE,
                ) for row in relation.rows)))

            return successful_family_reachable(
                evaluator.node(probe), evaluator.scalar.script, f"{side}:empty_probe:{probe}",
                no_read,
            )
    value, count = values[0].output, values[0].require_at_most_one
    if not any(c.output == count and c.expression.kind == "column" and c.expression.column == count
               for c in checked.columns):
        return None
    current, visible, _ = result_source(nodes, evaluator.snapshot.plan, through_computed=True)
    if isinstance(current, (Sort, Limit)):
        current = blocking_filter(evaluator.snapshot)
        if current is None:
            return None
    test = current if isinstance(current, Filter) else None
    join, predicate = comparison_input(nodes, test) if test else (current, None)
    if not isinstance(join, Join) or join.kind != "left" or join.right != checked.id:
        return None
    nonnull_probe = None
    if test is not None:
        # A NULL operand can bypass the comparison. A nullable column
        # can still be present on the particular row that reaches it.
        probe = comparison_probe(predicate, value, evaluator.schemas[join.left])
        if probe is None:
            return None
        if probe.nullable:
            nonnull_probe = probe.name
    elif not complete_output or value not in visible:
        # A returned value must be read even if its payload is NULL.
        # A terminal slice could keep only rows from other groups.
        return None

    def safe_probe(relation: Relation):
        return smt.not_(matched_failure(relation, count, nonnull_probe=nonnull_probe))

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
) -> RelationFamily:
    """Turn a matched checked lookup into a query error, irrespective of timing.

    The producer may also enforce cardinality before any probe, so retain
    the exclusion unless some failing lookup is unconditionally consumed.
    """
    relevant = [(i, b) for i, b in enumerate(exclusions)
                if b.scalar_guard_side == side and b.logical_guard_node is not None]
    if len(relevant) != 1 or evaluator.snapshot.plan.subplans:
        return result
    index, guard = relevant[0]
    safe = _can_avoid_failure(evaluator, evaluator.nodes[guard.logical_guard_node], side, complete_output)
    if safe is None:
        return result
    demanded = smt.and_(guard.predicate, smt.not_(safe))
    # Do not let a conditional congruence assume a total producer from
    # discharging just the unused-key exclusion.
    exclusions[index] = replace(guard, predicate=smt.and_(guard.predicate, smt.not_(demanded)),
                                logical_guard_node=None, matched_guard_node=guard.logical_guard_node,
                                domain_reason="an unprobed scalar group may fail cardinality")
    return RelationFamily(tuple(replace(o, error=smt.or_(o.error, demanded)) for o in result.outcomes))
