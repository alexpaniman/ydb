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
    Aggregate, Expr, Filter, Join, LateralApply, PlanNode, Project, Projection,
    ScalarSubplan, Sort, plan_node_inputs,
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


def _plain_projection(node: PlanNode) -> bool:
    return isinstance(node, Project) and not node.logical_window and all(
        c.expression.kind in {"column", "literal"} and not c.error_on_null
        and not c.require_total and c.require_at_most_one is None for c in node.columns)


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


def comparison_input(nodes, test: Filter):
    """Follow a comparison through maps that only keep or reorder named fields."""
    node = nodes[test.input]
    while _plain_projection(node) and all(
            c.expression.kind == "column" and c.expression.column == c.output for c in node.columns):
        node = nodes[node.input]
    return node


def comparison_probe(predicate, value, left):
    """Return the probe column in a direct comparison with a checked field."""
    if (predicate.kind not in {"eq", "lt", "lte", "gt", "gte"} or len(predicate.args) != 2
            or any(a.kind != "column" for a in predicate.args)):
        return None
    probe, lookup = predicate.args
    if probe.column == value:
        probe, lookup = lookup, probe
    return left.get(probe.column) if lookup.column == value else None


def matched_failure(relation: Relation, count: str):
    """Only a present probe row with a matching, failing group demands an error."""
    return smt.or_(*(smt.and_(row.present, smt.not_(row.values[count].is_null),
                              smt.lt(smt.ONE, row.values[count].value)) for row in relation.rows))


def _can_avoid_failure(evaluator, checked, side):
    """Return a successful escape condition, or None without a demand proof."""
    from .global_scalar import direct_comparison
    from .physical_congruence import _counted_scalar

    nodes = evaluator.nodes
    values = [c for c in checked.columns if c.require_at_most_one is not None]
    if len(values) != 1 or not _counted_scalar(nodes, checked, values[0], evaluator.schemas, allow_group_keys=True):
        return None
    if not nodes[checked.input].keys:
        comparison = direct_comparison(evaluator.snapshot, evaluator.schemas)
        if comparison is not None and comparison.guard == checked.id:
            # The closed input fixes the count. Given a failing count, only
            # an empty probe can avoid reading the single checked row.
            probe = comparison.probe.plan.root
            return successful_family_reachable(
                evaluator.node(probe), evaluator.scalar.script, f"{side}:empty_probe:{probe}",
                lambda relation: smt.not_(smt.or_(*(row.present for row in relation.rows))),
            )
    value, count = values[0].output, values[0].require_at_most_one
    if not any(c.output == count and c.expression.kind == "column" and c.expression.column == count
               for c in checked.columns):
        return None
    current = nodes[evaluator.snapshot.plan.root]
    while ((isinstance(current, Project) and not current.logical_window)
           or (isinstance(current, Sort) and current.limit is None)):
        current = nodes[current.input]
    if not isinstance(current, Filter):
        return None
    join = comparison_input(nodes, current)
    if not isinstance(join, Join) or join.kind != "left" or join.right != checked.id:
        return None
    # A nullable probe or a compound predicate can bypass the comparison.
    probe = comparison_probe(current.predicate, value, evaluator.schemas[join.left])
    if probe is None or probe.nullable:
        return None

    def safe_probe(relation: Relation):
        return smt.not_(matched_failure(relation, count))

    # A sort in the scalar input can introduce several possible visit orders.
    # Count the error as inevitable only if none can successfully avoid it.
    return successful_family_reachable(evaluator.node(join.id), evaluator.scalar.script,
                                       f"{side}:unconditional_probe:{join.id}", safe_probe)


def demanded_error(
    evaluator: Evaluator,
    result: RelationFamily,
    exclusions: list[MismatchBranch],
    side: str,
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
    safe = _can_avoid_failure(evaluator, evaluator.nodes[guard.logical_guard_node], side)
    if safe is None:
        return result
    demanded = smt.and_(guard.predicate, smt.not_(safe))
    # Do not let a conditional congruence assume a total producer from
    # discharging just the unused-key exclusion.
    exclusions[index] = replace(guard, predicate=smt.and_(guard.predicate, smt.not_(demanded)),
                                logical_guard_node=None, matched_guard_node=guard.logical_guard_node,
                                domain_reason="an unprobed scalar group may fail cardinality")
    return RelationFamily(tuple(replace(o, error=smt.or_(o.error, demanded)) for o in result.outcomes))
