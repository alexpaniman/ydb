"""Preserve terminal order on a join of two different groups of one input."""

from dataclasses import replace

from .analysis import ValidatedPlan
from .bounds import RowBound
from .evidence import ObservationMatch, step
from .group_cardinality import companion_groups
from .ir import Filter, Join, Limit, Project, SnapshotError, Sort
from .logical_algebra import input_cardinality_bound
from .projection_congruence import projection_match


def _terminal(plan: ValidatedPlan) -> Sort | None:
    if plan.snapshot.stage_graph is not None:
        return None
    nodes = plan.snapshot.plan.node_map()
    node = nodes[plan.snapshot.plan.root]
    while isinstance(node, (Project, Filter, Limit)):
        node = nodes[node.input]
    if isinstance(node, Sort) and node.phase == "undefined" and isinstance(nodes[node.input], Join):
        return node
    return None


def matching_group_orders(before: ValidatedPlan, after: ValidatedPlan, bound: RowBound) -> ObservationMatch | None:
    """Align the direction and NULL placement of provably constant sort keys.

    Two output rows require a third group. Two different values of a
    shared key require two disjoint pairs, hence four groups. Use the
    global input cap, never a cap per value of the shared key.
    """
    left, right = _terminal(before), _terminal(after)
    if left is None or right is None or left.order == right.order or len(left.order) != len(right.order):
        return None
    changed = set()
    for a, b in zip(left.order, right.order):
        if replace(a, ascending=b.ascending, nulls_first=b.nulls_first) != b:
            return None
        if a != b:
            changed.add(a.column)

    snapshot = before.snapshot
    plan = snapshot.plan
    pair = companion_groups(plan, plan.node_map(), before.schemas)
    if pair is None:
        return None
    rows = input_cardinality_bound(snapshot, pair.group.input, bound, before.schemas)
    per_pair = sum(pair.minimum_rows)
    shared = changed <= pair.shared_outputs
    needed = 2 * per_pair if shared else per_pair + min(pair.minimum_rows)
    if rows is None or rows >= needed:
        return None

    # Only the comparator has been justified. Check every other operator
    # and its choices, including the complete reduction schedules.
    aligned = replace(left, order=right.order)
    nodes = tuple(aligned if node.id == left.id else node for node in plan.nodes)
    try:
        normalized = ValidatedPlan(replace(snapshot, plan=replace(plan, nodes=nodes)))
    except SnapshotError:
        return None
    match = projection_match(normalized, after, require_layout_change=False, preserve_traits=True)
    if match is None:
        return None
    check = step("constant_group_sort_keys", (match.check,), sort=left.id, columns=tuple(sorted(changed)),
                 group=pair.group.id, shared=shared, required_rows=needed, maximum_rows=rows)
    return ObservationMatch(match.observation, check)
