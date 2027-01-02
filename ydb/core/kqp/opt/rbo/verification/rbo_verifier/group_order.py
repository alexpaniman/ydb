"""When can two results from a grouped input differ on an ordering key?"""

from dataclasses import replace

from .analysis import ValidatedPlan
from .bounds import RowBound
from .evidence import ObservationMatch, step
from .group_cardinality import companion_groups, sorted_group
from .ir import Aggregate, Filter, Join, Limit, Project, SnapshotError, Sort
from .logical_algebra import input_cardinality_bound
from .projection_congruence import projection_match
from .split_aggregate_inputs import collapse_for_bag_proof


def _terminal(plan: ValidatedPlan) -> Sort | None:
    if plan.snapshot.stage_graph is not None:
        return None
    nodes = plan.snapshot.plan.node_map()
    node = nodes[plan.snapshot.plan.root]
    while isinstance(node, (Project, Filter, Limit)):
        node = nodes[node.input]
    if isinstance(node, Sort) and node.phase == "undefined" and isinstance(nodes[node.input], (Aggregate, Join, Project)):
        return node
    return None


def _count_source(plan: ValidatedPlan, sort: Sort, changed):
    """Trace count aliases to the complete bag supporting the group keys.

    The split checker proves that each count receives exactly its own
    inputs. Here we only inspect those counts. The original arms and
    every merge, unwrap and rounding choice stay in the comparison.
    """
    source = sorted_group(plan.snapshot.plan.node_map(), sort)
    if source is None:
        return None
    if source[0].phase == "final":
        if plan.snapshot.plan.subplans:
            return None
        plan = collapse_for_bag_proof(plan)
        if plan is None or not (source := sorted_group(plan.snapshot.plan.node_map(), sort)):
            return None
    group, fields = source
    if group.phase != "undefined":
        return None
    # Two groups need two rows. With exactly two each COUNT of a
    # required value is one, even if the argument is DISTINCT.
    counted = {t.output for t in group.aggregates if t.function == "count"
               and t.state is None and not t.unwrap and not plan.schemas[group.input][t.input].nullable}
    if all(field in counted for key, field in zip(sort.order, fields, strict=True) if key.column in changed):
        return plan, group, 3, "singleton_counts"
    return None


def _minimum_rows(before, sort, changed):
    """Return a producer and a necessary *global* number of input rows."""
    plan = before.snapshot.plan
    nodes = plan.node_map()
    if not isinstance(nodes[sort.input], Join):
        return _count_source(before, sort, changed)

    pair = companion_groups(plan, nodes, before.schemas)
    if pair is None:
        return None
    per_pair = sum(pair.minimum_rows)
    if changed <= pair.shared_outputs:
        return before, pair.group, 2 * per_pair, "disjoint_pairs"
    return before, pair.group, per_pair + min(pair.minimum_rows), "additional_group"


def matching_group_orders(before: ValidatedPlan, after: ValidatedPlan, bound: RowBound) -> ObservationMatch | None:
    """Align the direction and NULL placement of provably constant sort keys.

    In a self-join, two output rows require a third group. Two different
    values of a shared key require two disjoint pairs, hence four groups.
    Use the global input cap, never a cap per value of the shared key.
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
    minimum = _minimum_rows(before, left, changed)
    if minimum is None:
        return None
    source, group, needed, reason = minimum
    rows = input_cardinality_bound(source.snapshot, group.input, bound, source.schemas)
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
                 group=group.id, reason=reason, required_rows=needed, maximum_rows=rows)
    return ObservationMatch(match.observation, check)
