"""Preserve all representative choices through a checked shuffle.

For a fixed group, the set of possible keys is the set of input key
tuples in its peer class. Every tuple can be selected locally, routed
with the other members of the class, and selected again in the final
group. Conversely both choices select a member. Counts, integer sums
and exact extrema are independent of this choice. A single floating
MIN or MAX uses the same argument on the winning peer
class. The partial of an empty or all-NULL input contributes no winner.

This argument needs complete groups, independent choices, and identical
consumers. It gives no license to reassociate floating arithmetic.
"""

from dataclasses import replace

from .aggregate_inputs import fold_argument_deduplication
from .aggregate_types import stable_companion
from .analysis import ValidatedPlan
from .effects import row_source, total_scan
from .evidence import Step, step
from .existence_join import existence_match
from .ir import Aggregate, Filter, Join, Limit, Project, Scan, SnapshotError, Sort
from .logical_congruence import partition_lookup_match
from .physical_folding import fold_endpoint
from .projection_congruence import projection_match
from .types import FLOAT_TYPES


def _selection(plan):
    """One total scan and one choice, surrounded by row-local consumers."""
    snapshot = plan.snapshot
    if snapshot.stage_graph is not None or snapshot.plan.subplans:
        return None
    nodes = snapshot.plan.node_map()
    group = row_source(nodes, snapshot.plan.root)
    if not isinstance(group, Aggregate) or group.phase != "undefined":
        return None
    source = nodes[group.input]
    if isinstance(source, Aggregate):
        # A global count of the non-NULL equivalence classes cannot
        # observe which representative the private deduplication chose.
        if (group.keys or len(group.aggregates) != 1 or group.aggregates[0].function != "count"
                or plan.schemas[source.id][group.aggregates[0].input].type not in FLOAT_TYPES):
            return None
        direct = fold_argument_deduplication(group, nodes)
        if direct is group:
            return None
        kept = tuple(direct if n.id == group.id else n for n in nodes.values() if n.id != source.id)
        plan = ValidatedPlan(replace(snapshot, plan=replace(snapshot.plan, nodes=kept)))
        group = direct
    if not total_scan(row_source(nodes, group.input)):
        return None
    if (group.distinct_all or all(map(stable_companion, group.aggregates))
            or all(t.function == "count" for t in group.aggregates)):
        return plan
    if len(group.aggregates) != 1:
        return None
    trait, = group.aggregates
    if trait.floating_reduction and trait.function in {"min", "max"} and not trait.distinct:
        return plan
    return None


def selection_proof(before: ValidatedPlan, after: ValidatedPlan, row_bound) -> Step | None:
    """Check stage placement before comparing the possible representatives."""
    nodes = after.snapshot.plan.nodes
    if any(not isinstance(node, (Scan, Filter, Project, Join, Aggregate, Limit, Sort)) for node in nodes):
        return None
    fold = fold_endpoint(after.snapshot, after.schemas, row_bound=row_bound, selection=True)
    if fold is None:
        return None
    try:
        collapsed = ValidatedPlan(fold.candidate)
        # A window lookup must return the original row's key bits. Check the
        # complete consumer, including terminal order and any hidden keys.
        if all(stable_companion(t) for n in nodes if isinstance(n, Aggregate) for t in n.aggregates):
            match = partition_lookup_match(before.snapshot, fold.candidate,
                                           (before.schemas, collapsed.schemas), row_bound)
            if match:
                window = step("window_endpoint", (match.check,), observation=match.observation)
                return step("physical_endpoint", (fold.check, window))
        if any(isinstance(n, (Limit, Sort)) for n in nodes):
            return None
        if (match := existence_match(before, collapsed)) and match.observation == "bag":
            return step("physical_endpoint", (fold.check, match.check))
        left, right = _selection(before), _selection(collapsed)
    except SnapshotError:
        return None
    if left is None or right is None:
        return None
    matched = projection_match(left, right, require_layout_change=False, preserve_traits=True)
    if matched is None or matched.observation != "bag":
        return None
    return step("physical_endpoint", (fold.check, step("group_peer_selection", (matched.check,))))
