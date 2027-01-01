"""Compare bags after reconstructing the inputs of split aggregates."""

from .aggregate_inputs import direct_scan_group
from .integral_average import integral_average_input
from .ir import Aggregate
from .logical_congruence import proven_observation
from .projection_congruence import projected_observation
from .split_aggregate_inputs import collapse_for_bag_proof
from .types import FLOAT_TYPES, INTEGER_TYPES, is_exact_group_type


def _has_floating_partials(plan):
    return any(isinstance(n, Aggregate) and n.phase == "intermediate"
               and any(plan.schemas[n.input][t.input].type in FLOAT_TYPES or integral_average_input(t)
                       for t in n.aggregates)
               for n in plan.snapshot.plan.nodes)


def _stable_split(original, collapsed, bound):
    """Prove every reconstructed group insensitive to set visits, flushes and final merges."""
    if original is collapsed:
        return True
    snapshot = collapsed.snapshot
    if snapshot.plan.subplans:
        return False
    nodes = snapshot.plan.node_map()
    for final in original.snapshot.plan.nodes:
        if not isinstance(final, Aggregate) or final.phase != "final":
            continue
        group = nodes[final.id]
        schema = collapsed.schemas[group.input]
        if any(not is_exact_group_type(schema[key].type) for key in group.keys):
            return False
        inputs = direct_scan_group(group, snapshot, nodes, bound)
        if inputs is None:
            return False
        for trait in group.aggregates:
            if trait.function == "count" or trait.output_type in INTEGER_TYPES:
                continue
            if not (trait.floating_reduction or integral_average_input(trait, allow_distinct=True)):
                return False
            if not inputs.stable(trait):
                return False
    return True


def split_aggregate_observation(before, after, row_bound, *, exact_avg_inputs=False):
    """Prove the normalized bags, including aggregate bounds on both sides."""
    left, right = collapse_for_bag_proof(before), collapse_for_bag_proof(after)
    if left is None or right is None:
        return None
    if left is before and right is after:
        return None
    if ((_has_floating_partials(before) or _has_floating_partials(after))
            and _stable_split(before, left, row_bound) and _stable_split(after, right, row_bound)):
        result = projected_observation(left, right, require_layout_change=False)
        if result == "bag":
            return result
    # A two-phase AVG may regroup partial sums. Require a proof independent
    # of visitation order, even when both inputs are the very same scan.
    # For the optional stability premise, _merge_arm preserves the full
    # input group of each AVG, tracing keys and argument through aliases.
    # Deduplication preserves the value set, but cannot preserve visitation
    # order. Integral AVG therefore needs the full rounding stability check.
    return proven_observation(left.snapshot, right.snapshot, before_evaluation=True,
                              row_bound=row_bound, schemas=(left.schemas, right.schemas), preserve_scan_order=False,
                              exact_avg_inputs=exact_avg_inputs)
