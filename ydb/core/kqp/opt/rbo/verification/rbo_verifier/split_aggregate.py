"""Compare bags after reconstructing the inputs of split aggregates."""

from .aggregate_inputs import direct_scan_group
from .evidence import Step, step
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


def _observes_rounding(side, trait) -> bool:
    """A stable or presence-only integer mean cannot distinguish visits."""
    if trait.output not in side.unstable:
        return False
    from .reduction_projection import unaffected_outputs
    outputs = side.direct.snapshot.plan.output
    return not outputs or len(unaffected_outputs(side, frozenset({trait.output}))) != len(outputs)


def _independent_visits(left, right) -> bool:
    """Only transport choices independently when the model allows it."""
    if not left.private_visits() or not right.private_visits():
        return False
    shared = 0
    # The match checks every trait in order. If either side can observe
    # its payload, keep the same arithmetic choices on both sides.
    for a, b in zip(left.group.aggregates, right.group.aggregates, strict=True):
        if a.function == "stddev_samp":
            return False
        if a.integral_average:
            if not (_observes_rounding(left, a) or _observes_rounding(right, b)):
                continue
            # Integer DISTINCT can enumerate in scan order. Two means
            # on identical integer columns could round alike on one
            # scan but differently on separate scans.
            shared += 1
        elif a.floating_reduction and a.function in {"sum", "avg"} and not a.distinct:
            # Each Double DISTINCT has a private visit. Ordinary
            # arithmetic can share a tree or a scan with another mean.
            shared += 1
    return shared <= 1


def split_reduction_visits(before, after, row_bound) -> Step | None:
    """Match the operation traces of complete, unstaged UNION ALL splits.

    Graft each partial sum tree into the final tree in place of its state.
    No real leaf is duplicated or lost. The direct group can visit those
    leaves in tree order. Conversely the split can use a single flush,
    retaining that tree and having only one non-padding final contribution.
    Exact counts, independent representative choices and private input
    visits are necessary for the construction to work for all lanes at once.
    """
    from .double_reductions import match_double_groups, scheduled_averages
    if not any(isinstance(n, Aggregate) and n.phase == "final"
               for s in (before, after) for n in s.snapshot.plan.nodes):
        return None
    groups = match_double_groups(before, after, row_bound)
    if groups is None or not _independent_visits(*groups):
        return None
    a, b = groups
    # Validate the actual sum/count programs on the original DAGs.
    # Integer conversion sits above the DISTINCT membership test. No
    # injectivity or associativity of the converted values is needed.
    conversions = tuple(t.state.source_type for t in a.group.aggregates if t.integral_average)
    if conversions and any(scheduled_averages(s) is None for s in (before, after)):
        return None
    return step("split_reduction_visits", before=a.group.id, after=b.group.id,
                functions=tuple(t.function for t in a.group.aggregates),
                integer_average_sources=conversions,
                distinct=tuple(t.output for t in a.group.aggregates if t.distinct))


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
