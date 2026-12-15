"""Match the inputs of a logical Double group before and after DISTINCT expansion.

The match alone does not establish equivalence. A caller either checks
which payloads can affect the observation or explicitly requires the
same joint schedules, including representative and tie choices.
"""

from dataclasses import dataclass, replace

from .aggregate_inputs import direct_scan_group_bound, double_distinct_input, stable_double_reduction
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .bounds import RowBound
from .ir import Aggregate, BINARY64_SEMANTIC_MODE, Filter, Project, SnapshotError
from .projection_congruence import _selector_payloads_total, projected_observation
from .split_aggregate import collapse_for_bag_proof
from .types import DOUBLE, INTEGER_TYPES, is_exact_group_type


@dataclass(frozen=True)
class DoubleGroup:
    direct: ValidatedPlan
    group: Aggregate
    consumers: tuple[Project | Filter, ...]
    unstable: frozenset[str]


def _direct_group(original: ValidatedPlan, bound: RowBound) -> DoubleGroup | None:
    """Keep the original group ID and output names through either expansion."""
    side = collapse_for_bag_proof(original)
    if side is None or side.snapshot.plan.subplans:
        return None
    nodes = side.snapshot.plan.node_map()
    group = nodes[side.snapshot.plan.root]
    consumers = []
    while isinstance(group, (Project, Filter)):
        if isinstance(group, Project) and group.logical_window:
            return None
        consumers.append(group)
        group = nodes[group.input]
    if not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all:
        return None
    # A single DISTINCT can expand to just one private key-only group.
    # Do not use this replacement as an unconditional payload identity.
    if isinstance(nodes[group.input], Aggregate):
        direct = double_distinct_input(group, analyze_validated(side))
        if direct is group:
            return None
        plan = side.snapshot.plan
        kept = tuple(direct if n.id == group.id else n for n in plan.nodes if n.id != group.input)
        side = ValidatedPlan(replace(side.snapshot, plan=replace(plan, nodes=kept)))
        group = direct
        nodes = side.snapshot.plan.node_map()
    if not _selector_payloads_total(side):
        return None
    rows = direct_scan_group_bound(group, side.snapshot, nodes, bound)
    schema = side.schemas[group.input]
    if rows is None or any(not is_exact_group_type(schema[key].type) for key in group.keys):
        return None

    unstable = set()
    has_double = False
    for t in group.aggregates:
        if t.unwrap:
            return None
        if t.function == "count" or t.function in {"sum", "min", "max"} and t.output_type in INTEGER_TYPES:
            continue
        # A Welford state is only supported for the single, unsplit
        # DISTINCT expansion. No claim about merging partial states.
        deviation = t.function == "stddev_samp" and t.distinct and len(group.aggregates) == 1
        if schema[t.input].type != DOUBLE or not (t.binary64_reduction or deviation):
            return None
        has_double = True
        # A wrapped count can change AVG presence. Do not silently use
        # the existence of a non-NULL input as a presence certificate.
        if (t.binary64_average or deviation) and rows >= 1 << 64:
            return None
        if not stable_double_reduction(nodes[group.input], t, nodes, distinct=t.distinct, max_rows=rows):
            unstable.add(t.output)
    if not has_double:
        return None
    return DoubleGroup(side, group, tuple(reversed(consumers)), frozenset(unstable))


def match_double_groups(left: ValidatedPlan, right: ValidatedPlan,
                        bound: RowBound) -> tuple[DoubleGroup, DoubleGroup] | None:
    """Check every argument, key, predicate, trait and consumer by input port."""
    for side in (left, right):
        if side.snapshot.semantic_mode != BINARY64_SEMANTIC_MODE or not any(
                t.binary64_reduction or t.function == "stddev_samp"
                for n in side.snapshot.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates):
            return None
    try:
        a, b = (_direct_group(s, bound) for s in (left, right))
    except (AnalysisError, SnapshotError):
        return None
    if a is None or b is None or a.direct is left and b.direct is right:
        return None
    # Even identical ordinary traits can come from independent arms.
    # Preserve their positions and all aliases of the resulting fields.
    if projected_observation(a.direct, b.direct, require_layout_change=False, preserve_traits=True) != "bag":
        return None
    return a, b
