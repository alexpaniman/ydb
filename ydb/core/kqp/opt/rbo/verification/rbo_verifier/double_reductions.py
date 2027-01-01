"""Match the inputs of a logical binary64 group before and after DISTINCT expansion.

The match alone does not establish equivalence. A caller either checks
which payloads can affect the observation, proves a correspondence of
the operations or explicitly requires the same joint schedules.
"""

from dataclasses import dataclass, replace

from .aggregate_inputs import ScanGroup, direct_scan_group, private_distinct_input
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .bounds import RowBound
from .effects import row_source, total_scan
from .evidence import Step, step
from .integral_average import integral_average_input
from .ir import Aggregate, BINARY64_SEMANTIC_MODE, Filter, Project, SnapshotError, binary64_average_state
from .projection_congruence import _selector_payloads_total, projected_observation, projection_match
from .split_aggregate_inputs import collapse_for_bag_proof
from .types import DOUBLE, INTEGER_TYPES, is_exact_group_type


@dataclass(frozen=True)
class DoubleGroup:
    direct: ValidatedPlan
    group: Aggregate
    inputs: ScanGroup
    consumers: tuple[Project | Filter, ...]
    unstable: frozenset[str]

    def private_visits(self) -> bool:
        """A single complete group, no observer of intermediate state or order."""
        plan = self.direct.snapshot.plan
        nodes = plan.node_map()
        return (row_source(nodes, plan.root) is self.group
                and total_scan(row_source(nodes, self.group.input)))


def scheduled_averages(original: ValidatedPlan) -> ValidatedPlan | None:
    """Compile each integral AVG to its binary64 operations on the original DAG.

    Preserve the integer input including its width and NULL policy. In
    particular a DISTINCT set still compares integers. Convert only on
    entry to the accumulator. The wire format always names the original
    state. This second encoding must validate every producer and consumer
    with identical visible schemas, including any NULL-padded union arms.
    """
    snapshot = original.snapshot
    if (snapshot.stage_graph is not None or snapshot.plan.subplans
            or snapshot.semantic_mode != BINARY64_SEMANTIC_MODE):
        return None

    def schedule(t):
        if not t.integral_average:
            return t
        state = binary64_average_state(t.state.nullable, source_type=t.state.source_type)
        return replace(t, state=state)

    nodes = tuple(replace(n, aggregates=tuple(map(schedule, n.aggregates))) if isinstance(n, Aggregate) else n
                  for n in snapshot.plan.nodes)
    if nodes == snapshot.plan.nodes:
        return original
    try:
        compiled = ValidatedPlan(replace(snapshot, plan=replace(snapshot.plan, nodes=nodes)))
    except (AnalysisError, SnapshotError):
        return None
    return compiled if compiled.schemas == original.schemas else None


def _replace_private_group(side, group, direct):
    plan = side.snapshot.plan
    kept = tuple(direct if n.id == group.id else n for n in plan.nodes if n.id != group.input)
    return ValidatedPlan(replace(side.snapshot, plan=replace(plan, nodes=kept)))


@dataclass(frozen=True, slots=True)
class _Visit:
    plan: ValidatedPlan
    function: str
    expanded: bool


def _private_visit(side: ValidatedPlan, bound: RowBound) -> _Visit | None:
    """One complete reduction over a total scan, with no shared group or partial state."""
    snapshot = side.snapshot
    if (snapshot.stage_graph is not None or snapshot.plan.subplans
            or snapshot.semantic_mode != BINARY64_SEMANTIC_MODE):
        return None
    nodes = snapshot.plan.node_map()
    group = row_source(nodes, snapshot.plan.root)
    if (not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all
            or len(group.aggregates) != 1 or not group.uses_floating_schedule):
        return None
    direct = group
    if isinstance(nodes[group.input], Aggregate):
        direct = private_distinct_input(group, analyze_validated(side))
        if direct is group:
            return None
        side = _replace_private_group(side, group, direct)
    trait, = direct.aggregates
    if (not trait.distinct or trait.unwrap or not total_scan(row_source(nodes, direct.input))
            or any(not is_exact_group_type(side.schemas[direct.input][key].type) for key in direct.keys)):
        return None
    inputs = direct_scan_group(direct, snapshot, nodes, bound)
    if inputs is None or trait.function in {"avg", "stddev_samp"} and inputs.rows >= 1 << 64:
        return None
    return _Visit(side, trait.function, direct is not group)


def private_distinct_visits(left: ValidatedPlan, right: ValidatedPlan, bound: RowBound) -> Step | None:
    """Match complete operation traces for a private DISTINCT expansion.

    The first occurrences in one visit select the inner group's representatives.
    Remove masked duplicates and prune their empty leaves from the common tree.
    Conversely visit the representatives first, append the duplicates and graft
    the masked leaves back. Each retained operation sees the same payloads in
    the same order, jointly for all groups. No other trait shares this visit.
    """
    try:
        a, b = (_private_visit(s, bound) for s in (left, right))
    except (AnalysisError, SnapshotError):
        return None
    if a is None or b is None or a.expanded == b.expanded:
        return None
    match = projection_match(a.plan, b.plan, require_layout_change=False, preserve_traits=True)
    if match is None or match.observation != "bag":
        return None
    return step("private_distinct_visit", (match.check,), function=a.function,
                expanded="before" if a.expanded else "after")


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
        direct = private_distinct_input(group, analyze_validated(side))
        if direct is group:
            return None
        side = _replace_private_group(side, group, direct)
        group = direct
        nodes = side.snapshot.plan.node_map()
    if not _selector_payloads_total(side):
        return None
    inputs = direct_scan_group(group, side.snapshot, nodes, bound)
    schema = side.schemas[group.input]
    if inputs is None or any(not is_exact_group_type(schema[key].type) for key in group.keys):
        return None

    unstable = set()
    has_reduction = False
    for t in group.aggregates:
        if t.unwrap:
            return None
        if t.function == "count" or t.function in {"sum", "min", "max"} and t.output_type in INTEGER_TYPES:
            continue
        # A Welford state is only supported for the single, unsplit
        # DISTINCT expansion. No claim about merging partial states.
        deviation = t.function == "stddev_samp" and t.distinct and len(group.aggregates) == 1
        integer_mean = integral_average_input(t, allow_distinct=True)
        if not integer_mean and (schema[t.input].type != DOUBLE or not (t.floating_reduction or deviation)):
            return None
        has_reduction = True
        # A wrapped count can change AVG presence. Do not silently use
        # the existence of a non-NULL input as a presence certificate.
        if (integer_mean or t.binary64_average or deviation) and inputs.rows >= 1 << 64:
            return None
        if not inputs.stable(t):
            unstable.add(t.output)
    if not has_reduction:
        return None
    return DoubleGroup(side, group, inputs, tuple(reversed(consumers)), frozenset(unstable))


def match_double_groups(left: ValidatedPlan, right: ValidatedPlan,
                        bound: RowBound) -> tuple[DoubleGroup, DoubleGroup] | None:
    """Check every argument, key, predicate, trait and consumer by input port."""
    for side in (left, right):
        if side.snapshot.semantic_mode != BINARY64_SEMANTIC_MODE:
            return None
    # Integral AVG also has a Double state, but it does not use the raw
    # Double visitation model. Only splits need a new match in that case.
    if not any(n.phase == "final" or n.uses_floating_schedule
               for s in (left, right) for n in s.snapshot.plan.nodes if isinstance(n, Aggregate)):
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
