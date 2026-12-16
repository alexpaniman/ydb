"""Compare a logical GROUP BY whose aggregates read only its keys or COUNT(*).

Equal key bags need not have the same interleaving. With multiple groups
require independent arithmetic stability. With one group the entire stream
of consumed tuples is identical, so each flush and merge can be replayed.
"""

from dataclasses import replace

from .analysis import AnalysisError, ValidatedPlan
from .integral_average import integral_average_input
from .ir import Aggregate, BINARY64_SEMANTIC_MODE, ExistsSubplan, Filter, InSubplan, Project, SnapshotError
from .logical_congruence import moment_summary, proven_observation
from .subquery_congruence import correlated_bag_observation
from .subquery_rules import copy_column, copy_origins, is_key_only_group
from .types import BOOL, DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, VOID


_EXACT_KEYS = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {BOOL}


def _key_group(side):
    snapshot = side.snapshot
    plan = snapshot.plan
    if (snapshot.stage_graph is not None or snapshot.semantic_mode != BINARY64_SEMANTIC_MODE
            or not any(isinstance(n, Aggregate) and any(integral_average_input(t) for t in n.aggregates)
                       for n in plan.nodes)):
        return None
    nodes = plan.node_map()
    if any(not isinstance(s, (ExistsSubplan, InSubplan)) or any(not isinstance(nodes[c], Filter) for c in s.consumers)
           for s in plan.subplans):
        return None
    root, origins = copy_origins(nodes[plan.root], nodes, side.schemas)
    group = nodes[root]
    if (not isinstance(group, Aggregate) or group.phase != "undefined" or not group.keys or group.distinct_all
            or any(isinstance(n, Aggregate) and n is not group and not is_key_only_group(n) for n in plan.nodes)):
        return None

    schema = side.schemas[group.input]
    # Group equality must imply identical argument bits, including NULLs.
    # In particular, do not identify the two floating zero signs.
    types = tuple(schema[k].value_type for k in group.keys)
    if any(schema[k].type not in _EXACT_KEYS for k in group.keys):
        return None
    fields = {k: i for i, k in enumerate(group.keys)}
    outputs = dict(fields)
    averages = []
    for t in group.aggregates:
        if t.distinct or t.unwrap:
            return None
        unit = t.function == "count" and schema[t.input].type == VOID and not schema[t.input].nullable
        if t.input not in fields and not unit:
            return None
        lane = (replace(t, input="", output=""), fields.get(t.input))
        if integral_average_input(t):
            averages.append(lane)
        elif t.state is not None or t.function not in ("min", "max", "count", "sum") or (
                t.function == "sum" and t.output_type not in INTEGER_TYPES):
            return None
        outputs[t.output] = lane
    # Allow aliases and deduplication of deterministic lanes. Preserve the
    # entire ordered tuple of rounded lanes and every visible output use.
    signature = types, tuple(averages), tuple(outputs[origins[name]] for name in plan.output)
    return group, signature


def _key_bag(side, group):
    """Keep the original producer and all its predicates. Drop no occurrences."""
    plan = side.snapshot.plan
    nodes = plan.node_map()
    current = plan.root
    while current != group.id:
        current = nodes.pop(current).input
    nodes[group.id] = Project(group.id, group.input, tuple(copy_column(k, k) for k in group.keys), False)
    plan = replace(plan, nodes=tuple(nodes.values()), root=group.id, output=group.keys)
    return ValidatedPlan(replace(side.snapshot, plan=plan, unordered_result=True))


def matching_key_averages(left, right, bound):
    """Prove the complete output bag, never stability of an isolated AVG."""
    if left.output_schema != right.output_schema or left.snapshot.tables != right.snapshot.tables:
        return False
    first, second = _key_group(left), _key_group(right)
    if first is None or second is None or first[1] != second[1]:
        return False
    # Key bag equality transfers the multiplicities and argument values.
    # It suffices to establish the arithmetic bounds on one original side.
    pairs = ((left, first[0]), (right, second[0]))
    if not any((facts := moment_summary(side, group, bound)) is not None
               and facts.maximum < 1 << 64 and facts.stable_with_multiple_groups for side, group in pairs):
        return False
    try:
        a, b = (_key_bag(side, group) for side, group in pairs)
        if proven_observation(a.snapshot, b.snapshot, before_evaluation=True, row_bound=bound,
                              schemas=(a.schemas, b.schemas), preserve_scan_order=False) == "bag":
            return True
        return any(correlated_bag_observation(x, y, bound) == "bag" for x, y in ((a, b), (b, a)))
    except (AnalysisError, SnapshotError, RecursionError):
        return False
