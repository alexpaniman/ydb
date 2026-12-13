"""Identify aggregate inputs for proofs, conditional reports and rounding examples.

The same grouping keys and argument may feed both AVG(x) and AVG(DISTINCT x).
A condition on the histogram of one gives no guarantee about the other.
"""

from dataclasses import replace

from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import Aggregate, AggregateTrait, Snapshot
from .types import INTEGER_TYPES


def fold_argument_deduplication(node: Aggregate, nodes, *, recheck_average=False) -> Aggregate:
    """Recognize a single reduction over exactly (group keys, argument).

    The inner group emits one representative per value, including NULL.
    Each admitted reduction ignores that NULL but retains the enclosing
    group. SUM uses the same fixed-width addition on both sides.
    """
    if node.distinct_all or len(node.aggregates) != 1:
        return node
    trait, = node.aggregates
    if trait.distinct or trait.unwrap:
        return node
    if trait.function == "avg":
        # A completed AVG may change visitation order when deduplication
        # moves. Only fold it for a proof that rechecks arithmetic stability
        # on the full pre-deduplication bag, without assuming scan order.
        if (node.phase != "intermediate" and not (recheck_average and node.phase == "undefined")
                or trait.state is None
                or trait.state.kind not in {"decimal", "integral_double_v1"}):
            return node
    elif trait.state is not None:
        return node
    elif trait.function != "count" and (
        trait.function not in {"sum", "min", "max"} or trait.output_type not in INTEGER_TYPES
    ):
        return node
    inner = nodes[node.input]
    if (isinstance(inner, Aggregate) and inner.phase == "undefined" and not inner.distinct_all
            and not inner.aggregates and set(inner.keys) == set(node.keys) | {trait.input}):
        return replace(node, input=inner.input, aggregates=(replace(trait, distinct=True),))
    return node


def moment_kind(trait: AggregateTrait, include_deviation: bool) -> tuple[str, str, bool] | None:
    """Identify the arithmetic and multiplicity required on one input field."""
    if integral_average_input(trait, allow_distinct=True) or include_deviation and integral_deviation_input(trait):
        return trait.state.source_type, trait.function, trait.distinct
    return None


def moment_requirements(snapshot: Snapshot, include_deviation: bool, *, include_partial=False) -> list[dict]:
    """Report each premise on the original input, before any split-arm deduplication."""
    nodes = snapshot.plan.node_map()
    inputs = []
    for group in snapshot.plan.nodes:
        if not isinstance(group, Aggregate):
            continue
        if include_partial and group.phase == "intermediate":
            group = fold_argument_deduplication(group, nodes)
        elif group.phase != "undefined":
            continue
        lanes = {(t.input, kind) for t in group.aggregates if (kind := moment_kind(t, include_deviation)) is not None}
        for arg, (source_type, function, distinct) in sorted(lanes):
            entry = {"node": group.id, "input": group.input, "keys": list(group.keys), "argument": arg, "type": source_type}
            if distinct:
                entry["distinct"] = True
            if include_deviation:
                entry["function"] = function
            inputs.append(entry)
    return inputs
