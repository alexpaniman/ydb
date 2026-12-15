"""Identify aggregate inputs for proofs, conditional reports and rounding examples.

The same grouping keys and argument may feed both AVG(x) and AVG(DISTINCT x).
A condition on the histogram of one gives no guarantee about the other.
"""

from dataclasses import replace

from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import Aggregate, AggregateTrait, Filter, Project, Scan, Snapshot
from .keys import scan_unique_key
from .types import INTEGER_TYPES


def _contains_scan_key(source, columns, nodes, catalog):
    """Follow only direct aliases through operators that cannot add copies."""
    while isinstance(source, (Filter, Project)):
        if isinstance(source, Project):
            columns = {c.expression.column for c in source.columns
                       if c.output in columns and c.expression.kind == "column" and not c.error_on_null}
        source = nodes[source.input]
    if not isinstance(source, Scan):
        return False
    key = scan_unique_key(source, catalog[source.table])
    return key is not None and key <= columns


def fold_argument_deduplication(node: Aggregate, nodes, *, recheck_average=False, recheck_deviation=False,
                                catalog=None) -> Aggregate:
    """Recognize a single reduction over distinct (group keys, argument).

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
    elif integral_deviation_input(trait):
        # A key-only group can change the order of the surviving integers.
        # Only the logical bag proof rechecks Welford stability after this fold.
        if not recheck_deviation or node.phase != "undefined":
            return node
    elif trait.state is not None:
        return node
    elif trait.function != "count" and (
        trait.function not in {"sum", "min", "max"} or trait.output_type not in INTEGER_TYPES
    ):
        return node
    inner = nodes[node.input]
    if (not isinstance(inner, Aggregate) or inner.phase != "undefined" or inner.distinct_all
            or inner.aggregates):
        return node
    required = set(node.keys) | {trait.input}
    # GROUPING SETS can drop keys *after* deduplication. Extra keys can
    # split one value into multiple rows unless the retained tuple already
    # identifies a single row. Never use uniqueness of the wider tuple.
    if (required == set(inner.keys)
            or (trait.function == "count" and catalog is not None and required < set(inner.keys)
                and _contains_scan_key(nodes[inner.input], required, nodes, catalog))):
        return replace(node, input=inner.input, aggregates=(replace(trait, distinct=True),))
    return node


def moment_kind(trait: AggregateTrait, include_deviation: bool) -> tuple[str, str, bool] | None:
    """Identify the arithmetic and multiplicity required on one input field."""
    if (integral_average_input(trait, allow_distinct=True)
            or include_deviation and integral_deviation_input(trait, allow_distinct=True)):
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
        elif (include_deviation and snapshot.stage_graph is None and len(group.aggregates) == 1
              and integral_deviation_input(group.aggregates[0])):
            # Report the pre-group input and require one copy of each raw
            # integer. The CSV and SMT checks can then read the same rows
            # in either direction of the DISTINCT expansion.
            group = fold_argument_deduplication(group, nodes, recheck_deviation=True)
        lanes = {(t.input, kind) for t in group.aggregates if (kind := moment_kind(t, include_deviation)) is not None}
        for arg, (source_type, function, distinct) in sorted(lanes):
            entry = {"node": group.id, "input": group.input, "keys": list(group.keys), "argument": arg, "type": source_type}
            if distinct:
                entry["distinct"] = True
            if include_deviation:
                entry["function"] = function
            inputs.append(entry)
    return inputs
