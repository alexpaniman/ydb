"""Identify aggregate inputs for proofs, conditional reports and rounding examples.

The same grouping keys and argument may feed both AVG(x) and AVG(DISTINCT x).
A condition on the histogram of one gives no guarantee about the other.
"""

from dataclasses import replace

from . import floating, smt
from .aggregate_stability import bounded_average_sums
from .bounds import rows_with_fixed_columns
from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import Aggregate, AggregateTrait, Filter, Project, Scan, Snapshot
from .keys import scan_unique_key
from .types import DOUBLE, INTEGER_TYPES, integer_bounds, is_exact_group_type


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


def fold_argument_deduplication(node: Aggregate, nodes, *, recheck_average=False, recheck_deviation=False, split_double=False,
                                catalog=None) -> Aggregate:
    """Recognize a single reduction over distinct (group keys, argument).

    The inner group emits one representative per value, including NULL.
    Each admitted reduction ignores that NULL but retains the enclosing
    group. A floating reduction still needs a separate stability check.
    """
    if node.distinct_all or len(node.aggregates) != 1:
        return node
    trait, = node.aggregates
    if trait.distinct or trait.unwrap:
        return node
    if trait.binary64_reduction:
        # This exposes the input set only. The split proof checks every
        # lane for stability before comparing the reconstructed operators.
        if not split_double or node.phase != "intermediate":
            return node
    elif trait.function == "avg":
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


def _double_comparisons(source, name, nodes):
    """Yield required comparisons on this value, following only transparent aliases."""
    converse = {"eq": "eq", "gt": "lt", "lt": "gt", "gte": "lte", "lte": "gte"}
    while isinstance(source, (Filter, Project)):
        if isinstance(source, Project):
            aliases = {c.output: c.expression.column for c in source.columns if c.expression.kind == "column"}
            if name not in aliases:
                return
            name = aliases[name]
        else:
            pending = [source.predicate]
            while pending:
                predicate = pending.pop()
                op = predicate.kind
                if op == "and":
                    pending.extend(predicate.args)
                    continue
                if op not in converse or predicate.null_safe:
                    continue
                column, literal = predicate.args
                if column.kind == "literal":
                    column, literal, op = literal, column, converse[op]
                if (column.kind != "column" or column.column != name or literal.kind != "literal"
                        or literal.result_type != DOUBLE or type(literal.value) is not int):
                    continue
                yield op, floating.literal_bits(literal.value)
        source = nodes[source.input]


def stable_double_reduction(source, trait, nodes, *, distinct, max_rows=None):
    """Prove that representative and ordering choices preserve this binary64 result."""
    if trait.function == "count" or max_rows is not None and max_rows <= 1:
        return True
    if integral_average_input(trait, allow_distinct=True):
        if max_rows is None or max_rows >= 1 << 64:
            return False
        # DISTINCT groups the original integers before their conversion
        # to Double. Each representable integer can contribute at most once.
        low, high = integer_bounds(trait.state.source_type)
        return bounded_average_sums(low, high - 1, max_rows, 1 if distinct else max_rows)
    for op, value in _double_comparisons(source, trait.input, nodes):
        # All these comparisons reject NULL and NaN. A nonzero
        # equality fixes one bit pattern. DISTINCT leaves at most one
        # member. Two ordinary copies have a single possible sum x+x.
        positive = floating.less(floating.ZERO, value) == smt.TRUE
        negative = floating.less(value, floating.ZERO) == smt.TRUE
        extrema = trait.function in {"min", "max"}
        if (op == "eq" and (positive or negative)
                and (distinct or extrema or max_rows is not None and max_rows <= 2)):
            return True
        # MIN and MAX can also consume many nonzero numbers. All
        # copies of the extreme then have exactly the same bits.
        if extrema:
            zero = floating.equal(value, floating.ZERO) == smt.TRUE
            if ((op in {"gt", "gte"} and positive) or (op in {"lt", "lte"} and negative)
                    or (op in {"gt", "lt"} and zero)):
                return True
    return False


def direct_group_columns(group, nodes):
    """Stored fields fixed by a logical group through transparent aliases."""
    fixed = set(group.keys)
    source = nodes[group.input]
    while isinstance(source, (Filter, Project)):
        if isinstance(source, Project):
            if source.logical_window:
                return None
            fixed = {c.expression.column for c in source.columns
                     if c.output in fixed and c.expression.kind == "column"}
        source = nodes[source.input]
    if not isinstance(source, Scan):
        return None
    return source.table, {c.source for c in source.columns if c.output in fixed}


def direct_scan_group_bound(group, snapshot, nodes, bound):
    """Only direct scans and non-expanding filter/project paths qualify."""
    location = direct_group_columns(group, nodes)
    if location is None:
        return None
    table, columns = location
    return rows_with_fixed_columns(bound, snapshot.table_map()[table], columns)


def double_distinct_input(node: Aggregate, context) -> Aggregate:
    """Expose the input classes. Callers must justify all representative and order choices."""
    if (node.phase != "undefined" or node.distinct_all or len(node.aggregates) != 1
            or context.parents[node.input] != {node.id} or context.snapshot.plan.subplans):
        return node
    trait, = node.aggregates
    inner = context.nodes[node.input]
    if (trait.distinct or trait.unwrap or trait.function not in {"count", "min", "max", "sum", "avg", "stddev_samp"}
            or not isinstance(inner, Aggregate) or inner.phase != "undefined" or inner.distinct_all or inner.aggregates
            or set(inner.keys) != set(node.keys) | {trait.input}):
        return node
    schema = context.schemas[inner.id]
    if schema[trait.input].type != DOUBLE or any(not is_exact_group_type(schema[k].type) for k in node.keys):
        return node
    return replace(node, input=inner.input, aggregates=(replace(trait, distinct=True),))


def fold_double_deduplication(node: Aggregate, context) -> Aggregate:
    """Fold a private key-only group only when its chosen payload and order are immaterial."""
    direct = double_distinct_input(node, context)
    if direct is not node and stable_double_reduction(
            context.nodes[direct.input], direct.aggregates[0], context.nodes, distinct=True):
        return direct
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
