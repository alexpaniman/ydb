"""Construct Initial input examples that expose arithmetic order dependence.

These helpers may explain a failed stability premise. They have no authority
to report a plan counterexample or to admit a proof.
"""

from .bounds import TableRowBounds, table_rows
from .integral_average import group_profile, integral_average_input
from .integral_variance import deviation_profile, sequential_sample_deviation
from .ir import Aggregate, Project, Scan
from .types import INTEGER_TYPES, STRING_TYPES, integer_bounds


# At 2**53, adding 5 then 1 rounds both additions down to the
# same even significand. Adding 1 + 5 first preserves all six units.
DISTINCT_VALUES = (1, 5, 1 << 53)

# Two different visit orders on the same bag. The second example can
# arise from a two-by-two join with just two distinct input values.
DEVIATION_ORDERS = (
    ((1, 2, 4), (2, 4, 1)),
    ((7, 7, 9, 9), (9, 9, 7, 7)),
)


def deviation_reductions(source_type, orders):
    """Confirm both the multiset and two distinct native sequential results."""
    first, second = orders
    if sorted(first) != sorted(second):
        return None
    profile = deviation_profile(source_type, [(x, 1) for x in first])
    if profile["admitted"]:
        return None
    results = [sequential_sample_deviation(order) for order in orders]
    if results[0] == results[1]:
        return None
    return [{"values": list(order), "result": result, "result_hex": result.hex()}
            for order, result in zip(orders, results, strict=True)]


def average_block_size(source_type):
    low, high = integer_bounds(source_type)
    return (1 << 53) // max(-low, high - 1)


def _scan_average(snapshot):
    """Resolve the actual leaves of one AVG, through aliases on a full read."""
    if snapshot.plan.subplans or len(snapshot.tables) != 1 or snapshot.tables[0].derived_from:
        return None
    nodes = snapshot.plan.node_map()
    targets = [(g, t) for g in nodes.values() if isinstance(g, Aggregate) and g.phase in {"undefined", "intermediate"}
               for t in g.aggregates if integral_average_input(t)]
    if len(targets) != 1:
        return None
    group, trait = targets[0]
    return _source(snapshot, group, trait.input, trait.state.source_type)


def _source(snapshot, group, argument, source_type):
    """Trace grouping keys and an argument through aliases on one full scan."""
    nodes = snapshot.plan.node_map()
    fields = (*group.keys, argument)
    node = nodes[group.input]
    while isinstance(node, Project):
        if node.logical_window or any(c.expression.kind not in {"column", "void"} or c.error_on_null
                                      or c.require_total or c.require_at_most_one is not None for c in node.columns):
            return None
        aliases = {c.output: c.expression.column for c in node.columns}
        fields = tuple(aliases[f] for f in fields)
        if None in fields:
            return None
        node = nodes[node.input]
    if not isinstance(node, Scan) or node.predicate is not None or node.pushed_limit is not None:
        return None
    columns = {c.output: c.source for c in node.columns}
    keys = tuple(sorted({columns[k] for k in fields[:-1]}))
    argument = columns[fields[-1]]
    if argument in keys:
        return None
    return snapshot.tables[0], keys, argument, source_type


def _constant_group(table, keys, argument, rows, *, distinct_values=False):
    """Use one independent integer sequence per unique key, reusing it where possible."""
    constants = {}
    for column in table.columns:
        if column.name == argument:
            continue
        if column.type in INTEGER_TYPES or column.type in {"Date", "Datetime", "Timestamp"}:
            constants[column.name] = 0
        elif column.type in STRING_TYPES:
            constants[column.name] = ""
        elif column.type == "Bool":
            constants[column.name] = False
        elif column.nullable:
            constants[column.name] = None
        else:
            return None
    sequences = []
    columns = table.column_map()
    for key in table.unique_keys:
        if distinct_values and argument in key.columns:
            continue
        if any(c in key.columns for c in sequences):
            continue
        for name in key.columns:
            domain = integer_bounds(columns[name].type)
            if name not in keys and name != argument and domain and rows <= domain[1]:
                sequences.append(name)
                del constants[name]
                break
        else:
            return None
    return {"table": table.name, "rows": rows, "constants": constants, "zero_based_row_number": sequences}


def compact_scan_example(before, bound, *, matching=None):
    """Describe two reductions of one legal input group of an unfiltered AVG."""
    # No extra promises about column ranges, multiplicities or dependencies
    # may invalidate the generated rows.
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    if limits != TableRowBounds(limits.default, limits.caps):
        return None
    source = _scan_average(before)
    if source is None or matching is not None and source != _scan_average(matching):
        return None
    table, keys, argument, source_type = source
    block = average_block_size(source_type)
    if not block or block + 2 > table_rows(bound, table):
        return None
    recipe = _constant_group(table, keys, argument, block + 2)
    if recipe is None:
        return None
    # For a group of block+1 leaves, every proper subtotal fits in 53
    # bits of precision. Try two more leaves after the exact block.
    low, high = integer_bounds(source_type)
    runs = [[low, block], [low + 1, 2]] if low else [[high - 1, block], [high - 3, 2]]
    reductions = group_profile(source_type, runs, compare_reductions=True)["reductions"]
    if not reductions["different_means"]:
        return None
    return {**recipe, "keys": list(keys), "argument": argument, "source_type": source_type,
            "counts": runs, "reductions": reductions["examples"]}


def _three_values(function, source_type):
    """Require both an unstable profile and two actual reductions of the same bag."""
    if function == "avg":
        if integer_bounds(source_type)[1] <= max(DISTINCT_VALUES):
            return None
        runs = [(x, 1) for x in DISTINCT_VALUES]
        profile = group_profile(source_type, runs, compare_reductions=True)
        if profile["admitted"] or not profile["reductions"]["different_means"]:
            return None
        orders = DISTINCT_VALUES, DISTINCT_VALUES[::-1]
        by_order = {r["order"]: r["mean"] for r in profile["reductions"]["examples"]}
        results = by_order["ascending_magnitude"], by_order["descending_magnitude"]
    elif function == "stddev_samp":
        return deviation_reductions(source_type, ((0, 1, 3), (1, 3, 0)))
    else:
        return None
    if results[0] == results[1]:
        return None
    return [{"values": list(order), "result": result, "result_hex": result.hex()}
            for order, result in zip(orders, results, strict=True)]


def initial_rounding_example(snapshot, terms, limits):
    """Supply three legal rows for one arithmetic premise on an unfiltered Initial scan."""
    if (snapshot.plan.subplans or len(snapshot.tables) != 1 or snapshot.tables[0].derived_from
            or limits != TableRowBounds(limits.default, limits.caps)
            or table_rows(limits, snapshot.tables[0]) < 3):
        return None
    nodes = snapshot.plan.node_map()
    for term in terms:
        source = _source(snapshot, nodes[term["node"]], term["argument"], term["type"])
        if source is None:
            continue
        table, keys, argument, source_type = source
        orders = _three_values(term["function"], source_type)
        if orders is None:
            continue
        # All three values are different even before conversion. They
        # survive DISTINCT and satisfy every key containing the argument.
        recipe = _constant_group(table, keys, argument, 3, distinct_values=True)
        if recipe is None:
            continue
        rows = [
            {**recipe["constants"], **dict.fromkeys(recipe["zero_based_row_number"], i), argument: value}
            for i, value in enumerate(orders[0]["values"])
        ]
        return {"scope": "initial_group_arithmetic", "node": term["node"], "function": term["function"],
                "distinct": term.get("distinct", False), "table": table.name, "keys": list(keys),
                "argument": argument, "source_type": source_type, "rows": rows, "reductions": orders}
    return None
