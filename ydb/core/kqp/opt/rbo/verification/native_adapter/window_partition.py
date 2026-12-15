"""Recognize two implementations of one reduction per input partition.

No join is treated as row preserving until both key coverage and row-origin
checks succeed. Function-specific numerical bounds are checked separately at
comparison time, when the requested table bounds are known.
"""

from rbo_verifier.ir import NativePartitionStep
from rbo_verifier.types import INTEGER_TYPES, is_decimal_type, sum_result_type

from .archive import require


def _stored_integer(term):
    return term[0] == "stored" and term[2][0] in INTEGER_TYPES


def _identifies_row(table, terms):
    """A tie must identify at most one stored occurrence, including NULLs."""
    names = {t[1] for t in terms if _stored_integer(t)}
    columns = table.column_map()
    return any(all(c in names and (not key.nulls_distinct or not columns[c].nullable)
                   for c in key.columns) for key in table.unique_keys)


def check_count_order(steps, tables):
    """A pre-stage join assignment may change the order of its output.

    The checked join below returns one partner per row. Prove that each
    subsequent frame counts the same occurrences in any visitation order.
    """
    def count_input(arg):
        return arg == ("void",) or _stored_integer(arg)

    scan, group, *windows, sort = steps
    require(scan[0] == "scan" and isinstance(group, NativePartitionStep)
            and group.window is None and group.partition and all(map(_stored_integer, group.partition))
            and all(name == "count" and count_input(arg) for name, arg, _ in group.calls),
            "expected one grouped count joined to its scan")
    table = tables[scan[1]]
    require(table.derived_from is None and _identifies_row(table, (k[0] for k in sort[1])),
            "join assignment requires a unique result order")
    for step in windows:
        require(isinstance(step, tuple) and step[0] == "window", "expected a count window")
        _, frame, partition, order, calls = step
        keys = partition + tuple(k[0] for k in order)
        require(all(map(_stored_integer, keys)) and all(
            kind == "Aggregate" and name == "count" and count_input(args[0]) for kind, name, args, _ in calls),
            "expected integer keys and count windows")
        # RANGE includes or excludes whole peer groups. ROWS can split a
        # tie, so its order within each partition must be unique.
        mode = dict(frame)["type"]
        require((mode == "Range" and len(order) == 1) or (mode == "Rows" and _identifies_row(table, keys)),
                "count frame may depend on the join's visitation order")


def result_type(name, source):
    """Output on a nonempty partition, before global aggregate widening."""
    dtype, nullable = source
    if name == "count":
        return "Uint64", False
    if name == "sum" and dtype == "Interval":
        return "Interval", True
    require(name in {"min", "max", "sum", "avg"}, "unsupported window aggregate")
    require(dtype in INTEGER_TYPES or is_decimal_type(dtype), "unsupported window argument")
    if name == "avg" and dtype in INTEGER_TYPES:
        dtype = "Double"
    elif name == "sum":
        dtype = sum_result_type(dtype)
    return dtype, nullable


def _repeatable(steps):
    # The grouped side may read an independent copy. Never identify two
    # copies of an order-sensitive window, rounded AVG or partial SUM.
    for step in steps:
        if isinstance(step, NativePartitionStep):
            if any(name != "count" and (name == "avg" or dtype not in INTEGER_TYPES)
                   for name, _, (dtype, _) in step.calls):
                return False
        elif step[0] not in {"scan", "filter", "aggregate"}:
            return False
    return True


def whole_window(node, source, values, steps, order):
    """Split only a whole frame. Ranking calls, if any, stay in the window."""
    frame = dict(node["frame"])
    if (frame["type"] not in {"Rows", "Range"} or frame["begin"] != "UnboundedPreceding"
            or frame["end"] != "UnboundedFollowing" or not _repeatable(steps)):
        return None
    if any(source[k][0] not in INTEGER_TYPES for k in node["partition"]):
        return None
    if any(kind == "Native" and name not in {"rank", "denserank"} for kind, name, _, _ in node["functions"].values()):
        return None  # ROW_NUMBER can correlate peer choices with the reduction.
    calls = {}
    for out, (kind, name, args, _) in node["functions"].items():
        if kind == "Aggregate":
            arg, = args
            calls[out] = name, values[arg], source[arg]
    if not calls:
        return None
    partition = tuple(values[k] for k in node["partition"])
    kinds = tuple(kind for kind, _, _, _ in node["functions"].values())
    step = NativePartitionStep(partition, tuple(calls.values()), (node["frame"], order, kinds))
    return step, {out: ("output", len(steps) + 1, i) for i, out in enumerate(calls)}


def _pruned_scalars(steps, group_steps):
    """Keep row correspondence through an unused scalar aggregate.

    Both its original cross product and a product with EmptySource
    contribute exactly one partner, even for an empty aggregate input.
    Only repeatable, total reductions can disappear here. An input
    reference to a discarded value cannot resolve on the pruned side.
    """
    require(len(steps) == len(group_steps) and _repeatable(steps), "non-repeatable partition input")
    pruned = []
    for i, (left, right) in enumerate(zip(steps, group_steps)):
        if left == right:
            continue
        require(right == ("unit_product",) and isinstance(left, NativePartitionStep)
                and left.window is None and not left.partition, "grouping and rows have different inputs")
        pruned.append(i)
    return tuple(pruned)


def joined_partition(reader, join, pipelines):
    """Recognize rows joined back to their own complete grouping."""
    group = reader.nodes[join["right"]]
    require(join["predicate"] == {"kind": "literal", "type": "Bool", "value": True}
            and not reader.archive.operators[join["id"]]["fields"]["predicates"], "unexpected join predicate")
    steps, left = pipelines[join["left"]]
    if group["op"] == "empty_source":
        require(join["kind"] == "cross" and not join["keys"] and not reader.schemas[join["right"]]
                and reader.schemas[join["id"]] == reader.schemas[join["left"]], "expected a unit product")
        return (*steps, ("unit_product",)), left
    require(group["op"] == "aggregate" and group["phase"] == "undefined" and not group["distinct_all"],
            "expected complete aggregation on the right")
    group_steps, right = pipelines[group["input"]]
    pruned = _pruned_scalars(steps, group_steps)
    left_schema = reader.schemas[join["left"]]
    source = reader.schemas[group["input"]]
    result = reader.schemas[join["right"]]
    keys = group["keys"]
    require(len(keys) == len(set(keys)) == len(join["keys"]), "partition key coverage mismatch")
    require(join["kind"] == ("inner" if keys else "cross"), "incorrect partition join kind")
    outputs = {}
    for pair, key in zip(join["keys"], keys):
        dtype, nullable = source[key]
        require(dtype in INTEGER_TYPES and source[key] == result[key] == left_schema[pair["left"]],
                "partition join key types differ")
        require(pair["right"] == key and left[pair["left"]] == right[key], "partition join keys differ")
        require(type(pair["equal_nulls"]) is bool and (pair["equal_nulls"] or not nullable),
                "partition join must retain NULL groups")
        outputs[key] = right[key]
    partition = tuple(outputs.values())
    calls = []
    for trait in group["aggregates"]:
        name, arg, out = trait["function"], trait["input"], trait["output"]
        require(trait["distinct"] is False and trait["unwrap"] is False and out not in outputs,
                "unexpected reduction modifiers or output")
        dtype, nullable = result_type(name, source[arg])
        # A scalar reduction has an empty-input case. A cross join can
        # observe that value only if at least one source row exists.
        widened = not keys and name != "count" and not nullable
        require(result[out] == (dtype, nullable or widened), "partition result type mismatch")
        value = ("output", len(steps) + 1, len(calls))
        outputs[out] = ("present", value) if widened else value
        calls.append((name, right[arg], source[arg]))
    require(calls and outputs.keys() == result.keys() and left.keys().isdisjoint(outputs),
            "partition outputs must be fresh and complete")
    require(reader.schemas[join["id"]] == left_schema | result, "unexpected partition join schema")
    return (*steps, NativePartitionStep(partition, tuple(calls), None, pruned)), left | outputs
