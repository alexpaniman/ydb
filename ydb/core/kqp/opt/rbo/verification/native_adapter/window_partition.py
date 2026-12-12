"""Recognize two implementations of one reduction per input partition.

No join is treated as row preserving until both key coverage and row-origin
checks succeed. Function-specific numerical bounds are checked separately at
comparison time, when the requested table bounds are known.
"""

from rbo_verifier.ir import NativePartitionStep
from rbo_verifier.types import INTEGER_TYPES, is_decimal_type, sum_result_type

from .archive import require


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
        elif step[0] not in {"scan", "aggregate"}:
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


def joined_partition(reader, join, pipelines):
    """Recognize rows joined back to their own complete grouping."""
    group = reader.nodes[join["right"]]
    require(group["op"] == "aggregate" and group["phase"] == "undefined" and not group["distinct_all"],
            "expected complete aggregation on the right")
    require(join["predicate"] == {"kind": "literal", "type": "Bool", "value": True}
            and not reader.archive.operators[join["id"]]["fields"]["predicates"], "unexpected join predicate")
    steps, left = pipelines[join["left"]]
    group_steps, right = pipelines[group["input"]]
    require(steps == group_steps and _repeatable(steps), "grouping and rows need identical repeatable inputs")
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
    return (*steps, NativePartitionStep(partition, tuple(calls), None)), left | outputs
