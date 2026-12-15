"""An occurrence-preserving proof for logical window pipelines.

On each stored row, retain the origin of each value used by a kernel or the
result. A pure projection can add or forget names without changing occurrences.
At each Window, couple the *entire* operation, including its peer choices,
errors and all outputs. Matching inputs permit replay in either direction.
Output tokens identify positions within that call, never independent functions.

This representation is private to the equality test. No token denotes a YQL
value and none can reach row evaluation, SMT, or witness construction.
"""

from rbo_verifier.ir import (
    BINARY64_SEMANTIC_MODE, Column, NativeWindowProgram, ResultObservation, parse_catalog, validate_catalog,
)
from rbo_verifier.types import INTEGER_TYPES, is_ordered_type

from .archive import array, keys, require, string
from .lower import Lowerer
from .relational import window_specification
from .scalars import DEFAULT_SCALAR_HANDLERS, Scalar
from .window_partition import check_count_order, joined_partition, result_type as reduction_type, whole_window


def _order(items, inputs):
    # Keep even the recorded NULL flag. The current native comparator
    # derives NULL placement from the direction, but no proof here needs it.
    return tuple((inputs[k["column"]], k["ascending"], k["nulls_first"]) for k in items)


def _scan_predicate(expr, inputs):
    """Keep the typed selection on stored occurrences, including SQL NULL tests."""
    kind = expr["kind"]
    if kind == "column":
        value = inputs[expr["column"]]
        require(value[0] == "stored", "window filter must read stored fields")
        return value
    if kind == "literal" and (expr["type"] in INTEGER_TYPES or expr["type"] == "Bool"):
        return kind, expr["type"], expr["value"]
    if kind in {"not", "exists"}:
        return kind, _scan_predicate(expr["arg"], inputs)
    if kind in {"and", "or"}:
        return kind, tuple(_scan_predicate(arg, inputs) for arg in expr["args"])
    require(kind in {"eq", "lt", "lte", "gt", "gte"}, "unsupported window filter")
    return (kind, expr.get("null_safe", False), _scan_predicate(expr["left"], inputs),
            _scan_predicate(expr["right"], inputs))


def _terminal_sort(order, count, offset=None):
    # Lowerer.count has already checked each closed Uint64 literal. A
    # positive prefix demands the sort input even when there are no rows.
    size = None if count is None else count["value"]
    require(size != 0, "window evaluation under LIMIT 0 is not guaranteed")
    return "sort", order, size, offset["value"] if offset else 0


def _can_be_empty(frame):
    # Mirror TWindowFrame::IsNeverEmpty. Offsets of zero still include
    # the current row on the corresponding side.
    return (frame["begin"] == "UnboundedFollowing"
            or frame["begin"] == "Following" and frame["begin_value"] > 0
            or frame["end"] == "UnboundedPreceding"
            or frame["end"] == "Preceding" and frame["end_value"] > 0)


def _kernel(item, source, result_type, frame):
    """Admit only captured signatures where the argument list is complete."""
    keys(item, {"output", "kind", "function", "arguments"})
    args = tuple(string(i) for i in array(item["arguments"]))
    name = item["function"]
    if item["kind"] == "Native":
        require(name in {"rank", "denserank", "rownumber"} and not args, "unsupported native window")
        expected = ("Uint64", False)
    else:
        require(item["kind"] == "Aggregate" and len(args) == 1, "unsupported window function")
        expected = reduction_type(name, source[args[0]])
        if name != "count" and _can_be_empty(frame):
            expected = expected[0], True
    require(expected == result_type, "window result annotation differs from signature")
    return args


def _absolute(name, args):
    # MiniKQL uses SafeNeg even on INT64_MIN. Match identical calls only,
    # including the signed argument. No algebraic sign rewrite is assumed.
    require(len(args) == 1 and args[0].type == "Int64", "unsupported window Abs")
    return Scalar({"kind": "abs", "arg": args[0].expression}, *args[0].signature)


def _expression(expr, inputs):
    kind = expr["kind"]
    if kind == "column":
        return inputs[expr["column"]]

    # Keep references to earlier projections atomic. Expanding a chain of
    # x = x + x into an expression tree would make comparison exponential.
    def operand(child):
        term = _expression(child, inputs)
        if child["kind"] == "column":
            require(term[0] in {"stored", "sum", "output", "literal"}, "nested arithmetic aliases")
        return term

    if kind == "abs":
        return ("abs", operand(expr["arg"]))
    if kind == "void":
        return ("void",)
    if kind == "literal" and expr["type"] in {"Interval", "Int64"}:
        return ("literal", expr["type"], expr["value"])
    require(kind in {"add", "sub", "mul", "div"} and expr["type"] == "Int64", "unsupported window map")
    return (kind, expr["nullable"], operand(expr["left"]), operand(expr["right"]))


def _project(node, inputs):
    outputs = {}
    for item in node["columns"]:
        value = _expression(item["expression"], inputs)
        if item.get("error_on_null"):
            keys(item, {"output", "expression", "error_on_null", "require_total"})
            require(item["require_total"] is True and value[0] == "present", "unproved window Unwrap")
            value = value[1]
        else:
            keys(item, {"output", "expression"})
        outputs[item["output"]] = value
    return outputs


def _aggregate(node, inputs, source, schema):
    require(node["phase"] == "undefined" and node["keys"] and not node["distinct_all"],
            "expected complete grouped aggregation")
    outputs = {key: inputs[key] for key in node["keys"]}
    require(len(outputs) == len(node["keys"]) and all(source[k][0] in INTEGER_TYPES and source[k] == schema[k]
            for k in outputs), "expected independent integer grouping keys")
    group = tuple(outputs.values())
    sums = {}
    for item in node["aggregates"]:
        keys(item, {"distinct", "function", "input", "output", "unwrap", "type", "nullable"})
        require(item["function"] == "sum" and item["type"] == "Int64" and not item["unwrap"]
                and not item["distinct"], "unsupported grouped aggregate")
        out = item["output"]
        require(out not in outputs and schema[out] == ("Int64", item["nullable"]), "invalid grouped sum output")
        require(source[item["input"]] == schema[out], "grouped sum must preserve Int64 optionality")
        # A nonempty group has just one wrapped integer sum for a given
        # input, including NULL when every occurrence is NULL.
        term = (inputs[item["input"]], schema[out])
        outputs[out] = ("sum", sums.setdefault(term, len(sums)))
    return ("aggregate", group, tuple(sums)), outputs


class _Reader(Lowerer):
    def __init__(self, archive):
        super().__init__(archive, {**DEFAULT_SCALAR_HANDLERS, "Abs": _absolute})

    def join(self, node, left, right):
        join = super().join(node, left, right)
        # A logical cross product has no preferred side. CBO can put
        # the single global aggregate on the left.
        if (join["kind"] == "cross" and self.nodes[join["left"]]["op"] in {"aggregate", "empty_source"}
                and self.nodes[join["right"]]["op"] not in {"aggregate", "empty_source"}):
            join["left"], join["right"] = join["right"], join["left"]
        return join

    def analytical(self, node, sources, schema):
        if node["kind"] != "Window":
            return super().analytical(node, sources, schema)
        self.roles(node, set())
        source, = sources
        frame, _, partition, functions = window_specification(node, source)
        require(source.items() <= schema.items(), "window changed a carried type")
        outputs = {}
        for item in functions:
            out = string(item["output"])
            require(out not in source and out not in outputs, "window needs fresh outputs")
            args = _kernel(item, source, schema[out], frame)
            if schema[out][0] == "Double":
                self.uses_binary64 = True
            outputs[out] = item["kind"], item["function"], args, schema[out]
        require(schema.keys() == source.keys() | outputs.keys(), "unexpected window outputs")
        return {"op": "window", "input": node["children"][0], "frame": tuple(sorted(frame.items())),
                "partition": partition, "functions": outputs}

    def checked_unwrap_type(self, dtype):
        return dtype == "Double" or super().checked_unwrap_type(dtype)

    def program(self):
        require("execution" not in self.raw and not self.raw["subplans"] and not self.raw.get("unordered_result"),
                "expected closed ordered query")
        kinds = {op["kind"] for op in self.archive.operators.values()}
        require(kinds <= {"Root", "Read", "Filter", "Map", "Window", "Aggregate", "Sort", "TopSort", "Limit",
                          "Replicate", "Join", "CBOTree", "EmptySource"},
                "unsupported window pipeline operator")
        self.prepare()
        require(not self.unstaged_filtered_reads, "unresolved scan in window pipeline")
        output = self.operator(self.raw["root"])
        require(self.unstaged_obligation is None, self.unstaged_obligation)
        require(all(dtype != "Void" for dtype, nullable in output.values()), "Void cannot be a result column")
        require(self.reachable == self.archive.operators.keys() == self.nodes.keys(), "incomplete window pipeline")
        pipelines = {}
        # The right input of a join is checked together with its consumer.
        # It cannot independently supply rows to any other operation.
        groups = {node["right"] for node in self.nodes.values() if node["op"] == "join"}
        for ident, node in self.nodes.items():
            if ident in groups:
                require(node["op"] in {"aggregate", "empty_source"}, "expected a grouped input")
                continue
            steps, values = self._step(node, pipelines)
            require(values.keys() == self.schemas[ident].keys(), "pipeline schema mismatch")
            pipelines[ident] = steps, values
        steps, values = pipelines[self.raw["root"]]
        require(("unit_product",) not in steps, "unit products must replace unused scalar reductions")
        require(isinstance(steps[-1], tuple) and steps[-1][0] == "sort", "missing terminal sort")
        interface = ResultObservation(parse_catalog(self.input_catalog()), tuple(Column(k, *t) for k, t in output.items()),
                                      True, {}, self.semantic_mode())
        tables = validate_catalog(interface.tables, binary64_mode=interface.semantic_mode == BINARY64_SEMANTIC_MODE)
        if self.unstaged_joins:
            require(len(self.unstaged_joins) == 1 and sum(n["op"] == "join" for n in self.nodes.values()) == 1,
                    "expected one join assignment")
            check_count_order(steps, tables)
        return NativeWindowProgram(interface, (*steps, ("result", tuple(values.items()))),
                                   assigned_count_join=bool(self.unstaged_joins))

    def _step(self, node, pipelines):
        op = node["op"]
        schema = self.schemas[node["id"]]
        if op == "scan":
            require(node.get("pushed_limit") is None and "predicate" not in node, "expected full scan")
            values = {c["output"]: ("stored", c["source"], schema[c["output"]]) for c in node["columns"]}
            return (("scan", node["table"], node.get("storage")),), values
        if op == "join":
            return joined_partition(self, node, pipelines)
        steps, values = pipelines[node["input"]]
        if op == "project":
            return steps, _project(node, values)
        last = steps[-1]
        if isinstance(last, tuple) and last[0] == "sort":
            require(op == "limit" and node["phase"] == "undefined" and last[2] is None,
                    "expected one terminal slice after sort")
            return (*steps[:-1], _terminal_sort(last[1], node["count"], node["offset"])), values
        if op == "filter":
            require(isinstance(last, tuple) and last[0] in {"scan", "filter"}, "expected filter before windows")
            return (*steps, ("filter", _scan_predicate(node["predicate"], values))), values
        require(op != "limit", "window prefix requires a terminal sort")
        source = self.schemas[node["input"]]
        if op == "aggregate":
            require(isinstance(last, tuple) and last[0] in {"scan", "filter"}, "expected one initial aggregate")
            step, outputs = _aggregate(node, values, source, schema)
            return (*steps, step), outputs
        native_order = self.archive.operators[node["id"]]["fields"]["order"]
        require(all(source[key["column"]][0] == "Double" or is_ordered_type(source[key["column"]][0])
                    for key in native_order), "unsupported ordering key")
        order = _order(native_order, values)
        if op == "window":
            return _window(node, source, values, steps, order)
        require(op == "sort" and node["phase"] == "undefined" and order, "expected one terminal sort")
        return (*steps, _terminal_sort(order, node["limit"])), values


def _window(node, source, inputs, steps, order):
    values = dict(inputs)
    reduction = whole_window(node, source, inputs, steps, order)
    if reduction is not None:
        step, outputs = reduction
        steps = (*steps, step)
        values.update(outputs)
    partition = tuple(inputs[k] for k in node["partition"])
    calls = {}
    for out, (kind, name, args, dtype) in node["functions"].items():
        if out not in values:
            calls[out] = kind, name, tuple(inputs[arg] for arg in args), dtype
    if calls:
        steps = (*steps, ("window", node["frame"], partition, order, tuple(calls.values())))
        for i, out in enumerate(calls):
            values[out] = ("output", len(steps), i)
    return steps, values


def read_program(archive):
    """Keep the original row decoder's diagnostic if this proof does not apply."""
    if not any(node["kind"] in {"Window", "Join"} for node in archive.operators.values()):
        return None
    try:
        return _Reader(archive).program()
    except (ValueError, KeyError, TypeError, RecursionError):
        return None
