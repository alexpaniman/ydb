"""An occurrence-preserving proof for unary logical window pipelines.

On each stored row, retain the origin of each value used by a kernel or the
result. A pure projection can add or forget names without changing occurrences.
At each Window, couple the *entire* operation, including its peer choices,
errors and all outputs. Matching inputs permit replay in either direction.
Output tokens identify positions within that call, never independent functions.

This representation is private to the equality test. No token denotes a YQL
value and none can reach row evaluation, SMT, or witness construction.
"""

from rbo_verifier.ir import Column, NativeWindowProgram, ResultObservation, parse_catalog
from rbo_verifier.types import INTEGER_TYPES, is_decimal_type, sum_result_type

from .archive import array, keys, require, string
from .lower import Lowerer
from .relational import window_specification
from .scalars import DEFAULT_SCALAR_HANDLERS, Scalar


def _order(items, inputs):
    # Keep even the recorded NULL flag. The current native comparator
    # derives NULL placement from the direction, but no proof here needs it.
    return tuple((inputs[k["column"]], k["ascending"], k["nulls_first"]) for k in items)


def _kernel(item, source, result_type):
    """Admit only captured signatures where the argument list is complete."""
    keys(item, {"output", "kind", "function", "arguments"})
    args = tuple(string(i) for i in array(item["arguments"]))
    name = item["function"]
    if item["kind"] == "Native":
        require(name in {"rank", "denserank", "rownumber"} and not args, "unsupported native window")
        expected = ("Uint64", False)
    else:
        require(item["kind"] == "Aggregate" and len(args) == 1, "unsupported window function")
        dtype, nullable = source[args[0]]
        if name == "count":
            expected = ("Uint64", False)
        elif name == "sum" and dtype == "Interval":
            expected = ("Interval", True)
        else:
            require(name in {"min", "max", "sum", "avg"}, "unsupported window aggregate")
            require(dtype in INTEGER_TYPES or is_decimal_type(dtype), "unsupported window argument")
            if name == "avg" and dtype in INTEGER_TYPES:
                dtype = "Double"
            elif name == "sum":
                dtype = sum_result_type(dtype)
            expected = (dtype, nullable)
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
        keys(item, {"output", "expression"})  # In particular, no error guards.
        outputs[item["output"]] = _expression(item["expression"], inputs)
    return outputs


def _aggregate(node, inputs, source, schema):
    require(node["phase"] == "undefined" and node["keys"] and not node["distinct_all"],
            "expected complete grouped aggregation")
    outputs = {key: inputs[key] for key in node["keys"]}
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
            args = _kernel(item, source, schema[out])
            if schema[out][0] == "Double":
                self.uses_binary64 = True
            outputs[out] = item["kind"], item["function"], args, schema[out]
        require(schema.keys() == source.keys() | outputs.keys(), "unexpected window outputs")
        return {"op": "window", "input": node["children"][0], "frame": tuple(sorted(frame.items())),
                "partition": partition, "functions": outputs}

    def program(self):
        require(self.raw["logical_complete"] and not self.raw["subplans"] and not self.raw.get("unordered_result"),
                "expected complete ordered logical query")
        kinds = [op["kind"] for op in self.archive.operators.values()]
        require("Window" in kinds and set(kinds) <= {"Root", "Read", "Map", "Window", "Aggregate", "Sort"},
                "expected a unary window pipeline")
        self.prepare()
        output = self.operator(self.raw["root"])
        require(self.reachable == self.archive.operators.keys() == self.nodes.keys(), "incomplete unary pipeline")
        trace, values = [], {}
        previous = None
        sorted_result = False
        for node in self.nodes.values():
            require(node.get("input") == previous, "expected a linear pipeline")
            schema = self.schemas[node["id"]]
            op = node["op"]
            if op == "scan":
                require(not trace and node["pushed_limit"] is None and "predicate" not in node, "expected full scan")
                trace.append(("scan", node["table"], node["storage"]))
                values = {c["output"]: ("stored", c["source"], schema[c["output"]]) for c in node["columns"]}
            elif op == "project":
                values = _project(node, values)
            elif op == "aggregate":
                require(len(trace) == 1, "expected one initial aggregate")
                step, values = _aggregate(node, values, self.schemas[previous], schema)
                trace.append(step)
            elif op == "window":
                require(not sorted_result, "window after terminal sort")
                partition = tuple(values[k] for k in node["partition"])
                order = _order(self.archive.operators[node["id"]]["fields"]["order"], values)
                calls = tuple((kind, name, tuple(values[arg] for arg in args), dtype)
                              for kind, name, args, dtype in node["functions"].values())
                trace.append(("window", node["frame"], partition, order, calls))
                for i, out in enumerate(node["functions"]):
                    values[out] = ("output", len(trace), i)
            else:
                require(op == "sort" and not sorted_result and node["phase"] == "undefined"
                        and node["order"] and node["limit"] is None, "expected one complete terminal sort")
                trace.append(("sort", _order(self.archive.operators[node["id"]]["fields"]["order"], values)))
                sorted_result = True
            require(values.keys() == schema.keys(), "pipeline schema mismatch")
            previous = node["id"]
        require(sorted_result, "missing terminal sort")
        trace.append(("result", tuple(values.items())))
        interface = ResultObservation(parse_catalog(self.raw["catalog"]), tuple(Column(k, *t) for k, t in output.items()),
                                      True, {}, self.semantic_mode())
        return NativeWindowProgram(interface, tuple(trace))


def read_program(archive):
    """Keep the original row decoder's diagnostic if this proof does not apply."""
    if not any(node["kind"] == "Window" for node in archive.operators.values()):
        return None
    try:
        return _Reader(archive).program()
    except (ValueError, KeyError, TypeError, RecursionError):
        return None
