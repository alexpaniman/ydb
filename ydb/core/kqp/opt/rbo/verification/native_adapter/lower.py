"""Logical native structures -> strict semantic IR, entirely in source Python.

The handlers are trusted semantic code, just like the existing C++ exporter.
Unknown callables are never made opaque automatically. This initial adapter is
for diagnostic transformation pairs, not physical endpoint equivalence.
"""

from dataclasses import dataclass
import re

from rbo_verifier import decimal
from rbo_verifier.ir import parse_snapshot_with_schemas
from rbo_verifier.types import (
    DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, equality_comparison_compatible,
    integer_bounds, is_decimal_type, ordering_comparison_compatible,
)

from .archive import AdapterError, NativeArchive, array, boolean, keys, require, string, unhex


SCOPE = "OPTIMIZER_TRANSFORMATION_PAIR"
SCALARS = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {"Bool"}
# Schema-v1 producer's EOperator IDs. Enum changes need an explicit adapter
# review; a contradictory display name must not reinterpret another operator.
NATIVE_KINDS = {
    "EmptySource": 0, "Read": 1, "Map": 2, "Filter": 4, "Join": 5,
    "Aggregate": 7, "Limit": 10, "Sort": 11, "TopSort": 11, "UnionAll": 12, "Root": 17,
}
JOIN_KINDS = {
    "Cross": "cross", "Inner": "inner", "Left": "left", "Right": "right", "Full": "full",
    "LeftSemi": "left_semi", "RightSemi": "right_semi", "LeftOnly": "left_anti",
    "RightOnly": "right_anti", "Exclusion": "exclusion",
}


def supported_type(name):
    return name in SCALARS or is_decimal_type(name)


@dataclass(frozen=True)
class Scalar:
    expression: dict
    type: str
    nullable: bool

    @property
    def signature(self):
        return self.type, self.nullable


def scalar_type(raw):
    require(raw is not None, "missing scalar annotation")
    nullable = raw["kind"] == 8
    item = raw["item"] if nullable else raw
    require(item["kind"] == 6 and supported_type(item["text"]), "unreviewed scalar type")
    if nullable:
        require(raw["text"] in {f"Optional<{item['text']}>", f"{item['text']}?"},
                "Optional type text/structure disagree")
    return item["text"], nullable


def row_type(raw):
    require(raw is not None and raw["kind"] == 5 and raw["item"]["kind"] == 3,
            "operator must carry List<Struct> annotation")
    return struct_type(raw["item"])


def struct_type(raw):
    require(raw is not None and raw["kind"] == 3, "row argument must be Struct annotated")
    return {unhex(item["name_hex"]): scalar_type(item["type"]) for item in raw["items"]}


def _boolean_call(name, args):
    require(all(arg.type == "Bool" for arg in args), f"{name} requires Bool operands")
    require(len(args) == 1 if name == "Not" else len(args) >= 1,
            f"invalid {name} arity")
    if name == "Not":
        expression = {"kind": "not", "arg": args[0].expression}
    else:
        expression = {"kind": name.lower(), "args": [arg.expression for arg in args]}
    return Scalar(expression, "Bool", any(arg.nullable for arg in args))


def _comparison(name, args):
    equality = name in {"==", "!=", "IsNotDistinctFrom"}
    compatible = equality_comparison_compatible if equality else ordering_comparison_compatible
    require(len(args) == 2 and compatible(args[0].type, args[1].type), "unsupported comparison operands")
    expression = {"kind": "eq" if equality else {"<": "lt", "<=": "lte", ">": "gt", ">=": "gte"}[name],
                  "left": args[0].expression, "right": args[1].expression}
    if name == "IsNotDistinctFrom":
        require(args[0].type == args[1].type or not any(is_decimal_type(arg.type) for arg in args),
                "null-safe Decimal equality requires the same type")
        return Scalar({**expression, "null_safe": True}, "Bool", False)
    if name == "!=":
        expression = {"kind": "not", "arg": expression}
    return Scalar(expression, "Bool", any(arg.nullable for arg in args))


def _exists(name, args):
    require(len(args) == 1, "Exists requires one operand")
    return Scalar({"kind": "exists", "arg": args[0].expression}, "Bool", False)


def _arithmetic(name, args):
    require(len(args) == 2 and args[0].type == args[1].type, "arithmetic operand types differ")
    scalar_type = args[0].type
    require(scalar_type in INTEGER_TYPES or (name in {"+", "-"} and is_decimal_type(scalar_type)),
            "unsupported arithmetic operand type")
    nullable = name == "/" or any(arg.nullable for arg in args)
    return Scalar({"kind": {"+": "add", "-": "sub", "*": "mul", "/": "div"}[name], "type": scalar_type,
                   "nullable": nullable, "left": args[0].expression, "right": args[1].expression},
                  scalar_type, nullable)


def _conditional(name, args):
    require(len(args) == 3 and args[0].signature == ("Bool", False) and args[1].type == args[2].type,
            "If needs a Bool condition and matching branch types")
    condition, success, failure = args
    nullable = success.nullable or failure.nullable
    return Scalar({"kind": "if", "condition": condition.expression, "then": success.expression,
                   "else": failure.expression, "type": success.type, "nullable": nullable}, success.type, nullable)


def _just(name, args):
    require(len(args) == 1 and not args[0].nullable, "nested optional is unsupported")
    value = args[0]
    return _conditional("If", [
        Scalar({"kind": "literal", "type": "Bool", "value": True}, "Bool", False),
        value, Scalar({"kind": "null", "type": value.type}, value.type, True),
    ])


def _coalesce(name, args):
    require(len(args) == 2 and args[0].nullable and args[0].type == args[1].type,
            "Coalesce needs an optional and a matching fallback")
    value, fallback = args
    present = Scalar({"kind": "bound", "depth": 0}, value.type, False)
    if fallback.nullable:
        present = _just("Just", [present])
    return Scalar({"kind": "if_present", "optional": value.expression, "present": present.expression,
                   "missing": fallback.expression, "type": value.type, "nullable": fallback.nullable},
                  value.type, fallback.nullable)


def decimal_literal(text, scalar_type):
    spec = decimal.parse_type(scalar_type)
    special = text.lower().lstrip("+-")
    if re.fullmatch(r"[+-]?(?:inf|nan)", text, re.IGNORECASE | re.ASCII):
        if special == "nan":
            return {"kind": "nan"}
        return {"kind": "neg_inf" if text.startswith("-") else "pos_inf"}
    require(re.fullmatch(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)", text),
            "unsupported Decimal literal spelling")
    whole, _, fraction = text.lstrip("+-").partition(".")
    whole = whole.lstrip("0")
    infinity = {"kind": "neg_inf" if text.startswith("-") else "pos_inf"}
    if len(whole) > spec.precision - spec.scale:
        return infinity
    digits = whole + fraction[:spec.scale].ljust(spec.scale, "0")
    value = int(digits or "0")
    rest = fraction[spec.scale:]
    if rest and (rest[0] > "5" or (rest[0] == "5" and (value % 2 or rest[1:].strip("0")))):
        value += 1
    if value == 10**spec.precision:
        return infinity
    return {"kind": "finite", "scaled": str(-value if text.startswith("-") else value)}


def bool_xor(name, args):
    """Example extension: native two-argument nonnullable Bool Xor.

    Adding this Python handler needs no change to the structural exporter or
    captured JSON. Optional Xor is deliberately excluded from this contract.
    """
    require(len(args) == 2 and all(arg.signature == ("Bool", False) for arg in args),
            "Xor requires two nonnullable Bool operands")
    left, right = (arg.expression for arg in args)
    return Scalar({"kind": "not", "arg": {"kind": "eq", "left": left, "right": right}}, "Bool", False)


DEFAULT_SCALAR_HANDLERS = {
    **{name: _boolean_call for name in ("And", "Or", "Not")},
    **{name: _comparison for name in ("==", "!=", "<", "<=", ">", ">=", "IsNotDistinctFrom")},
    **{name: _arithmetic for name in ("+", "-", "*", "/")},
    "If": _conditional,
    "Just": _just,
    "Coalesce": _coalesce,
    "Exists": _exists,
    "Xor": bool_xor,
}


class Lowerer:
    def __init__(self, archive, scalar_handlers=None):
        self.archive = archive if isinstance(archive, NativeArchive) else NativeArchive(archive)
        self.raw = self.archive.raw
        self.handlers = DEFAULT_SCALAR_HANDLERS if scalar_handlers is None else scalar_handlers
        self.nodes = []
        self.schemas = {}
        self.reachable = set()
        self.scalar_budget = 0

    def safe(self, node, *, unordered=False):
        require(not node["has_result"] and not node["position_aware"] and not node["has_side_effects"]
                and node["cse_safe"] and (unordered or not node["unordered_children"]), "unsafe scalar metadata")
        if node["kind"] == "Argument":
            require(not node["used_in_depends_on"], "DependsOn row arguments are unsupported")

    def atom(self, node_id):
        node = self.archive.expressions[node_id]
        self.safe(node)
        require(node["kind"] == "Atom" and not node["children"], "expected direct Atom")
        return unhex(node["content_hex"])

    def scalar(self, node_id, row_argument, scope, depth=0):
        self.scalar_budget += 1
        require(depth <= 64 and self.scalar_budget <= 4096, "scalar lowering budget exceeded")
        node = self.archive.expressions[node_id]
        require(node["kind"] == "Callable", "free argument or non-callable scalar")
        name = unhex(node["content_hex"])
        self.safe(node, unordered=name in {"==", "!=", "And", "Or"})
        children = node["children"]
        annotated = scalar_type(node["type"])
        if name == "Member":
            require(len(children) == 2 and children[0] == row_argument,
                    "Member does not reference this lambda's row argument")
            column = self.atom(children[1])
            require(column in scope, "Member references an absent input IU")
            result = Scalar({"kind": "column", "column": column}, *scope[column])
        elif name == "Decimal":
            require(len(children) == 3 and not annotated[1], "invalid Decimal literal")
            text, precision, scale = (self.atom(child) for child in children)
            require(annotated[0] == f"Decimal({precision},{scale})", "Decimal literal parameters differ")
            result = Scalar({"kind": "literal", "type": annotated[0], "value": decimal_literal(text, annotated[0])},
                            *annotated)
        elif name in SCALARS:
            require(len(children) == 1 and annotated == (name, False), "literal type/arity mismatch")
            text = self.atom(children[0])
            if name == "Bool":
                require(text in {"true", "false"}, "invalid Bool literal")
                value = text == "true"
            elif name in STRING_TYPES:
                value = text
            else:
                try:
                    value = int(text)
                except ValueError as error:
                    raise AdapterError("invalid integer literal") from error
                require(text == str(value), "integer literal must be canonical decimal")
                lower, upper = DATE_TIME_BOUNDS[name] if name in DATE_TIME_BOUNDS else integer_bounds(name)
                require(lower <= value < upper, "integer literal outside storage domain")
            result = Scalar({"kind": "literal", "type": name, "value": value}, name, False)
        else:
            require(name in self.handlers, f"unsupported callable {name!r}; add a reviewed Python handler")
            args = [self.scalar(child, row_argument, scope, depth + 1) for child in children]
            result = self.handlers[name](name, args)
            require(isinstance(result, Scalar), "scalar handler must return a typed Scalar")
        require(result.signature == annotated, f"{name} result annotation disagrees with its semantics")
        return result

    def lambda_body(self, root):
        require(root is not None, "missing native expression")
        node = self.archive.expressions[root]
        self.safe(node)
        require(node["kind"] == "Lambda" and len(node["children"]) == 2, "expected one-body lambda")
        arguments = self.archive.expressions[node["children"][0]]
        self.safe(arguments)
        require(arguments["kind"] == "Arguments" and len(arguments["children"]) == 1,
                "expected one row argument")
        argument_id = arguments["children"][0]
        argument = self.archive.expressions[argument_id]
        self.safe(argument)
        require(argument["kind"] == "Argument" and argument["argument_index"] == 0,
                "invalid row argument")
        return node, argument, node["children"][1]

    def expression(self, root, scope):
        node, argument, body = self.lambda_body(root)
        require(struct_type(argument["type"]) == scope, "row argument annotation differs from input schema")
        result = self.scalar(body, argument["id"], scope)
        if node["type"] is not None:
            require(scalar_type(node["type"]) == result.signature, "lambda result annotation differs from body")
        return result

    def roles(self, node, required):
        result = {item["role"]: item["root"] for item in node["expressions"]}
        require(result.keys() == set(required), f"unexpected expression roles for {node['kind']}")
        return result

    def count(self, expression, scope):
        # RBO can leave a TopSort limit or a Limit offset unannotated. The
        # closed Uint64 literal constructor fully determines its own type.
        node, argument, body_id = self.lambda_body(expression)
        body = self.archive.expressions[body_id]
        self.safe(body)
        require(body["kind"] == "Callable" and unhex(body["content_hex"]) == "Uint64"
                and len(body["children"]) == 1, "expected a Uint64 literal for count or offset")
        for typed in (node, body):
            require(typed["type"] is None or scalar_type(typed["type"]) == ("Uint64", False),
                    "count or offset annotation differs from Uint64")
        require(argument["type"] is None or struct_type(argument["type"]) == scope, "count row scope differs")
        text = self.atom(body["children"][0])
        require(re.fullmatch(r"[0-9]{1,20}", text) and int(text) < 1 << 64, "invalid Uint64 count")
        return {"kind": "literal", "type": "Uint64", "value": int(text)}

    def join(self, node, left, right):
        fields = node["fields"]
        keys(fields, {"keys", "predicates", "join_kind", "preserve_input_order"})
        require(fields["preserve_input_order"] is False, "join evaluation dependency is unsupported")
        native_kind = string(fields["join_kind"])
        require(native_kind in JOIN_KINDS, f"unsupported join kind {native_kind}")
        self.roles(node, set())
        predicates = array(fields["predicates"])
        require(not predicates or left.keys().isdisjoint(right), "ambiguous column in join predicate")
        scope = left | right
        conditions = []
        for root in predicates:
            require(string(root) in self.archive.expressions, "dangling join predicate")
            value = self.expression(root, scope)
            require(value.type == "Bool", "join predicate must be Bool")
            conditions.append(value.expression)
        predicate = {"kind": "literal", "type": "Bool", "value": True}
        if conditions:
            predicate = conditions[0] if len(conditions) == 1 else {"kind": "and", "args": conditions}
        key_pairs = array(fields["keys"])
        for key in key_pairs:
            keys(key, {"left", "right", "equal_nulls"})
        require(native_kind != "Cross" or (not key_pairs and not predicates), "Cross join with keys or filters")
        return {"op": "join", "left": node["children"][0], "right": node["children"][1],
                "kind": JOIN_KINDS[native_kind], "keys": key_pairs, "predicate": predicate}

    def analytical(self, node, sources, schema):
        kind = node["kind"]
        fields = node["fields"]
        children = node["children"]
        if kind == "Join":
            return self.join(node, *sources)
        if kind == "UnionAll":
            keys(fields, {"columns", "ordered"})
            self.roles(node, set())
            columns = array(fields["columns"])
            inputs = [{"node": child, "columns": []} for child in children]
            output = []
            for item in columns:
                keys(item, {"output", "inputs"})
                output.append(string(item["output"]))
                require(len(array(item["inputs"])) == len(inputs), "UnionAll mapping arity differs from inputs")
                for source, column in zip(inputs, item["inputs"]):
                    source["columns"].append(string(column))
            return {"op": "union_all", "inputs": inputs, "output": output, "ordered": boolean(fields["ordered"])}
        if kind == "EmptySource":
            keys(fields, set())
            roles = self.roles(node, {"input"})
            require(not schema and roles["input"] is None, "external EmptySource input is unsupported")
            return {"op": "empty_source"}
        phases = {"Undefined": "undefined", "Intermediate": "intermediate", "Final": "final"}
        phase = fields.get("phase")
        require(phase in phases, f"unsupported {kind} phase")
        result = {"input": children[0], "phase": phases[phase]}
        if kind == "Aggregate":
            keys(fields, {"phase", "keys", "traits", "pushed_to_olap", "distinct_all"})
            self.roles(node, set())
            require(fields["pushed_to_olap"] is False, "pushed aggregation needs storage semantics")
            traits = []
            for trait in array(fields["traits"]):
                keys(trait, {"function", "input", "output", "distinct", "unwrap"})
                output = string(trait["output"])
                require(output in schema, "aggregation output is absent")
                require(trait["function"] in {"count", "sum", "min", "max", "distinct"},
                        f"unreviewed aggregate function {trait['function']!r}")
                scalar_type, nullable = schema[output]
                traits.append({**trait, "type": scalar_type, "nullable": nullable})
            return {**result, "op": "aggregate", "keys": array(fields["keys"]), "aggregates": traits,
                    "distinct_all": boolean(fields["distinct_all"])}
        if kind == "Limit":
            keys(fields, {"phase"})
            roles = self.roles(node, {"count", "offset"})
            return {**result, "op": "limit", "count": self.count(roles["count"], sources[0]),
                    "offset": None if roles["offset"] is None else self.count(roles["offset"], sources[0])}
        keys(fields, {"phase", "order"})
        roles = self.roles(node, {"limit"})
        require((roles["limit"] is not None) == (kind == "TopSort"), "sort kind and limit disagree")
        order = []
        for key in array(fields["order"]):
            keys(key, {"column", "ascending", "nulls_first"})
            boolean(key["nulls_first"])
            ascending = boolean(key["ascending"])
            # Native Sort and WideSort pass only the direction to the comparator.
            order.append({"column": string(key["column"]), "ascending": ascending, "nulls_first": ascending})
        return {**result, "op": "sort", "order": order,
                "limit": self.count(roles["limit"], sources[0]) if kind == "TopSort" else None}

    def operator(self, node_id):
        if node_id in self.schemas:
            return self.schemas[node_id]
        node = self.archive.operators[node_id]
        self.reachable.add(node_id)
        require(node["complete"] and node["stage_id"] is None and not node["physical_properties_present"],
                "incomplete or physically assigned operator")
        kind = node["kind"]
        require(kind in NATIVE_KINDS, f"unsupported native operator {kind}")
        require(node["native_kind"] == NATIVE_KINDS[kind], "native operator kind/name disagree")
        children = node["children"]
        if kind == "UnionAll":
            require(len(children) >= 2, "UnionAll needs at least two inputs")
        else:
            arity = {"Read": 0, "EmptySource": 0, "Join": 2}.get(kind, 1)
            require(len(children) == arity, f"invalid {kind} child count")
        sources = [self.operator(child) for child in children]
        source = sources[0] if sources else None
        fields = node["fields"]
        if kind == "Read":
            keys(fields, {"storage_type", "sort_direction", "table_identity", "columns", "has_range_info"})
            require(type(fields["storage_type"]) is int and fields["storage_type"] in {1, 2}, "unreviewed storage type")
            require(type(fields["sort_direction"]) is int and fields["sort_direction"] == 0,
                    "ordered native reads need a separate contract")
            require(fields["has_range_info"] is False, "read ranges need a separate adapter")
            roles = self.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
            require(all(roles[key] is None for key in roles if key != "table"), "pushed reads are unsupported")
            table = self.tables.get(fields["table_identity"])
            require(table is not None, "read table absent from catalog")
            catalog_columns = {column["name"]: column for column in table["columns"]}
            columns = []
            schema = {}
            for item in array(fields["columns"]):
                keys(item, {"id", "column_hex"})
                name = unhex(item["column_hex"])
                require(item["id"] in self.archive.registry and item["id"] not in schema, "invalid read IU")
                require(name in catalog_columns, "read column absent from catalog")
                require(self.archive.registry[item["id"]]["column_hex"] == item["column_hex"], "read registry column differs")
                column = catalog_columns[name]
                require(supported_type(column["type"]) and type(column["nullable"]) is bool, "unreviewed read column type")
                schema[item["id"]] = column["type"], column["nullable"]
                columns.append({"source": name, "output": item["id"]})
            semantic = {"id": node_id, "op": "scan", "table": table["name"], "columns": columns, "pushed_limit": None}
        elif kind == "Filter":
            keys(fields, {"partially_pushed_down"})
            require(fields["partially_pushed_down"] is False, "partially pushed filters require a separate audit")
            roles = self.roles(node, {"predicate"})
            predicate = self.expression(roles["predicate"], source)
            require(predicate.type == "Bool", "filter predicate must be Bool")
            schema = dict(source)
            semantic = {"id": node_id, "op": "filter", "input": children[0], "predicate": predicate.expression}
        elif kind == "Map":
            keys(fields, {"definitions", "need_to_push"})
            boolean(fields["need_to_push"])
            self.roles(node, set())
            schema = dict(source)
            columns = [{"output": name, "expression": {"kind": "column", "column": name}} for name in source]
            for definition in array(fields["definitions"]):
                keys(definition, {"output", "expression"})
                output = string(definition["output"])
                require(output in self.archive.registry and output not in schema, "Map definition requires a fresh IU")
                require(definition["expression"] in self.archive.expressions, "dangling Map definition")
                value = self.expression(definition["expression"], source)
                columns.append({"output": output, "expression": value.expression})
                schema[output] = value.signature
            require(columns, "empty Map projection is outside this adapter")
            semantic = {"id": node_id, "op": "project", "input": children[0], "columns": columns, "ordered": False}
        elif kind == "Root":
            require(node_id == self.raw["root"], "nested Root is unsupported")
            keys(fields, {"columns", "query_columns_hex"})
            self.roles(node, {"source_root"})
            require(node["type"] is None, "unexpected Root annotation requires review")
            # QueryColumns are original-label hints; the native ordered Columns
            # map is the actual output projection. Preserve both in the archive.
            for hint in array(fields["query_columns_hex"]):
                unhex(hint)
            columns = []
            schema = {}
            for index, item in enumerate(array(fields["columns"])):
                keys(item, {"id", "label_hex"})
                require(item["id"] in source, "root output IU is absent")
                label = unhex(item["label_hex"])
                output = f"result[{index}]:{label}"
                schema[output] = source[item["id"]]
                columns.append({"output": output, "expression": {"kind": "column", "column": item["id"]}})
            require(columns, "root output must not be empty")
            semantic = {"id": node_id, "op": "project", "input": children[0], "columns": columns, "ordered": True}
        else:
            schema = row_type(node["type"])
            require(schema.keys() <= self.archive.registry.keys(), f"{kind} has an unregistered output IU")
            semantic = {"id": node_id, **self.analytical(node, sources, schema)}
        if kind != "Root":
            require(row_type(node["type"]) == schema, f"{kind} native output annotation differs from derived schema")
        self.nodes.append(semantic)
        self.schemas[node_id] = schema
        return schema

    def run(self):
        require(self.raw["logical_complete"] and self.raw["catalog_complete"] and "catalog_error" not in self.raw,
                "incomplete native capture/catalog")
        require(not any(self.raw[key] for key in ("pg_syntax", "with_effects", "with_returning", "stage_graph_present"))
                and not self.raw["subplans"], "physical, effectful, Pg or subplan capture is not a logical diagnostic")
        graph = self.raw["stage_graph"]
        keys(graph, {"complete", "stage_ids", "connections"})
        require(graph["complete"] is False and graph["stage_ids"] == [] and graph["connections"] == [],
                "stage descriptors cannot be erased")
        require(isinstance(self.raw["catalog"], dict), "missing catalog")
        keys(self.raw["catalog"], {"tables"})
        self.tables = {}
        for table in array(self.raw["catalog"]["tables"]):
            name = string(table.get("name"))
            require(name not in self.tables, "duplicate catalog table")
            self.tables[name] = table
        require(self.archive.operators[self.raw["root"]]["kind"] == "Root", "archive root must be Root")
        schema = self.operator(self.raw["root"])
        require(self.reachable == self.archive.operators.keys(), "unreachable operators are not silently ignored")
        snapshot = {"format": "ydb-rbo-semantic-snapshot", "version": 1, "schema": self.raw["catalog"],
                    "plan": {"nodes": self.nodes, "root": self.raw["root"], "output": list(schema), "subplans": []},
                    "stage_graph": None}
        # The existing strict IR validator is a second check on every resulting
        # type, symbol, catalog fact, and operator combination.
        _, inferred = parse_snapshot_with_schemas(snapshot)
        for node_id, columns in inferred.items():
            require({name: (column.type, column.nullable) for name, column in columns.items()} == self.schemas[node_id],
                    f"{node_id} native output annotation differs from semantic operator output")
        return snapshot


def lower(archive, *, scalar_handlers=None):
    """Return logical semantic JSON; verify only with a diagnostic pair anchor.

    Explicit custom handlers are trusted caller code. The CLI uses only the
    source-pinned built-in registry; it never loads code from archive content.
    """
    return Lowerer(archive, scalar_handlers).run()
