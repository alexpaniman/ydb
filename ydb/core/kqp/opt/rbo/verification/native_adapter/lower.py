"""Interpret typed native operators and optional audited execution routes in Python."""

import re
import weakref
from collections import Counter
from dataclasses import replace

from rbo_verifier import decimal
from rbo_verifier.ir import (
    BINARY64_SEMANTIC_MODE, Column, NativeContextBoundary, ResultObservation, ValueType, parse_catalog, parse_snapshot_with_schemas,
)
from rbo_verifier.types import (
    ASCII_PREDICATES, DATE_TIME_BOUNDS, INTEGER_TYPES, OPAQUE_INPUT_TYPES, STRING_TYPES, TZ_TIMESTAMP, UTC_TYPES,
    integer_bounds, is_decimal_type, is_ordered_type, temporal_peers,
)

from .archive import MAX_NODES, AdapterError, NativeArchive, array, boolean, keys, require, string, uint, unhex
from . import cbo, decimal_states, lookup, relational, table_parameters
from .contracts import abstract_cast, dynumber_equal, json_member, total_call
from .scalars import (
    COMPARISON_CALLS, DEFAULT_SCALAR_HANDLERS, EQUALITY_CALLS, Scalar, decimal_literal, double_literal,
    float_literal, numeric_cast, tuple_comparison,
)
from .storage import (
    check_inline_row_range, check_ordered_reads, olap_filter, olap_json_projection, ordered_column_prefix, ordered_row_read,
    storage_predicate, storage_range,
)
from .subplans import Subplans
from .udfs import FILTER_INIT_ERROR, UdfCalls


SCOPE = "OPTIMIZER_TRANSFORMATION_PAIR"
# TzTimestamp is derived from a checked UTC boundary. Float has its own
# explicitly audited descriptor paths and is opaque in the row model.
SCALARS = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {"Bool", "Double", "JsonDocument", "DyNumber"}
# Schema-v1 producer's EOperator IDs. Enum changes need an explicit adapter
# review; a contradictory display name must not reinterpret another operator.
NATIVE_KINDS = {
    "EmptySource": 0, "Read": 1, "Map": 2, "AddDependencies": 3, "Filter": 4, "Join": 5,
    "DependentJoin": 6, "Aggregate": 7, "GroupingSets": 8, "Window": 9, "Limit": 10, "Sort": 11, "TopSort": 11,
    "UnionAll": 12, "TableLookup": 13, "TableLookupJoin": 13, "IndexLookupJoin": 14,
    "CBOTree": 15, "Root": 17, "Replicate": 18,
}
JOIN_KINDS = {
    "Cross": "cross", "Inner": "inner", "Left": "left", "Right": "right", "Full": "full",
    "LeftSemi": "left_semi", "RightSemi": "right_semi", "LeftOnly": "left_anti",
    "RightOnly": "right_anti", "Exclusion": "exclusion",
}


def supported_type(name):
    return name in SCALARS or is_decimal_type(name)


def scalar_type(raw, *, allow_float=False):
    require(raw is not None, "missing scalar annotation")
    if raw["kind"] == 11 and raw["text"] == "Void":
        return "Void", False
    nullable = raw["kind"] == 8
    item = raw["item"] if nullable else raw
    require(item["kind"] == 6 and (supported_type(item["text"]) or item["text"] == TZ_TIMESTAMP
                                   or allow_float and item["text"] == "Float"),
            "unreviewed scalar type")
    if nullable:
        require(raw["text"] in {f"Optional<{item['text']}>", f"{item['text']}?"},
                "Optional type text/structure disagree")
    return item["text"], nullable


def column_type(raw, name, carriers):
    if carriers and name in carriers and decimal_states.tuple_item(raw):
        logical = carriers[name]
        item = f"Tuple<{decimal_states.sum_type(logical)},Uint64>"
        require(decimal_states.tuple_item(raw) == item and raw["text"] in {f"Optional<{item}>", f"{item}?"},
                "AVG tuple annotation differs from its producer")
        return logical, True
    return scalar_type(raw, allow_float=True)


def _key_only_group(fields):
    """The same column ID can be selected under several result aliases.

    GROUP BY (k, k) and GROUP BY k partition NULLs identically.
    TPhysicalAggregationBuilder::GetKeyFields also emits the first
    occurrence of each ID in the intermediate and final phases. Only
    the grouping tuple is normalized. Result slots and routes are kept.
    """
    return fields.get("traits") == [] and fields.get("distinct_all") is False


def row_type(raw, carriers=None, repeated=()):
    require(raw is not None and raw["kind"] == 5 and raw["item"]["kind"] == 3,
            "operator must carry List<Struct> annotation")
    return struct_type(raw["item"], carriers, repeated)


def struct_type(raw, carriers=None, repeated=()):
    require(raw is not None and raw["kind"] == 3, "row argument must be Struct annotated")
    columns = {}
    for item in raw["items"]:
        name = unhex(item["name_hex"])
        signature = column_type(item["type"], name, carriers)
        require(name not in columns or name in repeated and columns[name] == signature,
                "interpreted row annotation contains duplicate columns")
        columns[name] = signature
    return columns


def _failing_filter(scan):
    """An unguarded filter directly on a scan initializes at its first batch."""
    require(scan["op"] == "scan" and scan.get("storage") == "column"
            and all(scan.get(key) is None for key in ("predicate", "open_error", "pushed_limit", "native_range")),
            "failing initializer requires an unfiltered full column read")
    scan["error_on_nonempty"] = True


class Lowerer:
    def __init__(self, archive, scalar_handlers=None, *, endpoint=False, assumed_udfs=None,
                 explicit_rows=False, explicit_windows=False):
        self.archive = archive if isinstance(archive, NativeArchive) else NativeArchive(archive)
        self.assumed_udfs = assumed_udfs or {}
        self.raw = self.archive.raw
        self.endpoint = endpoint
        self.explicit_rows = explicit_rows
        self.explicit_windows = explicit_windows or explicit_rows
        self.execution = self.raw.get("execution") if endpoint else None
        self.unstaged_filtered_reads = set()
        self.parameter_tables = {}
        self.external_sources = {}
        self.unstaged_joins = set()
        self.unstaged_obligation = None
        self.stage_expansions = {}
        self.read_directions = {}
        self.handlers = DEFAULT_SCALAR_HANDLERS if scalar_handlers is None else scalar_handlers
        self.nodes = {}
        self.schemas = {}
        self.reachable = set()
        self.templates = set()
        self.next_internal = 0
        self.scalar_budget = 0
        self.uses_binary64 = False
        self.tuple_outputs = {}
        self.carriers = {}
        self.repeated_keys = set()
        self.repeated_outputs = {}
        self.pending_map_outputs = {}
        self.omitted_copies = {}
        # The helper calls back into this lowerer. A strong back reference
        # would retain the entire native archive between batch requests.
        self.udfs = UdfCalls(weakref.proxy(self))
        self._last_argument = None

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

    def descriptor(self, node_id, *, allow_optional=True, require_annotation=False, allow_float=False):
        node = self.archive.expressions[node_id]
        self.safe(node)
        require(node["kind"] == "Callable", "expected a type descriptor")
        name = unhex(node["content_hex"])
        children = node["children"]
        if name == "OptionalType":
            require(allow_optional and len(children) == 1, "invalid OptionalType descriptor")
            type_name, _ = self.descriptor(children[0], allow_optional=False, require_annotation=require_annotation,
                                           allow_float=allow_float)
            nullable = True
        else:
            require(name == "DataType" and len(children) in (1, 3), "invalid DataType descriptor")
            atoms = [self.atom(child) for child in children]
            if len(atoms) == 3:
                require(atoms[0] == "Decimal", "unexpected type parameters")
                type_name = f"Decimal({atoms[1]},{atoms[2]})"
                require(is_decimal_type(type_name), "invalid Decimal descriptor")
            else:
                type_name = atoms[0]
                require(type_name in SCALARS or allow_float and type_name == "Float", "unsupported DataType descriptor")
            nullable = False
        annotation = node["type"]
        if require_annotation or annotation is not None:
            printed = f"Type<{type_name}{'?' if nullable else ''}>"
            require(annotation is not None and annotation["kind"] == 9 and annotation["text"] == printed,
                    "type descriptor disagrees with its annotation")
        return type_name, nullable

    def set_contains(self, children, operand):
        require(len(children) == 2, "static-set Contains needs a dictionary and a key")
        nodes = self.archive.expressions

        def callable_args(node_id, name):
            node = nodes[node_id]
            self.safe(node)
            require(node["kind"] == "Callable" and unhex(node["content_hex"]) == name,
                    f"static-set Contains requires {name}")
            return node["children"]

        parts = callable_args(children[0], "ToDict")
        require(len(parts) == 4, "static-set ToDict requires four arguments")
        values, key, payload, settings = parts
        entries = callable_args(values, "List")
        require(2 <= len(entries) <= 513, "static-set List needs 1 to 512 items")
        descriptor = entries[0]
        descriptor_args = callable_args(descriptor, "ListType")
        require(len(descriptor_args) == 1, "invalid static-set ListType")
        item = self.descriptor(descriptor_args[0], allow_optional=False, require_annotation=True)
        require(item[0] in INTEGER_TYPES | STRING_TYPES | {"Date", "Bool"}, "unsupported static-set item type")
        list_name = f"List<{item[0]}>"
        for node_id, kind, printed in ((values, 5, list_name), (descriptor, 9, f"Type<{list_name}>"),
                                       (children[0], 10, f"Set<{item[0]}>")):
            annotation = nodes[node_id]["type"]
            require(annotation and annotation["kind"] == kind and annotation["text"] == printed,
                    "static-set dictionary or list annotation differs")
        require(scalar_type(nodes[values]["type"]["item"]) == item, "static-set list item differs")
        _, key_argument, key_body = self.lambda_body(key)
        _, payload_argument, payload_body = self.lambda_body(payload)
        require(scalar_type(key_argument["type"]) == scalar_type(payload_argument["type"]) == item
                and key_body == key_argument["id"], "static-set key selector must be identity on the item type")
        require(not callable_args(payload_body, "Void") and nodes[payload_body]["type"]["kind"] == 11,
                "static-set payload must be Void")
        self.safe(nodes[settings])
        require(nodes[settings]["kind"] == "List" and len(nodes[settings]["children"]) == 2
                and [self.atom(c) for c in nodes[settings]["children"]] == ["One", "Auto"],
                "unexpected static-set dictionary settings")
        lookup = operand(children[1])
        values = [operand(c) for c in entries[1:]]
        require(lookup.signature == item and all(v.signature == item and v.expression["kind"] == "literal" for v in values),
                "static-set lookup and literals must have the dictionary key type")
        # String and Utf8 membership compare the same bytes. Drop a complete
        # Utf8-to-String conversion so an optimized lookup retains the SQL IN operand.
        key = lookup.expression
        if key["kind"] == "utf8_bytes":
            key = key["arg"]
        return Scalar({"kind": "in", "lookup": key, "items": [v.expression for v in values]}, "Bool", False)

    def list_parameter(self, collection):
        annotation = collection["type"]
        require(annotation and annotation["kind"] == 5 and len(collection["children"]) == 2, "invalid List Parameter")
        name, nullable = scalar_type(annotation["item"])
        require(name == "String", "list parameter requires String elements")
        desc = self.archive.expressions[collection["children"][1]]
        self.safe(desc)
        printed = "List<String?>" if nullable else "List<String>"
        require(desc["kind"] == "Callable" and unhex(desc["content_hex"]) == "ListType" and len(desc["children"]) == 1
                and self.descriptor(desc["children"][0], require_annotation=True) == (name, nullable) and desc["type"] is not None
                and desc["type"]["kind"] == 9 and desc["type"]["text"] == f"Type<{printed}>"
                and annotation["text"] == printed, "List Parameter descriptor disagrees with its type")
        parameter = self.atom(collection["children"][0])
        require(len(parameter) > 1 and parameter.startswith("$"), "list parameter must be external")
        require(parameter not in self.parameter_tables, "AS_TABLE parameter also declared as a scalar list")
        return parameter, ValueType("List<Optional<String>>" if nullable else "List<String>", False)

    def sql_in(self, children, operand, annotated):
        require(len(children) == 3, "SqlIn needs a collection, lookup and options")
        collection, option_list = (self.archive.expressions[children[i]] for i in (0, 2))
        self.safe(collection)
        self.safe(option_list)
        require(option_list["kind"] == "List", "invalid SqlIn options")
        options = set()
        for option_id in option_list["children"]:
            option = self.archive.expressions[option_id]
            self.safe(option)
            require(option["kind"] == "List" and len(option["children"]) == 1, "invalid SqlIn option")
            value = self.atom(option["children"][0])
            require(value in {"ansi", "warnNoAnsi", "isCompact", "nullsProcessed"} and value not in options,
                    "unknown or duplicate SqlIn option")
            options.add(value)
        lookup = operand(children[1])
        annotation = collection["type"]
        require(annotation is not None, "SqlIn collection is untyped")
        name = unhex(collection["content_hex"]) if collection["kind"] == "Callable" else None
        if name == "Parameter":
            require("nullsProcessed" not in options, "unsupported list parameter nullsProcessed option")
            parameter, declaration = self.list_parameter(collection)
            require(lookup.type == "String", "list parameter requires a String lookup")
            ansi = "ansi" in options
            nullable = lookup.nullable or (ansi and declaration.name == "List<Optional<String>>")
            return Scalar({"kind": "in_parameter", "parameter_type": declaration.name,
                           "lookup": lookup.expression, "name": parameter, "ansi": ansi, "type": "Bool",
                           "nullable": nullable}, "Bool", nullable)
        require(0 < len(collection["children"]) <= 512 and (collection["kind"] == "List" or name == "AsList"),
                "expected a nonempty static SqlIn collection")
        items = [operand(child) for child in collection["children"]]
        item_type = items[0].type
        require(all(item.type == item_type and (not item.nullable or item.guaranteed_value is not None) for item in items),
                "SqlIn item types differ or contain possible NULLs")
        if name == "AsList":
            require(annotation["kind"] == 5 and all(scalar_type(annotation["item"]) == i.signature for i in items),
                    "SqlIn list annotation differs from its items")
        else:
            member_types = ",".join(i.type + ("?" if i.nullable else "") for i in items)
            require(annotation["kind"] == 2 and annotation["text"] == f"Tuple<{member_types}>",
                    "SqlIn tuple annotation differs from its items")
        result = Scalar({"kind": "in", "lookup": lookup.expression, "items": [i.guaranteed_value or i.expression for i in items]},
                        "Bool", lookup.nullable)
        if annotated in (None, ("Bool", True)) and not lookup.nullable and any(i.nullable for i in items):
            return DEFAULT_SCALAR_HANDLERS["Just"]("Just", [result])
        return result

    def comparison_tuple(self, node_id, operand):
        node = self.archive.expressions[node_id]
        self.safe(node)
        require(node["kind"] == "List" and 1 <= len(node["children"]) <= 32, "invalid comparison tuple")
        items = []
        types = []
        for child in node["children"]:
            value = self.archive.expressions[child]
            if value["kind"] == "Callable" and unhex(value["content_hex"]) == "Null":
                self.safe(value)
                annotation = value["type"]
                require(not value["children"] and annotation and annotation["kind"] == 19 and annotation["text"] == "Null",
                        "invalid tuple Null")
                items.append(None)
                types.append("Null")
            else:
                item = operand(child)
                # The expansion may skip later comparisons or repeat an
                # earlier expression. Accept only total, stable inputs.
                require((item.guaranteed_value or item.expression)["kind"] in {"column", "bound", "parameter", "literal", "null"}
                        and item.type in INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {"Bool"},
                        "unsupported comparison tuple item")
                items.append(item)
                types.append(item.type + ("?" if item.nullable else ""))
        annotation = node["type"]
        require(annotation and annotation["kind"] == 2 and annotation["text"] == f"Tuple<{','.join(types)}>",
                "comparison tuple annotation differs from its items")
        return items

    def scalar(self, node_id, row_argument, scope, depth=0, bindings=(), column_arguments=None, *, allow_float=False):
        self.scalar_budget += 1
        require(depth <= 64 and self.scalar_budget <= 4096, "scalar lowering budget exceeded")
        node = self.archive.expressions[node_id]
        if node["kind"] == "Argument":
            self.safe(node)
            if column_arguments and node_id in column_arguments:
                value = column_arguments[node_id]
                require(node["type"] is None or scalar_type(node["type"]) == value.signature, "kernel argument type differs")
                return value
            for index, (parameter, item_type) in enumerate(bindings):
                if node_id == parameter:
                    return Scalar({"kind": "bound", "depth": index}, item_type, False)
            raise AdapterError("scalar references a free argument")
        require(node["kind"] == "Callable", "free argument or non-callable scalar")
        name = unhex(node["content_hex"])
        self.safe(node, unordered=name in EQUALITY_CALLS or name in {"And", "Or", "Min", "Max"})
        children = node["children"]
        member = self.atom(children[1]) if name == "Member" and len(children) == 2 else None
        # A widened binary32 literal or operation is an intermediate
        # operand only. SafeCast can instead return a passive Float slot.
        raw = node["type"]
        arithmetic = name in {"+", "-", "*", "/", "%"}
        if allow_float and (arithmetic or name == "Float") and raw and raw["text"] in ("Float", "Float?", "Optional<Float>"):
            optional = raw["text"] != "Float"
            require(not optional or raw["kind"] == 8, "invalid optional Float annotation")
            slot = raw["item"] if optional else raw
            require(slot["kind"] == 6 and slot["text"] == "Float", "invalid Float annotation")
            annotated = ("Float", optional)
        else:
            annotated = column_type(raw, member, self.carriers) if raw is not None else None
            if annotated and annotated[0] == "Float":
                require(name in {"SafeCast", "Member"}, "expected a passive Float result")
        if annotated is None:
            if name in SCALARS or name == "Void":
                annotated = (name, False)
            elif name == "Nothing" and len(children) == 1:
                annotated = self.descriptor(children[0])
            elif name == "SafeCast" and len(children) == 2:
                annotated = self.descriptor(children[1], require_annotation=True)
            elif name == "Decimal" and len(children) == 3:
                annotated = (f"Decimal({self.atom(children[1])},{self.atom(children[2])})", False)
            elif name in {"Apply", "NamedApply"} and column_arguments:
                annotated = self.udfs.kernel_result(node_id)
                require(annotated is not None, f"untyped {name} has no independent inference rule")
            else:
                require(name in {"Member", "SqlIn", "IfPresent"} or name in self.handlers
                        or (name == "ToString" and column_arguments), f"untyped {name} has no independent inference rule")

        def operand(child):
            return self.scalar(child, row_argument, scope, depth + 1, bindings, column_arguments,
                               allow_float=arithmetic or name in COMPARISON_CALLS)

        if name == "Member":
            require(len(children) == 2 and children[0] == row_argument,
                    "Member does not reference this lambda's row argument")
            column = self.atom(children[1])
            require(column in scope, "Member references an absent input IU")
            result = Scalar({"kind": "column", "column": column}, *scope[column])
        elif name in COMPARISON_CALLS and len(children) == 2 and all(
                self.archive.expressions[child]["kind"] == "List" for child in children):
            result = tuple_comparison(name, *(self.comparison_tuple(child, operand) for child in children))
        elif name == "Nth":
            # NamedApply AutoMap can bind the argument through Nth((x,), 0).
            # A larger tuple could hide evaluation of a discarded expression.
            require(len(children) == 2 and self.atom(children[1]) == "0", "expected singleton Nth at index zero")
            source = self.archive.expressions[children[0]]
            self.safe(source)
            require(source["kind"] == "List" and len(source["children"]) == 1, "Nth requires a singleton tuple")
            result = operand(source["children"][0])
            item = result.type + ("?" if result.nullable else "")
            require(source["type"] and source["type"]["kind"] == 2 and source["type"]["text"] == f"Tuple<{item}>",
                    "Nth tuple type does not match its argument")
        elif name == "Void":
            require(not children and annotated == ("Void", False), "invalid Void constructor")
            result = Scalar({"kind": "void"}, *annotated)
        elif name == "Nothing":
            require(len(children) == 1 and annotated[1] and self.descriptor(children[0]) == annotated,
                    "Nothing descriptor differs from the result")
            result = Scalar({"kind": "null", "type": annotated[0]}, *annotated)
        elif name == "Parameter":
            require(len(children) == 2 and self.descriptor(children[1], require_annotation=True) == annotated,
                    "Parameter descriptor differs from the result")
            parameter = self.atom(children[0])
            require(len(parameter) > 1 and parameter.startswith("$"), "only external SQL parameters are inputs")
            require(parameter not in self.parameter_tables, "AS_TABLE parameter also declared as a scalar")
            result = Scalar({"kind": "parameter", "name": parameter, "type": annotated[0],
                             "nullable": annotated[1]}, *annotated)
        elif name in {"SafeCast", "StrictCast", "Convert"}:
            require(len(children) == 2, f"{name} requires a value and a type")
            target = self.archive.expressions[children[1]]
            source = operand(children[0])
            if name == "Convert" and target["kind"] == "Atom":
                require(self.atom(children[1]) == annotated[0], "Convert target differs from its result")
            else:
                descriptor = self.descriptor(children[1], require_annotation=True, allow_float=name == "SafeCast")
                # Convert can carry a bare DataType under optional propagation.
                propagated = (name == "Convert" and source.type in INTEGER_TYPES and annotated[0] in INTEGER_TYPES
                              and source.nullable and annotated[1] and descriptor == (annotated[0], False))
                require(descriptor == annotated or propagated, f"{name} target differs from its result")
            symbolic = abstract_cast(source, annotated) if name == "SafeCast" else None
            if symbolic is not None:
                result = symbolic
            elif name == "SafeCast" and annotated[0] in {"JsonDocument", "DyNumber"} and annotated[1]:
                require(source.signature == ("String", False) and source.expression["kind"] == "literal"
                        and len(source.expression["value"].encode("utf-8")) <= 4096, "expected a short source literal")
                result = total_call("builtin:SafeCast." + annotated[0], [source], annotated[0] + "?")
            else:
                result = numeric_cast(name, source, annotated)
        elif name == "JsonValue":
            require(len(children) == 7, "unsupported JsonValue arity")
            doc, path, variables, empty, empty_value, error, error_value = children
            for ref, kind, expected in ((variables, "Callable", "JsonVariables"), (empty, "Atom", "DefaultValue"),
                                        (error, "Atom", "DefaultValue"), (empty_value, "Callable", "Null"),
                                        (error_value, "Callable", "Null")):
                part = self.archive.expressions[ref]
                self.safe(part)
                require(part["kind"] == kind and not part["children"] and unhex(part["content_hex"]) == expected,
                        "JsonValue requires empty variables and NULL ON EMPTY/ERROR")
            result = json_member(operand(doc), operand(path))
        elif name == "Contains":
            result = self.set_contains(children, operand)
        elif name == "SqlIn":
            result = self.sql_in(children, operand, annotated)
        elif name == "Apply":
            result = self.udfs.scalar(node_id, operand, kernel=bool(column_arguments))
        elif name == "NamedApply":
            result = self.udfs.named(node_id, operand)
        elif name == "ToString":
            require(len(children) == 1, "ToString needs one argument")
            value = operand(children[0])
            require(value.type in STRING_TYPES | INTEGER_TYPES | UTC_TYPES.keys(),
                    "ToString requires String, Utf8, an integer or a UTC instant")
            result = numeric_cast(name, value, ("String", value.nullable))
        elif (name in {"Map", "IfPresent"} and len(children) == (3 if name == "IfPresent" else 2)
              and self.udfs.calendar_source(children[0], kernel=bool(column_arguments))):
            if name == "Map" and annotated == (TZ_TIMESTAMP, True):
                result = self.udfs.period_start(*children, operand=operand)
            else:
                result = self.udfs.calendar_date(*children, operand=operand, kernel=bool(column_arguments))
        elif name in {"IfPresent", "Map", "FlatMap"}:
            require(len(children) == (3 if name == "IfPresent" else 2), f"invalid optional {name} arity")
            optional = operand(children[0])
            handler, argument, body = self.lambda_body(children[1])
            # A copied OLAP lambda can lose annotations. Bind the required
            # item type from the checked input and verify any annotation.
            inferred = bool(column_arguments) and name == "IfPresent" and argument["type"] is None
            require(optional.nullable and (inferred or scalar_type(argument["type"]) == (optional.type, False)),
                    f"{name} handler argument differs from its unwrapped input")
            parameter = argument["id"]
            require(parameter != row_argument and all(parameter != key for key, _ in bindings)
                    and not (column_arguments and parameter in column_arguments), "reused lambda binding")
            inner = ((parameter, optional.type), *bindings)
            present = self.scalar(body, row_argument, scope, depth + 1, inner, column_arguments)
            require(handler["type"] is None or scalar_type(handler["type"]) == present.signature,
                    f"{name} handler annotation differs from its body")
            if name == "IfPresent":
                missing = operand(children[2])
                if annotated is None:
                    annotated = missing.signature
            else:
                require(annotated[1] and present.nullable == (name == "FlatMap"), f"invalid optional {name} result")
                missing = Scalar({"kind": "null", "type": annotated[0]}, *annotated)
                if name == "Map":
                    present = DEFAULT_SCALAR_HANDLERS["Just"]("Just", [present])
            require(present.signature == missing.signature == annotated, f"{name} branches differ from its result")
            if (optional.type == "Utf8" and missing.expression == {"kind": "null", "type": "String"}
                    and present.guaranteed_value == {"kind": "utf8_bytes", "arg": {"kind": "bound", "depth": 0},
                                                     "type": "String", "nullable": False}):
                result = numeric_cast("Convert", optional, annotated)
            elif (temporal_peers(optional.type, present.type)
                  and missing.expression == {"kind": "null", "type": present.type}
                  and present.guaranteed_value == {"kind": "to_" + present.type.lower(),
                                                   "arg": {"kind": "bound", "depth": 0},
                                                   "type": present.type, "nullable": False}):
                # The pushed lambda maps an exact conversion over a present
                # item and preserves NULL. Keep both checks before folding.
                result = numeric_cast("SafeCast", optional, annotated)
            else:
                result = Scalar({"kind": "if_present", "optional": optional.expression, "present": present.expression,
                                 "missing": missing.expression, "type": annotated[0], "nullable": annotated[1]}, *annotated)
        elif name == "Float" and allow_float:
            require(len(children) == 1 and annotated == ("Float", False), "invalid Float literal")
            result = float_literal(self.atom(children[0]))
        elif name == "Decimal":
            require(len(children) == 3 and not annotated[1], "invalid Decimal literal")
            text, precision, scale = (self.atom(child) for child in children)
            require(annotated[0] == f"Decimal({precision},{scale})", "Decimal literal parameters differ")
            result = Scalar({"kind": "literal", "type": annotated[0], "value": decimal_literal(text, annotated[0])},
                            *annotated)
        elif name in SCALARS and name not in OPAQUE_INPUT_TYPES:
            require(len(children) == 1 and annotated == (name, False), "literal type/arity mismatch")
            text = self.atom(children[0])
            if name == "Bool":
                require(text in {"true", "false"}, "invalid Bool literal")
                value = text == "true"
            elif name in STRING_TYPES:
                value = text
            elif name == "Double":
                value = double_literal(text)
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
            if name in ASCII_PREDICATES:
                # The physical expander reads the literal atom directly.
                require(len(children) == 2 and unhex(self.archive.expressions[children[1]]["content_hex"]) in STRING_TYPES,
                        "simple ILIKE requires a direct text literal")
            args = [operand(child) for child in children]
            if name == "==" and len(args) == 2 and all(a.signature == ("DyNumber", True) for a in args):
                result = dynumber_equal(*args)
            else:
                result = self.handlers[name](name, args)
            require(isinstance(result, Scalar), "scalar handler must return a typed Scalar")
        require(annotated is None or result.signature == annotated, f"{name} result annotation disagrees with its semantics")
        if result.type in ("Double", "Float"):
            self.uses_binary64 = True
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
        require(argument["kind"] == "Argument" and (argument["argument_index"] == 0 or
                (argument["argument_index"] == 65535 and argument["type"] is None)),
                "invalid row argument")
        return node, argument, node["children"][1]

    def row_members(self, body, argument):
        """Find reads of this parameter, requiring every use to select a named member."""
        require(body != argument, "whole-row lambda result")
        pending, seen = [body], set()
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            node = self.archive.expressions[current]
            args = node["children"]
            if argument in args:
                require(node["kind"] == "Callable" and unhex(node["content_hex"]) == "Member"
                        and len(args) == 2 and args[0] == argument, "unexpected whole-row argument use")
                yield self.atom(args[1]), node
            else:
                pending.extend(args)

    def checked_unwrap_type(self, dtype):
        return dtype in STRING_TYPES or dtype in INTEGER_TYPES or decimal.is_type(dtype)

    def _argument_columns(self, raw):
        """Decode a repeated lambda parameter type once per run of identical rows."""
        if self.carriers or self.repeated_keys or raw["kind"] != 3:
            return struct_type(raw, self.carriers, self.repeated_keys)
        # The read-only decoder shares byte-identical member lists. Only
        # reuse context-free signatures. Each lambda still binds its own
        # scope and checks its own references to stale columns below.
        items = raw["items"]
        if self._last_argument is None or self._last_argument[0] is not items:
            self._last_argument = items, struct_type(raw)
        return self._last_argument[1].copy()

    def _unused_member(self, consumer, node, argument, body):
        """Recognize a bare read from an old row parameter, or a copy of it.

        During initial lowering a pre-aggregation Map can retain a Member
        of the original named row. It has no binding in the IU schema.
        Never resolve it by spelling. Drop it only provisionally: every
        path must discard it at an explicit group, checked in operator().
        """
        if self.execution or body["kind"] != "Callable" or body["content_hex"] != b"Member".hex():
            return None
        inputs = body["children"]
        if len(inputs) != 2:
            return None
        source, field = inputs
        inherited = self.omitted_copies.get(self.archive.operators[consumer]["children"][0], {})
        if source == argument["id"] and not inherited:
            return None
        name = self.atom(field)
        if source == argument["id"] and name not in inherited:
            return None
        row = self.archive.expressions[source]
        self.safe(row)
        self.safe(body)
        require(row["kind"] == "Argument" and row["argument_index"] == 0 and row["type"] is not None,
                "discarded Map member must select a typed row argument")
        signature = struct_type(row["type"]).get(name)
        if source != argument["id"]:
            require(name not in self.archive.registry, "Member does not reference this lambda's row argument")
        else:
            require(inherited[name] == signature, "discarded Map alias changes its input type")
        require(signature is not None and body["type"] and node["type"]
                and scalar_type(body["type"]) == scalar_type(node["type"]) == signature,
                "discarded Map member has inconsistent types")
        return signature

    def expression(self, root, scope, consumer=None, projection=None):
        node, argument, body = self.lambda_body(root)
        if projection is not None:
            signature = self._unused_member(consumer, node, argument, self.archive.expressions[body])
            if signature is not None:
                self.omitted_copies.setdefault(consumer, {})[projection["output"]] = signature
                return None
        annotated = self._argument_columns(argument["type"]) if argument["type"] is not None else dict(scope)
        if argument["type"] is None and self.subplans.types:
            # Newly constructed lambdas sometimes precede ComputeTypes.
            # Bind only actual direct members of their own row parameter.
            for name, call in self.row_members(body, argument["id"]):
                if name in self.subplans.types:
                    annotated[name] = (scalar_type(call["type"]) if call["type"] is not None
                                       else self.subplans.types[name])
        elif argument["type"] is not None:
            # A captured prefix can precede type recomputation after a rewrite.
            # A stale column is harmless only when the lambda cannot observe it.
            stale = {name for name, signature in annotated.items()
                     if scope.get(name) != signature and name not in self.subplans.types}
            if stale:
                require(stale.isdisjoint(name for name, _ in self.row_members(body, argument["id"])),
                        "row argument annotation differs for a referenced input")
                annotated = {name: signature for name, signature in annotated.items() if name not in stale}
        if self.subplans.types:
            scope = self.subplans.scope(scope, annotated, consumer)
        require(annotated.items() <= scope.items(), "row argument annotation differs from input schema")
        # A rewrite may add unused inputs. Members can only read the parameter
        # of this lambda, with its own declared names and types.
        scope = annotated
        expression = self.archive.expressions[body]
        output = projection["output"] if projection is not None else None
        if (projection is not None and expression["kind"] == "Callable" and unhex(expression["content_hex"]) == "Member"
                and len(expression["children"]) == 2 and expression["children"][0] == argument["id"]):
            source = self.atom(expression["children"][1])
            if source in self.carriers:
                self.carriers[output] = self.carriers[source]
        if (consumer, output) in self.state_pads:
            logical = self.state_pads[consumer, output]
            self.safe(expression)
            require(unhex(expression["content_hex"]) == "Nothing" and len(expression["children"]) == 1
                    and column_type(expression["type"], output, self.carriers) == (logical, True),
                    "invalid AVG state padding")
            optional = self.archive.expressions[expression["children"][0]]
            self.safe(optional)
            item = f"Tuple<{decimal_states.sum_type(logical)},Uint64>"

            def descriptor_node(n, call, printed, arity):
                return (n["kind"] == "Callable" and unhex(n["content_hex"]) == call and len(n["children"]) == arity
                        and n["type"] and n["type"]["kind"] == 9 and n["type"]["text"] == printed)
            require(descriptor_node(optional, "OptionalType", f"Type<{item}?>", 1), "invalid AVG optional descriptor")
            pair = self.archive.expressions[optional["children"][0]]
            self.safe(pair)
            require(descriptor_node(pair, "TupleType", f"Type<{item}>", 2)
                    and [self.descriptor(c, require_annotation=True) for c in pair["children"]]
                    == [(decimal_states.sum_type(logical), False), ("Uint64", False)], "invalid AVG tuple descriptor")
            result = Scalar({"kind": "null", "type": logical}, logical, True)
        elif (projection is not None and expression["kind"] == "Callable" and unhex(expression["content_hex"]) == "Unwrap"
              and expression["children"]
              and unhex(self.archive.expressions[expression["children"][0]]["content_hex"]) in {"Member", "Concat"}):
            self.safe(expression)
            require(len(expression["children"]) in (1, 2), "Unwrap requires a value and optional literal message")
            value = self.scalar(expression["children"][0], argument["id"], scope)
            checked_double = value.type == "Double" and (self.explicit_rows or self.endpoint and self.uses_binary64)
            require(value.nullable and (self.checked_unwrap_type(value.type) or checked_double),
                    "expected a supported nullable value for checked Unwrap")
            if len(expression["children"]) == 2:
                message = self.scalar(expression["children"][1], argument["id"], scope)
                require(message.expression["kind"] == "literal" and message.signature == ("String", False),
                        "Unwrap message must be a String literal")
            require(expression["type"] is None or scalar_type(expression["type"]) == (value.type, False),
                    "Unwrap result annotation differs from the stored value")
            projection.update(error_on_null=True, require_total=True)
            result = Scalar(value.expression, value.type, False)
        elif (projection is not None and expression["kind"] == "Callable"
                and unhex(expression["content_hex"]) == "Ensure"):
            self.safe(expression)
            require(len(expression["children"]) == 3, "Ensure needs a value, predicate and message")
            value, guard, message = [self.scalar(child, argument["id"], scope) for child in expression["children"]]
            require((expression["type"] is None or value.signature == scalar_type(expression["type"])) and value.expression["kind"] == "column"
                    and guard.signature == ("Bool", False) and guard.expression["kind"] == "lte"
                    and guard.expression["left"]["kind"] == "column"
                    and guard.expression["right"] == {"kind": "literal", "type": "Uint64", "value": 1}
                    and message.expression == {"kind": "literal", "type": "String", "value": "Scalar subquery returned more than one row"},
                    "unreviewed Ensure projection")
            count = guard.expression["left"]["column"]
            require(scope[count] == ("Uint64", False), "Ensure cardinality guard must read non-null Uint64")
            projection["require_at_most_one"] = count
            result = value
        else:
            result = self.scalar(body, argument["id"], scope)
        if node["type"] is not None:
            require(column_type(node["type"], output, self.carriers) == result.signature, "lambda result annotation differs from body")
        return result

    def _check_empty_result(self, source_root, hints):
        """Distinguish a real zero-column result from a missing output map."""
        require(source_root is not None and not hints, "empty projection needs a typed zero-column Root")
        root = self.archive.expressions[source_root]
        self.safe(root)
        require(root["kind"] == "Callable" and unhex(root["content_hex"]) == "KqpOpRoot"
                and len(root["children"]) == 2 and row_type(root["type"]) == {}
                and root["type"]["text"] == "List<Struct<>>", "expected an empty Struct result")
        columns = self.archive.expressions[root["children"][1]]
        self.safe(columns)
        require(columns["kind"] == "List" and not columns["children"], "expected an empty native result list")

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
        # TopSort inherits the old Limit lambda after pruning. Its parameter
        # can retain columns dropped from the input; this literal has no free IU.
        require(argument["type"] is None or argument["type"]["kind"] == 3, "count argument must be a row")
        text = self.atom(body["children"][0])
        require(re.fullmatch(r"[0-9]{1,20}", text) and int(text) < 1 << 64, "invalid Uint64 count")
        return {"kind": "literal", "type": "Uint64", "value": int(text)}

    def join(self, node, left, right):
        fields = node["fields"]
        required = {"keys", "predicates", "join_kind", "preserve_input_order"}
        if fields.get("join_kind") == "LeftMark":
            required.update(("mark_keys", "mark_output"))
        keys(fields, required, {"use_block_hash_join"})
        if "use_block_hash_join" in fields:
            require(self.execution is not None, "physical join selection on a logical operator")
            boolean(fields["use_block_hash_join"])
        require(fields["preserve_input_order"] is False, "join evaluation dependency is unsupported")
        native_kind = string(fields["join_kind"])
        require(native_kind in JOIN_KINDS or native_kind == "LeftMark", f"unsupported join kind {native_kind}")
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
        if node["id"] in self.unstaged_joins:
            obligation = cbo.check_join(node, left, right, self.archive.raw.get("join_settings", {}))
            if obligation:
                self.unstaged_obligation = obligation
        if native_kind == "LeftMark":
            require(not predicates, "mark joins cannot have residual filters")
            mark_keys = array(fields["mark_keys"])
            for key in mark_keys:
                keys(key, {"left", "right", "equal_nulls"})
            if self.execution is not None:
                require(fields.get("use_block_hash_join") is True, "mark join requires captured BlockHashJoin selection")
            return {"op": "mark_join", "left": node["children"][0], "right": node["children"][1],
                    "keys": key_pairs, "mark_keys": mark_keys, "output": string(fields["mark_output"])}
        if self.execution is not None and (predicates or any(key["equal_nulls"] for key in key_pairs)):
            # Only BlockHashJoin implements residual lambdas and null-equal keys.
            # In particular the narrow Cross FlatMap builds an unfiltered product.
            require(fields.get("use_block_hash_join") is True, "join predicate requires captured BlockHashJoin selection")
        require(native_kind != "Cross" or not key_pairs, "Cross join with equality keys")
        # RBO retains residual filters on a keyless product until filter inlining.
        kind = "inner" if native_kind == "Cross" and predicates else JOIN_KINDS[native_kind]
        return {"op": "join", "left": node["children"][0], "right": node["children"][1],
                "kind": kind, "keys": key_pairs, "predicate": predicate}

    def integral_avg_argument(self, producer, field, schema):
        """Recover a retained integer when AVG would perform this same conversion."""
        node = self.nodes[producer]
        if node["op"] != "project":
            return None
        columns = {c["output"]: c["expression"] for c in node["columns"]}
        cast = columns[field]
        if cast["kind"] != "cast_double" or cast["arg"]["kind"] != "column" or cast["source_type"] not in INTEGER_TYPES:
            return None
        name = cast["arg"]["column"]
        if (columns.get(name) == {"kind": "column", "column": name}
                and schema[name] == (cast["source_type"], cast["nullable"])
                and schema[field] == ("Double", cast["nullable"])):
            return name
        return None

    def analytical(self, node, sources, schema):
        kind = node["kind"]
        fields = node["fields"]
        children = node["children"]
        if kind == "Join":
            return self.join(node, *sources)
        if kind == "DependentJoin":
            self.roles(node, set())
            consumers = {c for d in self.subplans.descriptors.values() for c in d["consumers"]}
            result, wrappers = relational.dependent_join(node, self.nodes, self.schemas, self.archive.registry,
                                                         consumers, self.internal_node)
            self.templates.update(wrappers)
            return result
        if kind == "AddDependencies":
            keys(fields, {"dependencies"})
            self.roles(node, set())
            captured = array(fields["dependencies"])
            require(captured, "AddDependencies needs a nonempty capture list")
            scope = dict(sources[0])
            input_id = children[0]
            for index, item in enumerate(captured):
                keys(item, {"local", "outer", "type"})
                local, outer = string(item["local"]), string(item["outer"])
                require(local in self.archive.registry and outer in self.archive.registry and local not in scope,
                        "invalid AddDependencies binding")
                name, nullable = scalar_type(item["type"])
                scope[local] = name, nullable
                binding = {"op": "outer_bind", "input": input_id, "dependency": outer, "output": local,
                           "type": name, "nullable": nullable}
                if index + 1 != len(captured):
                    input_id = self.internal_node(binding, dict(scope))
            require(scope == schema, "AddDependencies output differs from its capture types")
            return binding
        if kind == "TableLookup":
            keys(fields, {"table_identity", "sys_view_hex", "strategy", "allow_null_keys", "keys_from_input_lookup",
                          "columns", "keys", "join_kind", "residual_keys", "prefix", "source_read"})
            roles = self.roles(node, {"table", "filter"})
            require(roles["filter"] is None and type(fields["strategy"]) is int and fields["strategy"] == 0
                    and fields["allow_null_keys"] is False and fields["keys_from_input_lookup"] is False
                    and fields["prefix"] is None and fields["join_kind"] == "" and fields["sys_view_hex"] == ""
                    and not array(fields["residual_keys"]), "unsupported TableLookup strategy or filter")
            target = string(fields["table_identity"])
            probe = self.archive.operators[children[0]]
            if probe["kind"] == "Filter":
                probe = self.archive.operators[probe["children"][0]]
            require(probe["kind"] == "Read" and self.tables[probe["fields"]["table_identity"]].get("derived_from") == target,
                    "TableLookup probe must read a synchronous index of the target")
            # SourceRead records the source that index selection replaced. LookupRows
            # executes the captured probe and key bindings, never its source provenance.
            mapped = []
            for key in array(fields["keys"]):
                keys(key, {"input", "column_hex"})
                mapped.append({"input": string(key["input"]), "source": unhex(key["column_hex"])})
            columns = [{"output": iu, "source": unhex(self.archive.registry[iu]["column_hex"])}
                       for iu in array(fields["columns"])]
            return {"op": "point_lookup", "input": children[0], "table": target, "keys": mapped, "columns": columns}
        if kind == "GroupingSets":
            self.roles(node, set())
            template = self.nodes[children[0]]
            self.templates.add(children[0])
            return relational.grouping_sets(node, template, self.schemas[template["input"]], sources[0],
                                            schema, self.internal_node)
        if kind in {"Window", "Replicate"}:
            self.roles(node, set())
            if kind == "Window":
                result = relational.window(node, sources[0], staged=self.execution is not None,
                                           explicit_rows=self.explicit_windows)
                if any(c["expression"].get("type") == "Double" for c in result["columns"]):
                    self.uses_binary64 = True
                return result
            return relational.replicate(node, sources[0], self.archive.registry)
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
            if node["id"] in self.external_sources:
                return self.external_sources[node["id"]]
            keys(fields, set())
            roles = self.roles(node, {"input"})
            if self.execution is not None and roles["input"] is not None:
                return table_parameters.lower_source(self, node, row_type)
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
                require(trait["function"] in {"count", "sum", "min", "max", "distinct", "avg", "some", "variance_1_1"},
                        f"unreviewed aggregate function {trait['function']!r}")
                output_type, nullable = schema[output]
                semantic_trait = {**trait, "type": output_type, "nullable": nullable}
                if trait["function"] in {"sum", "min", "max"} and output_type == "Double":
                    require((self.execution is None or phase in {"Intermediate", "Final"}) and not fields["distinct_all"]
                            and (not trait["unwrap"] or phase == "Final" and fields["keys"]),
                            "expected a complete or phased Double reduction")
                    self.uses_binary64 = True
                if trait["function"] in {"avg", "variance_1_1"}:
                    source = sources[0].get(trait["input"])
                    final_source = self.avg_sources.get((node["id"], output))
                    require(source and phase in {"Undefined", "Intermediate", "Final"}, "expected a reviewed aggregate input")
                    if trait["function"] == "avg" and source[0] == "Double" and phase == "Undefined":
                        # DISTINCT would discard equal rounded values before
                        # averaging. Different source integers can round alike.
                        require(self.execution is None and not trait["unwrap"]
                                and not fields["distinct_all"], "expected complete logical AVG of Double")
                        name = None if trait["distinct"] else self.integral_avg_argument(children[0], trait["input"], sources[0])
                        if name is not None:
                            semantic_trait["input"] = name
                            source = sources[0][name]
                    if phase == "Final":
                        if trait["function"] == "variance_1_1":
                            producer = self.nodes[children[0]]
                            matches = [t for t in producer.get("aggregates", ()) if t["output"] == trait["input"]]
                            require(producer["op"] == "aggregate" and producer["phase"] == "intermediate"
                                    and len(matches) == 1 and matches[0]["function"] == "stddev_samp",
                                    "Final variance needs the matching Intermediate Welford state")
                            state = matches[0]["state"]
                            source = (state["source_type"], state["nullable"])
                        else:
                            require(is_decimal_type(source[0]) or final_source, "expected a reviewed Final AVG state")
                            source = final_source or source
                    if trait["function"] == "variance_1_1":
                        require(not trait["unwrap"] and not fields["distinct_all"],
                                "unsupported variance modifiers")
                        if trait["distinct"]:
                            require(self.execution is None and phase == "Undefined" and (source[0] in INTEGER_TYPES or source[0] == "Double")
                                    and len(fields["traits"]) == 1,
                                    "DISTINCT variance needs one logical integer or Double reduction")
                        self.uses_binary64 = True
                        semantic_trait.update(function="stddev_samp", state={
                            "kind": "binary64_variance_v1",
                            "source_type": source[0], "nullable": source[1], "mean_type": "Double",
                            "count_type": "Double", "m2_type": "Double"})
                    elif is_decimal_type(source[0]):
                        semantic_trait["state"] = {"sum_type": decimal.sum_type(source[0]),
                                                   "count_type": "Uint64", "nullable": source[1]}
                    elif source[0] == "Double":
                        require((self.execution is None or phase in {"Intermediate", "Final"}) and not fields["distinct_all"]
                                and (not trait["unwrap"] or phase == "Final" and fields["keys"]),
                                "expected a complete or phased AVG of Double")
                        self.uses_binary64 = True
                        semantic_trait["state"] = {"kind": "binary64_average_v1", "source_type": "Double",
                                                   "sum_type": "Double", "count_type": "Uint64", "nullable": source[1]}
                    else:
                        require(source[0] in INTEGER_TYPES and (not trait["distinct"] or phase == "Undefined") and
                                (not trait["unwrap"] or (final_source and fields["keys"]))
                                and not fields["distinct_all"], "unsupported AVG input or modifiers")
                        self.uses_binary64 = True
                        semantic_trait["state"] = {
                            "kind": "integral_double_v1", "source_type": source[0],
                            "sum_type": "Double", "count_type": "Uint64", "nullable": source[1],
                            "exact_when_count_at_most": 2}
                traits.append(semantic_trait)
            aggregate = {**result, "op": "aggregate", "keys": array(fields["keys"]), "aggregates": traits,
                         "distinct_all": boolean(fields["distinct_all"])}
            if _key_only_group(fields):
                aggregate["keys"] = list(dict.fromkeys(aggregate["keys"]))
            checked = set()
            if phase == "Final" and aggregate["keys"]:
                for trait in traits:
                    if trait["unwrap"]:
                        require(trait["function"] in {"min", "max", "sum", "avg"} and not trait["distinct"]
                                and sources[0][trait["input"]][1] and trait["nullable"],
                                "unsupported grouped aggregate Unwrap")
                        trait["unwrap"] = False
                        checked.add(trait["output"])
            if checked:
                # The physical builder unwraps each grouped result. Require proof
                # that every emitted group has a value before using non-null types.
                grouped = self.internal_node(aggregate, schema)
                self.stage_expansions[node["id"]] = [grouped]
                columns = [{"output": name, "expression": {"kind": "column", "column": name},
                            **({"error_on_null": True, "require_total": True} if name in checked else {})}
                           for name in schema]
                return {"op": "project", "input": grouped, "columns": columns, "ordered": True}
            return aggregate
        if kind == "Limit":
            keys(fields, {"phase"})
            roles = self.roles(node, {"count", "offset"})
            return {**result, "op": "limit", "count": self.count(roles["count"], sources[0]),
                    "offset": None if roles["offset"] is None else self.count(roles["offset"], sources[0])}
        keys(fields, {"phase", "order"})
        roles = self.roles(node, {"limit"})
        require((roles["limit"] is not None) == (kind == "TopSort"), "sort kind and limit disagree")
        return {**result, "op": "sort", "order": relational.sort_order(fields["order"], sources[0]),
                "limit": self.count(roles["limit"], sources[0]) if kind == "TopSort" else None}

    def _checked_inputs(self, node_id, child, columns, source, schema):
        """Materialize computed Unwrap arguments in the same row and stage."""
        values = []
        intermediate = dict(source)
        for column in columns:
            if not column.get("error_on_null") or column["expression"]["kind"] == "column":
                continue
            # Map outputs are fresh and siblings see only the original row.
            # Keep the optional value until the explicit check above it.
            name = column["output"]
            values.append({"output": name, "expression": column["expression"]})
            intermediate[name] = (schema[name][0], True)
            column["expression"] = {"kind": "column", "column": name}
        if not values:
            return child
        require(all(node_id not in sub["consumers"] for sub in self.subplans.descriptors.values()),
                "computed Unwrap cannot move a subplan call across its registered consumer")
        copies = [relational.column(name, name) for name in source]
        producer = self.internal_node({"op": "project", "ordered": True, "input": child,
                                       "columns": copies + values}, intermediate)
        self.stage_expansions[node_id] = [producer]
        return producer

    def internal_node(self, semantic, schema):
        while True:
            node_id = f"internal_{self.next_internal}"
            self.next_internal += 1
            if node_id not in self.archive.operators:
                break
        require(len(self.nodes) < MAX_NODES, "expanded operator budget exceeded")
        self.nodes[node_id] = {**semantic, "id": node_id}
        self.schemas[node_id] = schema
        return node_id

    def json_read(self, node_id, semantic, schema, projection):
        """Only stored fields enter the scan. The program supplies the remaining outputs."""
        values, predicate = projection
        if predicate is None and semantic.get("predicate_columns"):
            # Retain reserved bindings so scan validation checks their catalog identities.
            predicate = {"kind": "literal", "type": "Bool", "value": True}
        columns = [c for c in semantic["columns"] if c["output"] in schema]
        scan = self.internal_node({**semantic, "columns": columns, "predicate": predicate}, schema)
        if self.execution is not None:
            self.stage_expansions[node_id] = [scan]
            if node_id in self.read_directions:
                self.read_directions[scan] = self.read_directions.pop(node_id)
        project = {"id": node_id, "op": "project", "input": scan, "ordered": True,
                   "columns": [{"output": name, "expression": value.expression} for name, value in values.items()]}
        return project, {name: value.signature for name, value in values.items()}

    def routed_olap(self, node, semantic, schema, direction):
        """An OLAP program can filter input rows or project a storage value."""
        roles = self.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
        projection = None
        if roles["olap_filter"] is not None:
            # The physical Read annotation is the output. The input
            # signature must come from the captured storage catalog.
            table = self.tables.get(semantic["table"])
            require(table is not None, "read table absent from catalog")
            catalog = {c["name"]: (c["type"], c["nullable"]) for c in table["columns"]}
            source = {c["output"]: catalog[c["source"]] for c in semantic["columns"] if c["source"] in catalog}
            outputs = [c["output"] for c in semantic["columns"]]
            projection = olap_json_projection(self, node, roles["olap_filter"], source, outputs)
            require(projection is not None or len(source) == len(outputs), "unbound storage read output")
        if projection is not None:
            require(not node["fields"]["has_range_info"] and "native_range" not in semantic
                    and semantic.get("predicate") is None and roles["ranges"] is None and roles["literal_range"] is None
                    and (direction or (roles["limit"] is None and semantic["pushed_limit"] is None)),
                    "storage JSON projection requires a full or ordered read")
            return self.json_read(node["id"], semantic, source, projection)
        predicate = olap_filter(self, node, schema)
        if predicate["kind"] == FILTER_INIT_ERROR:
            _failing_filter(semantic)
            return semantic, schema
        residual = semantic.get("predicate")
        semantic["predicate"] = predicate if residual is None else {"kind": "and", "args": [residual, predicate]}
        return semantic, schema

    def _checked_storage_read(self, node):
        """Check the execution record against ExportStorageRead before interpreting it.

        ExportReadPredicate emits one inline test per non-deferred range or
        OLAP program, in that order. The two markers delegate only the named
        work to this reader. Scan errors arise here from checked expressions.
        """
        fields = node["fields"]
        wire = self.execution["reads"][node["id"]]
        keys(wire, {"id", "op", "table", "storage", "columns", "pushed_limit"},
             {"predicate", "predicate_columns", "native_range", "native_olap_filter", "native_sort_direction"})
        storage = uint(fields["storage_type"])
        require(wire["id"] == node["id"] and wire["op"] == "scan" and wire["table"] == fields["table_identity"]
                and storage in (1, 2) and wire["storage"] == ("row" if storage == 1 else "column"),
                "physical read disagrees with captured storage")
        require(wire["columns"] == [{"source": unhex(c["column_hex"]), "output": c["id"]}
                                    for c in fields["columns"]], "physical read columns disagree")
        roles = self.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
        ranged = boolean(fields["has_range_info"])
        olap = roles["olap_filter"] is not None
        require(ranged or (roles["ranges"] is None and roles["literal_range"] is None),
                "range predicate without range information")
        require(not olap or storage == 2, "OLAP predicate requires a column read")
        deferred_range = "native_range" in wire
        deferred_olap = "native_olap_filter" in wire
        require(not deferred_range or ranged and wire["native_range"] is True, "invalid native range reference")
        require(not deferred_olap or olap and wire["native_olap_filter"] is True, "invalid native OLAP filter reference")
        inline = (ranged and not deferred_range) + (olap and not deferred_olap)
        predicate = wire.get("predicate")
        require((predicate is not None) == bool(inline), "inconsistent physical read predicate coverage")
        if inline == 2:
            require(isinstance(predicate, dict) and predicate.get("kind") == "and"
                    and len(array(predicate.get("args"))) == 2, "expected both physical read predicates")
        # A later Filter can add error_on_nonempty. Never change the native
        # bytes' in-memory representation or a second lowering of those bytes.
        return dict(wire), roles

    def operator(self, node_id):
        if node_id in self.schemas:
            return self.schemas[node_id]
        node = self.archive.operators[node_id]
        self.reachable.add(node_id)
        kind = node["kind"]
        if self.execution is None:
            logical = node["complete"] or node_id in self.unstaged_filtered_reads or node_id in self.external_sources
            require(node["stage_id"] is None and (node_id in self.unstaged_joins or
                    logical and not node["physical_properties_present"]),
                    "incomplete or physically assigned operator")
        else:
            require(kind in {"Root", "Read", "EmptySource", "Map", "Filter", "Join", "Aggregate", "Window", "Replicate",
                             "Sort", "TopSort", "Limit", "UnionAll", "TableLookup", "TableLookupJoin", "IndexLookupJoin"},
                    f"unsupported physical operator {kind}")
        require(kind in NATIVE_KINDS, f"unsupported native operator {kind}")
        require(node["native_kind"] == NATIVE_KINDS[kind], "native operator kind/name disagree")
        children = node["children"]
        if kind == "UnionAll":
            require(len(children) >= 2, "UnionAll needs at least two inputs")
        elif kind != "CBOTree":
            arity = {"Read": 0, "EmptySource": 0, "Join": 2, "DependentJoin": 2}.get(kind, 1)
            require(len(children) == arity, f"invalid {kind} child count")
        if kind == "GroupingSets":
            # A broken template can leave the entire subtree untyped.
            # Diagnose the lost definition before trying to infer its inputs.
            require(self.archive.operators[children[0]]["kind"] == "Aggregate",
                    "GroupingSets requires an Aggregate template")
        sources = [self.operator(child) for child in children]
        source = sources[0] if sources else None
        fields = node["fields"]
        self.carriers = {name: logical for child in children for name, logical in self.tuple_outputs[child].items()}
        self.carriers.update(self.carrier_definitions.get(node_id, {}))
        self.repeated_keys = set().union(*(self.repeated_outputs.get(child, ()) for child in children))
        pending = set().union(*(self.pending_map_outputs.get(child, ()) for child in children))
        if pending and kind != "Join":
            require(kind == "Map" and pending <= {d["output"] for d in fields["definitions"]},
                    "Join has unexplained stale output columns")
            pending.clear()
        for child in children:
            omitted = self.omitted_copies.get(child)
            if not omitted:
                continue
            if kind == "Map":
                self.omitted_copies[node_id] = omitted.copy()
            else:
                require(kind == "Aggregate" and fields["phase"] == "Undefined" and not fields["distinct_all"]
                        and omitted.keys().isdisjoint(fields["keys"])
                        and all(t["input"] not in omitted for t in fields["traits"]),
                        "unbound Map member must be discarded by an explicit aggregate")
        if kind == "Aggregate" and _key_only_group(fields):
            counts = Counter(array(fields["keys"]))
            self.repeated_keys.update(k for k, n in counts.items() if n > 1 and k in source)
        if kind == "TableLookupJoin":
            semantic, schema = lookup.target_scan(self, node, source)
        elif kind == "IndexLookupJoin":
            semantic = lookup.join(self, node)
            schema = row_type(node["type"])
        elif kind == "Read" and self.execution is not None:
            semantic, roles = self._checked_storage_read(node)
            schema = row_type(node["type"])
            direction = uint(fields["sort_direction"])
            require(direction in (0, 1, 2) and uint(semantic.get("native_sort_direction", 0)) == direction
                    and ("native_sort_direction" in semantic) == bool(direction),
                    "physical read sort direction differs from native operator")
            if "require_sorted_read" in fields:
                require(fields["require_sorted_read"] is True and direction, "invalid sorted-read requirement")
            if direction:
                semantic.pop("native_sort_direction")
                if semantic["storage"] == "column":
                    self.read_directions[node_id] = direction
            limit = self.scalar(roles["limit"], None, {}).expression if roles["limit"] is not None else None
            require(limit == semantic["pushed_limit"], "physical read limit differs from native expression")
            if semantic.get("predicate") is not None:
                if semantic.get("storage") == "row" and roles["literal_range"] is not None and "native_range" not in semantic:
                    check_inline_row_range(semantic["predicate"])
                semantic = {**semantic, "predicate": storage_predicate(semantic["predicate"], schema)}
            if "native_olap_filter" in semantic:
                del semantic["native_olap_filter"]
                semantic, schema = self.routed_olap(node, semantic, schema, direction)
            if "native_range" in semantic:
                require(semantic["table"] in self.tables, "invalid native range reference")
                del semantic["native_range"]
                ranges = storage_range(self, node, semantic, self.tables[semantic["table"]]).bind(semantic)
                residual = semantic.get("predicate")
                semantic["predicate"] = ranges if residual is None else {"kind": "and", "args": [ranges, residual]}
            if direction and semantic.get("storage") == "row":
                semantic = ordered_row_read(self, semantic, schema, direction)
            elif node_id in self.read_directions:
                prefix = ordered_column_prefix(self, semantic, schema, direction)
                if prefix is not None:
                    del self.read_directions[node_id]
                    semantic = prefix
        elif kind == "Read":
            filtered = node_id in self.unstaged_filtered_reads
            ranged = boolean(fields["has_range_info"])
            if not (filtered and ranged):
                keys(fields, {"storage_type", "sort_direction", "table_identity", "columns", "has_range_info"})
            require(type(fields["storage_type"]) is int and fields["storage_type"] in {1, 2}, "unreviewed storage type")
            require(type(fields["sort_direction"]) is int and fields["sort_direction"] == 0,
                    "ordered native reads need a separate contract")
            roles = self.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
            if filtered:
                # OriginalPredicate is diagnostic. storage_range checks which
                # source actually consumes GetRanges(), including overrides.
                require((fields["storage_type"] == 2 or ranged) and roles["limit"] is None and "require_sorted_read" not in fields
                        and ranged == (roles["ranges"] is not None) and (ranged or roles["literal_range"] is None)
                        and (ranged or roles["olap_filter"] is not None), "unsupported unstaged storage read")
            else:
                require(not ranged and all(roles[key] is None for key in roles if key != "table"),
                        "unexpected pushdown on a complete base read")
            table = self.tables.get(fields["table_identity"])
            require(table is not None, "read table absent from catalog")
            catalog_columns = {column["name"]: column for column in table["columns"]}
            columns = []
            schema = {}
            unbound = set()
            for item in array(fields["columns"]):
                keys(item, {"id", "column_hex"})
                name = unhex(item["column_hex"])
                require(item["id"] in self.archive.registry and item["id"] not in schema
                        and item["id"] not in unbound, "invalid read IU")
                require(self.archive.registry[item["id"]]["column_hex"] == item["column_hex"], "read registry column differs")
                columns.append({"source": name, "output": item["id"]})
                if name not in catalog_columns:
                    require(filtered and not ranged, "read column absent from catalog")
                    unbound.add(item["id"])
                    continue
                column = catalog_columns[name]
                require(supported_type(column["type"]) and type(column["nullable"]) is bool, "unreviewed read column type")
                schema[item["id"]] = column["type"], column["nullable"]
            first = {}
            for item in columns:
                first.setdefault(item["source"], item["output"])
            semantic = {"id": node_id, "op": "scan", "table": table["name"], "columns": columns, "pushed_limit": None,
                        "storage": "row" if fields["storage_type"] == 1 else "column"}
            if filtered:
                require(len(first) == len(columns), "filtered read needs distinct storage column bindings")
                predicates = []
                if ranged:
                    hidden = [{"source": key, "output": f"$rbo_scan_predicate_{i}"} for i, key in
                              enumerate(table.get("primary_key", [])[:uint(fields["range_used_prefix_len"])]) if key not in first]
                    if hidden:
                        semantic["predicate_columns"] = hidden
                    predicates.append(storage_range(self, node, semantic, table).bind(semantic))
                root = roles["olap_filter"]
                projection = None
                if root is not None and not ranged:
                    projection = olap_json_projection(self, node, root, schema, [c["output"] for c in columns])
                require(projection is not None or not unbound, "unbound storage read output")
                if projection is not None:
                    semantic, schema = self.json_read(node_id, semantic, schema, projection)
                elif root is not None:
                    predicate = olap_filter(self, node, schema)
                    if predicate["kind"] == FILTER_INIT_ERROR:
                        require(not predicates, "failing initializer cannot follow a range")
                        _failing_filter(semantic)
                    else:
                        predicates.append(predicate)
                if predicates:
                    semantic["predicate"] = predicates[0] if len(predicates) == 1 else {"kind": "and", "args": predicates}
            if len(first) != len(columns):
                unique = [{"source": name, "output": iu} for name, iu in first.items()]
                scan = self.internal_node({**semantic, "columns": unique}, {iu: schema[iu] for iu in first.values()})
                semantic = {"id": node_id, "op": "project", "input": scan, "ordered": True,
                            "columns": [relational.column(item["output"], first[item["source"]]) for item in columns]}
        elif kind == "Filter":
            keys(fields, {"partially_pushed_down"})
            if boolean(fields["partially_pushed_down"]):
                require(self.execution is not None or children[0] in self.unstaged_filtered_reads,
                        "partially pushed filters require the captured storage predicate")
            roles = self.roles(node, {"predicate"})
            predicate = self.expression(roles["predicate"], source, node_id)
            require(predicate.type == "Bool", "filter predicate must be Bool")
            schema = dict(source)
            test = predicate.expression
            if test["kind"] == FILTER_INIT_ERROR:
                # The read now has only two possible outcomes, empty or
                # error. Keep the original Filter in the execution graph.
                _failing_filter(self.nodes[children[0]])
                test = {"kind": "literal", "type": "Bool", "value": False}
            semantic = {"id": node_id, "op": "filter", "input": children[0], "predicate": test}
        elif kind == "Map":
            keys(fields, {"definitions", "need_to_push"})
            boolean(fields["need_to_push"])
            self.roles(node, set())
            schema = dict(source)
            columns = [{"output": name, "expression": {"kind": "column", "column": name}} for name in source]
            for definition in array(fields["definitions"]):
                keys(definition, {"output", "expression"})
                output = string(definition["output"])
                require(output in self.archive.registry and output not in schema
                        and output not in self.omitted_copies.get(node_id, {}), "Map definition requires a fresh IU")
                require(definition["expression"] in self.archive.expressions, "dangling Map definition")
                projection = {"output": output}
                value = self.expression(definition["expression"], source, node_id, projection)
                if value is None:
                    continue
                projection["expression"] = value.expression
                columns.append(projection)
                schema[output] = value.signature
            if node_id in self.omitted_copies:
                require(node["type"] and node_id not in self.subplans.roots and all(
                    self.omitted_copies[node_id].keys().isdisjoint([s["binding"], s["result"], *s["tuple"], *s["dependencies"]])
                    for s in self.raw["subplans"]), "discarded Map field crosses a subplan boundary")
            require(columns, "empty Map projection is outside this adapter")
            child = self._checked_inputs(node_id, children[0], columns, source, schema)
            semantic = {"id": node_id, "op": "project", "input": child, "columns": columns, "ordered": self.endpoint}
        elif kind == "Root":
            require(node_id == self.raw["root"], "nested Root is unsupported")
            keys(fields, {"columns", "query_columns_hex"})
            roles = self.roles(node, {"source_root"})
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
            if not columns:
                self._check_empty_result(roles["source_root"], fields["query_columns_hex"])
                # Every occurrence of () becomes one occurrence of (true).
                # The private name cannot collide with any result[index]:label.
                schema["unit[]"] = ("Bool", False)
                columns.append({"output": "unit[]", "expression": {"kind": "literal", "type": "Bool", "value": True}})
            semantic = {"id": node_id, "op": "project", "input": children[0], "columns": columns, "ordered": True}
        elif kind == "CBOTree":
            self.roles(node, set())
            packed = relational.packed_root(node, self.archive.operators)
            schema = self.operator(packed)
            pending = self.pending_map_outputs.get(packed, set()).copy()
            self.carriers = dict(self.tuple_outputs[packed])
            semantic = {"id": node_id, "op": "project", "input": packed, "ordered": True,
                        "columns": [relational.column(name, name) for name in schema]}
        else:
            if kind in {"Limit", "Sort", "TopSort"}:
                schema = dict(source)
            elif node["type"] is None:
                schema = relational.infer_row(node, sources, self.archive.registry)
            else:
                schema = row_type(node["type"], self.carriers, self.repeated_keys)
            require(schema.keys() <= self.archive.registry.keys(), f"{kind} has an unregistered output IU")
            semantic = {"id": node_id, **self.analytical(node, sources, schema)}
        if kind not in {"Root", "TableLookupJoin"} and node["type"] is not None:
            recorded = row_type(node["type"], self.carriers, self.repeated_keys)
            if node_id in self.omitted_copies:
                for name, signature in self.omitted_copies[node_id].items():
                    require(recorded.pop(name, None) == signature, "discarded Map field differs from its annotation")
            if kind == "Join" and fields["join_kind"] == "LeftMark":
                require(recorded == relational.infer_row(node, sources, self.archive.registry),
                        "mark join must add exactly one Optional<Bool> to the left input")
            elif kind == "Join" and self.execution is None and (extra := recorded.keys() - sources[0].keys() - sources[1].keys()):
                # After moving a Map above the join, its outputs can linger
                # in the join annotation until the next type pass. None of
                # those fields exists in either input. Check every live
                # field and require the Map above this (possibly packed)
                # join tree to define the missing IUs.
                pending.update(extra)
                schema = {k: v for k, v in recorded.items() if k not in extra}
                require(schema == relational.infer_row(node, sources, self.archive.registry),
                        "Join live fields differ from derived schema")
            elif kind in {"Map", "Filter", "Limit", "Sort", "TopSort"}:
                # A pre-ComputeTypes parent can retain a narrower input row
                # after subplan inlining. These operators transport all input IUs.
                require(recorded.items() <= schema.items() and schema.keys() - recorded.keys() <= source.keys(),
                        f"{kind} native output annotation differs from derived schema")
            else:
                require(recorded == schema, f"{kind} native output annotation differs from derived schema")
        require(len(self.nodes) < MAX_NODES, "expanded operator budget exceeded")
        self.nodes[node_id] = semantic
        self.tuple_outputs[node_id] = {name: self.carriers[name] for name in schema if name in self.carriers}
        self.schemas[node_id] = schema
        self.repeated_outputs[node_id] = self.repeated_keys.intersection(schema)
        self.pending_map_outputs[node_id] = pending
        return schema

    def routed_graph(self, graph):
        routed = self.execution["graph"]
        ids = graph["stage_ids"]
        require(len(ids) == len(set(ids)) == len(routed["stages"]), "inconsistent native stage membership")
        stage_ids = {f"s{i}": value for i, value in enumerate(ids)}
        kinds = {"map": "Map", "broadcast": "Broadcast", "merge": "Merge",
                 "union_all": "UnionAll", "hash_shuffle": "HashShuffle", "stream_lookup": "StreamLookup"}
        hashes = {"HashV1": 0, "HashV2": 2, "ColumnShardHashV1": 1}

        def captured(edge):
            return (edge["from"], edge["to"], edge["output_index"], edge["kind"],
                    tuple(edge.get("keys", ())), edge.get("hash_function"), edge.get("use_spilling"))

        def routed_edge(edge):
            return (stage_ids[edge["producer"]], stage_ids[edge["consumer"]], edge["producer_output"],
                    kinds[edge["kind"]], tuple(edge.get("keys", ())), hashes.get(edge.get("hash_function")),
                    edge.get("use_spilling"))

        require(Counter(map(captured, graph["connections"])) == Counter(map(routed_edge, routed["edges"])),
                "native stage connections disagree with execution routes")
        stages = []
        members = []
        for index, stage in enumerate(routed["stages"]):
            require(stage["id"] == f"s{index}", "unexpected routed stage ID")
            expanded = []
            for name in stage["nodes"]:
                op = self.archive.operators[name]
                owner = self.archive.operators[op["children"][0]] if op["kind"] == "Root" else op
                require(owner["stage_id"] == ids[index], "native stage differs from routed membership")
                members.append(name)
                expanded.extend(self.stage_expansions.get(name, ()))
                expanded.append(name)
            ports = {name for name in stage["nodes"] if self.archive.operators[name]["kind"] == "Replicate"}
            if ports:
                for output in stage["outputs"]:
                    sink = self.archive.operators[output["node"]]
                    if (sink["kind"] == "Filter" or
                            sink["kind"] == "Aggregate" and sink["fields"]["phase"] == "Intermediate"):
                        sink = self.archive.operators[sink["children"][0]]
                    require(sink["id"] in ports and sink["fields"]["index"] == uint(output["index"]),
                            "stage output differs from native Replicate port")
                    ports.remove(sink["id"])
                require(not ports, "missing native Replicate port")
            stages.append({**stage, "nodes": expanded})
        require(len(members) == len(set(members)) and set(members) == self.reachable,
                "incomplete routed stage membership")
        return lookup.expand_routes({**routed, "stages": stages}, self.nodes, self.archive.operators)

    def prepare(self):
        if "execution_error" in self.raw:
            raise AdapterError(f"native stage capture failed: {self.raw['execution_error']}")
        require(self.raw["catalog_complete"] and "catalog_error" not in self.raw, "incomplete native catalog")
        require(not any(self.raw[key] for key in ("pg_syntax", "with_effects", "with_returning")),
                "effectful or Pg capture is unsupported")
        graph = self.raw["stage_graph"]
        keys(graph, {"complete", "stage_ids", "connections"})
        if self.execution is None:
            require(not self.raw["stage_graph_present"] and graph["complete"] is False and
                    graph["stage_ids"] == [] and graph["connections"] == [], "stage descriptors cannot be erased")
            if not self.raw["logical_complete"]:
                incomplete = [node for node in self.archive.operators.values() if not node["complete"]]
                require(incomplete, "incomplete logical capture without an identified operator")
                for node in incomplete:
                    if node["kind"] == "EmptySource":
                        self.external_sources[node["id"]] = table_parameters.lower_source(self, node, row_type)
                        continue
                    if node["kind"] == "Join" and "unstaged_properties" in node and not self.endpoint:
                        self.unstaged_joins.add(node["id"])
                        continue
                    require(node["kind"] == "Read" and node["stage_id"] is None and not node["physical_properties_present"],
                            f"incomplete native {node['kind']} at {node['id']}: missing logical operator semantics")
                    self.unstaged_filtered_reads.add(node["id"])
        else:
            require(not self.raw["subplans"] and set(self.execution["reads"]) ==
                    {n["id"] for n in self.archive.operators.values() if n["kind"] == "Read"},
                    "staged input requires a closed plan and all storage reads")
        require(isinstance(self.raw["catalog"], dict), "missing catalog")
        keys(self.raw["catalog"], {"tables"})
        self.tables = {}
        for table in array(self.raw["catalog"]["tables"]):
            name = string(table.get("name"))
            require(not name.startswith("AS_TABLE(") and not str(table.get("derived_from", "")).startswith("AS_TABLE("),
                    "reserved AS_TABLE catalog identity")
            require(name not in self.tables, "duplicate catalog table")
            self.tables[name] = table
        require(self.archive.operators[self.raw["root"]]["kind"] == "Root", "archive root must be Root")
        self.carrier_definitions, self.state_pads, self.avg_sources = decimal_states.resolve_carriers(self.archive, scalar_type)
        self.subplans = Subplans(self.archive, lambda raw: row_type(raw, self.carriers))

    def input_catalog(self):
        if not self.parameter_tables:
            return self.raw["catalog"]
        parameters = [self.parameter_tables[name] for name in sorted(self.parameter_tables)]
        return {"tables": [*self.raw["catalog"]["tables"], *parameters]}

    def sorted_observation(self):
        """Recover the logical result interface without evaluating the input of a terminal sort."""
        self.prepare()
        require(not self.execution, "result observation requires a logical archive")
        for node in self.archive.operators.values():
            require(node["complete"] and node["stage_id"] is None and not node["physical_properties_present"],
                    "result observation requires complete logical operators")
        node = self.archive.operators[self.raw["root"]]
        while node["kind"] in {"Root", "Map", "Filter", "Limit"}:
            require(len(node["children"]) == 1, "invalid result observation child count")
            node = self.archive.operators[node["children"][0]]
        require(node["kind"] in {"Sort", "TopSort"} and len(node["children"]) == 1,
                "result observation requires a terminal sort")
        child, = node["children"]
        cut = self.archive.operators[child]
        source = row_type(cut["type"])
        require(source.keys() <= self.archive.registry.keys(), "sort input contains an unregistered IU")
        # Only the captured row type crosses this cut. Normal operator lowering still
        # validates the sort keys, every wrapper above it, and the result projection.
        self.schemas[child] = source
        self.tuple_outputs[child] = {}
        output = self.operator(self.raw["root"])
        sort = self.nodes[node["id"]]
        require(sort["order"] and all(source[key["column"]][0] == "Double" or is_ordered_type(source[key["column"]][0])
                                      for key in sort["order"]), "unsupported result observation sort keys")
        require(sort["phase"] != "intermediate", "local sort cannot anchor global result order")
        parameters = {}
        for expr in self.archive.expressions.values():
            if expr["kind"] != "Callable" or expr["content_hex"] != b"Parameter".hex():
                continue
            self.safe(expr)
            if expr["type"] and expr["type"]["kind"] == 5:
                name, declaration = self.list_parameter(expr)
            else:
                value = self.scalar(expr["id"], None, {})
                name, declaration = value.expression["name"], ValueType(*value.signature)
            require(parameters.setdefault(name, declaration) == declaration, f"inconsistent declarations of {name!r}")
        mode = self.semantic_mode()
        if mode is None:
            # A hidden computation can select binary64 for the whole comparison.
            # Let full lowering resolve ambiguous floating-point mode selection.
            for expr in self.archive.expressions.values():
                require("Double" not in (expr["type"] or {}).get("text", "") and expr["content_hex"] != b"Double".hex(),
                        "result observation requires full floating-point mode selection")
            for op in self.archive.operators.values():
                if op["kind"] == "Aggregate":
                    require(all(t["function"] not in {"avg", "variance_1_1"} for t in op["fields"]["traits"]),
                            "result observation requires full aggregate mode selection")
        return ResultObservation(parse_catalog(self.raw["catalog"]), tuple(Column(name, *t) for name, t in output.items()),
                                 not self.raw.get("unordered_result", False), parameters, mode)

    def semantic_mode(self):
        if self.uses_binary64 or any(column["type"] == "Double"
                                     for table in self.input_catalog()["tables"] for column in table["columns"]):
            return BINARY64_SEMANTIC_MODE
        return None

    def run(self, *, parsed=False, allow_native_context=False):
        self.prepare()
        for root in self.subplans.roots:
            self.operator(root)
        schema = self.operator(self.raw["root"])
        require(self.reachable == self.archive.operators.keys(), "unreachable operators are not silently ignored")
        retired = self.templates | self.subplans.close_boolean(self.nodes, self.schemas)
        if retired:
            used = set()
            pending = [self.raw["root"], *(d["root"] for d in self.subplans.descriptors.values())]
            while pending:
                node_id = pending.pop()
                if node_id in used:
                    continue
                used.add(node_id)
                node = self.nodes[node_id]
                pending.extend(node[key] for key in ("input", "left", "right") if key in node)
                pending.extend(source["node"] for source in node.get("inputs", []))
            for node_id in retired - used:
                del self.nodes[node_id]
        snapshot = {"format": "ydb-rbo-semantic-snapshot", "version": 1, "schema": self.input_catalog(),
                    "plan": {"nodes": list(self.nodes.values()), "root": self.raw["root"], "output": list(schema),
                             "subplans": list(self.subplans.descriptors.values())},
                    "stage_graph": None}
        if self.raw.get("unordered_result"):
            snapshot["unordered_result"] = True
        mode = self.semantic_mode()
        if mode is not None:
            snapshot["semantic_mode"] = mode
        if self.execution is not None:
            snapshot["stage_graph"] = self.routed_graph(self.raw["stage_graph"])
        # The existing strict IR validator is a second check on every resulting
        # type, symbol, catalog fact, and operator combination.
        validated, inferred = parse_snapshot_with_schemas(snapshot)
        if self.read_directions:
            check_ordered_reads(validated, self.read_directions)
            for node_id in self.read_directions:
                self.nodes[node_id]["pushed_limit"] = None
            if parsed:
                validated, inferred = parse_snapshot_with_schemas(snapshot)
        # A final aggregate's recorded type can remain optional after the
        # physical builder's coalesce or checked unwrap. Follow those outputs
        # through operators that preserve non-null values.
        refined = {}
        for node_id, columns in inferred.items():
            node = self.nodes[node_id]
            names = set()
            if node["op"] == "aggregate":
                names = {t["output"] for t in node["aggregates"] if t.get("unwrap")}
            elif node["op"] == "join" and node.get("join_kind", node.get("kind")) in {"inner", "cross"}:
                names = refined.get(node["left"], set()) | refined.get(node["right"], set())
            elif node["op"] in {"filter", "sort", "limit"}:
                names = refined.get(node["input"], set())
            elif node["op"] == "project":
                prior = refined.get(node["input"], set())
                names = {c["output"] for c in node["columns"] if c["expression"]["kind"] == "column"
                         and (c["expression"]["column"] in prior or c.get("require_total"))}
            refined[node_id] = names
            expected = self.schemas[node_id]
            require(columns.keys() == expected.keys() and all(
                (c.type, c.nullable) == expected[name] or
                (name in names and not c.nullable and expected[name] == (c.type, True))
                for name, c in columns.items()), f"{node_id} native output annotation differs from semantic operator output")
        if self.unstaged_joins:
            required = ()
            if self.unstaged_obligation is None:
                try:
                    required = cbo.observation_requirements(validated, inferred)
                except AdapterError as error:
                    self.unstaged_obligation = str(error)
            if self.unstaged_obligation is not None:
                require(parsed and allow_native_context, self.unstaged_obligation)
                return NativeContextBoundary(validated, self.unstaged_obligation)
            if required:
                require(parsed and allow_native_context, required[0].reason)
                return NativeContextBoundary(validated, required[0].reason, required)
        if parsed and validated.stage_graph is not None:
            block_joins = frozenset(ident for ident, op in self.archive.operators.items()
                                    if op["kind"] == "Join" and op["fields"].get("use_block_hash_join") is True)
            if block_joins:
                validated = replace(validated, stage_graph=replace(validated.stage_graph, native_block_joins=block_joins))
        return validated if parsed else snapshot


def lower(archive, *, scalar_handlers=None):
    """Return semantic JSON for a routed endpoint or a logical transformation.

    Explicit custom handlers are trusted caller code. The CLI uses only the
    source-pinned built-in registry; it never loads code from archive content.
    """
    raw = archive.raw if isinstance(archive, NativeArchive) else archive
    return Lowerer(archive, scalar_handlers, endpoint="execution" in raw).run()
