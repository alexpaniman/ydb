"""Check ColumnShard filter programs and translate to typed scalar IR.

List operations follow kqp_olap_compiler.cpp. KqpOlapApply instead carries
a YQL lambda. Both paths check types before admitting a predicate.
"""

from rbo_verifier.ir import DOUBLE_UNARY, NATIVE_UDF_FINGERPRINT_PREFIX
from rbo_verifier.types import (
    DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, TEMPORAL_CASTS, TOTAL_TEXT_PREDICATES, UNICODE_TEXT, temporal_peers,
)

from .archive import require, unhex
from .contracts import ASCII_STRING_PREDICATES, REVIEWED
from .scalars import DEFAULT_SCALAR_HANDLERS, Scalar, ascii_predicate
from .udfs import FILTER_INIT_ERROR, PARSED_DATE


_ASCII_KERNELS = {
    **ASCII_STRING_PREDICATES,
    "OlapKernels._yql_AsciiContainsIgnoreCase": "StringContainsIgnoreCase",
}


_TYPES = STRING_TYPES | INTEGER_TYPES | {"Bool", "Double", *DATE_TIME_BOUNDS}
_FLOATS = {"Float", "Double"}
_LITERAL_TYPES = _TYPES | _FLOATS
_COMPARISONS = {"eq": "==", "neq": "!=", "lt": "<", "lte": "<=", "gt": ">", "gte": ">="}
_TEXT = {"string_contains": "StringContains", "starts_with": "StartsWith", "ends_with": "EndsWith"}
_UNARY = {"minus": "Minus", "abs": "Abs", "just": "Just", "size": "Size"}
_ARITHMETIC = {"add", "sub", "mul", "div", "rem", "integer_abs", "cast_integral", "widen_integral", "wrap_integral"}
_TOTAL_UDFS = {PARSED_DATE} | {NATIVE_UDF_FINGERPRINT_PREFIX + name for name in REVIEWED}
_TOTAL_TEXT = {"Size", "StartsWith", "EndsWith", "StringContains", *TOTAL_TEXT_PREDICATES, *UNICODE_TEXT}


def _call(name, *args):
    return DEFAULT_SCALAR_HANDLERS[name](name, args)


def _binary(name, left, right):
    types = {left.type, right.type}
    if name in _COMPARISONS:
        # MiniKQL uses sign-aware comparisons even for mixed Int/Uint.
        # Arithmetic instead converts to the registered result slot.
        mixed_double = "Double" in types and types <= INTEGER_TYPES | {"Double"}
        require(len(types) == 1 or types <= STRING_TYPES or types <= _FLOATS or temporal_peers(left.type, right.type)
                or mixed_double or types <= INTEGER_TYPES,
                "unsupported OLAP comparison types")
        return _call(_COMPARISONS[name], left, right)
    if name in _TEXT:
        require(types <= STRING_TYPES, "expected OLAP text operands")
        return _call(_TEXT[name], left, right)
    if name == "??":
        require(left.signature == ("Bool", True) and right.signature == ("Bool", False)
                and right.expression["kind"] == "literal", "invalid OLAP Boolean coalesce")
        return _call("Coalesce", left, right)
    # AddYqlKernelBinaryFunc selects the ordinary MiniKQL overload.
    # Check its result descriptor, including optional integer remainders.
    floating = types <= INTEGER_TYPES | _FLOATS and not types.isdisjoint(_FLOATS)
    if name in {"+", "-"} and types <= DATE_TIME_BOUNDS.keys():
        return _call(name, left, right)  # The scalar handler checks the temporal overload.
    require(name in {"+", "-", "*", "/", "%"} and (types <= INTEGER_TYPES or floating), "unsupported OLAP binary predicate")
    return _call(name, left, right)


def _total(expr):
    """Combining pushed filters must not hide an error on a rejected row."""
    kind = expr["kind"]
    if kind == "literal":
        return expr["type"] in _TYPES
    if kind == "opaque":
        # Only identities with a checked total contract may move across a filter.
        return expr["fingerprint"] in _TOTAL_UDFS and all(_total(a) for a in expr["args"])
    if kind == "text_call":
        return expr["name"] in _TOTAL_TEXT and all(_total(a) for a in expr["args"])
    if kind in _ARITHMETIC:
        # A bad integer divisor and out-of-domain time arithmetic yield NULL.
        temporal = kind in {"add", "sub"} and expr["type"] in DATE_TIME_BOUNDS
        if not temporal and expr["type"] not in INTEGER_TYPES | {"Double"}:
            return False
    elif kind not in {"null", "column", "bound", "utf8_bytes", "if_present", "if", "cast_double", *DOUBLE_UNARY, *TEMPORAL_CASTS,
                      "eq", "lt", "gt", "lte", "gte", "and", "or", "not", "exists"}:
        return False
    return all(_total(value) for value in expr.values() if isinstance(value, dict)) and all(
        _total(arg) for arg in expr.get("args", []))


def _fails_on_input(expr):
    """Recognize only a mandatory comparison, possibly with NULL mapped to false."""
    if expr["kind"] == "if_present":
        if (expr["present"] != {"kind": "bound", "depth": 0}
                or expr["missing"] != {"kind": "literal", "type": "Bool", "value": False}):
            return False
        expr = expr["optional"]
    if expr["kind"] != "eq" or expr.get("null_safe"):
        return False
    return {expr["left"]["kind"], expr["right"]["kind"]} == {"column", FILTER_INIT_ERROR}


def olap_predicates(reader, node, schema, row, body, flow_type):
    nodes = reader.archive.expressions

    def children(root, kind, name=None, arity=None, untyped=True):
        term = nodes[root]
        reader.safe(term)
        if untyped:
            expected = flow_type if name == "KqpOlapFilter" else (1, "Unit")
            annotation = term["type"]
            require((annotation is None if flow_type is None else
                     annotation and (annotation["kind"], annotation["text"]) == expected),
                    f"unexpected OLAP kernel annotation for {name or kind}")
        require(term["kind"] == kind and (name is None or unhex(term["content_hex"]) == name)
                and (arity is None or len(term["children"]) == arity),
                f"unexpected OLAP kernel {name or kind}")
        return term["children"]

    structs = set()

    def column_argument(arg):
        struct, column_name = children(arg, "Callable", "KqpOlapApplyColumnArg", 2)
        if struct not in structs:
            members = children(struct, "Callable", "StructType", untyped=False)
            annotation = nodes[struct]["type"]
            declared = {}
            for member in members:
                field, descriptor = children(member, "List", arity=2, untyped=False)
                field = reader.atom(field)
                require(field not in declared, "duplicate OLAP kernel field")
                declared[field] = reader.descriptor(descriptor, require_annotation=True)
            # A copied scan can prune columns after filter pushdown.
            # KQP binds Apply and UDF arguments by ColumnName. Check the
            # original descriptor and every surviving column, then resolve
            # each actual argument against the *current* read below.
            require(schema.items() <= declared.items() and declared.keys() <= reader.archive.registry.keys(),
                    "OLAP kernel struct differs from the read schema")
            if node["type"] is not None and declared == schema:
                row_name = node["type"]["item"]["text"]
            else:
                require(all(field.isascii() and field.isdecimal() for field in declared), "invalid untyped read IU")
                fields = ",".join(f"'{field}':{name}{'?' if nullable else ''}" for field, (name, nullable) in declared.items())
                row_name = f"Struct<{fields}>"
            require(annotation and annotation["kind"] == 9 and annotation["text"] == f"Type<{row_name}>",
                    "OLAP kernel struct differs from the read type")
            structs.add(struct)
        return column(column_name)

    def column(root, *, unary=False):
        name = reader.atom(root)
        require(name in schema and schema[name][0] in _TYPES,
                "unsupported OLAP unary predicate or column" if unary else "unsupported OLAP kernel column")
        if schema[name][0] == "Double":
            reader.uses_binary64 = True
        return Scalar({"kind": "column", "column": name}, *schema[name])

    def literal(root):
        term = nodes[root]
        require(term["kind"] == "Callable" and unhex(term["content_hex"]) in _LITERAL_TYPES,
                "expected OLAP scalar literal")
        scalar = reader.scalar(root, None, {}, allow_float=True)
        require(scalar.expression["kind"] == "literal" and not scalar.nullable, "expected OLAP scalar literal")
        return scalar

    def ascii_kernel(root):
        args, kernel_name, descriptor = children(root, "Callable", "KqpOlapUdf", 3)
        name = reader.atom(kernel_name)
        require(name in _ASCII_KERNELS, "unsupported OLAP UDF")
        require(reader.descriptor(descriptor, require_annotation=True) == ("Bool", False),
                "OLAP ASCII kernel must return a required Boolean")
        source, pattern = children(args, "List", arity=2)
        children(pattern, "Callable", "String", 1, untyped=False)
        return ascii_predicate(_ASCII_KERNELS[name], [column_argument(source), literal(pattern)])

    def list_operation(root, depth):
        parts = children(root, "List")
        require(len(parts) in (2, 4, 5), "invalid OLAP operation arity")
        name = reader.atom(parts[0])
        if len(parts) == 2:
            if name in ("exists", "empty"):
                require(nodes[parts[1]]["kind"] == "Atom", "expected OLAP existence column")
                exists = _call("Exists", column(parts[1], unary=True))
                return exists if name == "exists" else _call("Not", exists)
            require(name in _UNARY, "unsupported OLAP unary operation")
            arg = value(parts[1], depth + 1)
            if name in ("minus", "abs"):
                require(arg.type in INTEGER_TYPES | {"Double"}, "expected OLAP number")
            return _call(_UNARY[name], arg)
        args = [value(child, depth + 1) for child in parts[1:-1]]
        if len(args) == 3:
            require(name == "if" and args[1].signature == args[2].signature, "unsupported OLAP conditional")
            result = _call("If", *args)
        else:
            result = _binary(name, *args)
        require(reader.descriptor(parts[-1], allow_float=True) == result.signature,
                "OLAP predicate result descriptor disagrees")
        return result

    remaining = 512

    def value(root, depth=0):
        nonlocal remaining
        remaining -= 1
        require(remaining >= 0 and depth <= 32, "OLAP kernel exceeds the condition budget")
        term = nodes[root]
        if term["kind"] == "List":
            return list_operation(root, depth)
        if term["kind"] == "Atom":
            return column(root)
        name = unhex(term["content_hex"])
        if name in _LITERAL_TYPES:
            return literal(root)
        if name == "KqpOlapUdf":
            return ascii_kernel(root)
        if name == "KqpOlapNot":
            inner, = children(root, "Callable", name, 1)
            arg = value(inner, depth + 1)
            # BuildLogicalNot declares a non-optional input. Never infer
            # how it would invert a nullable comparison.
            require(arg.signature == ("Bool", False), "OLAP Not requires a required Boolean")
            return _call("Not", arg)
        if name in {"KqpOlapAnd", "KqpOlapOr", "KqpOlapXor"}:
            args = children(root, "Callable", name)
            require(2 <= len(args) <= 64, "invalid OLAP connective arity")
            return _call(name.removeprefix("KqpOlap"), *(value(child, depth + 1) for child in args))
        require(name == "KqpOlapApply", "unsupported OLAP kernel")
        return apply(root, depth)

    def apply(root, depth):
        program, args, kernel_name = children(root, "Callable", "KqpOlapApply", 3)
        require(reader.atom(kernel_name) == "", "named OLAP kernels require their own contract")
        formals, result = children(program, "Lambda", arity=2)
        params, operands = children(formals, "Arguments"), children(args, "List")
        require(0 < len(params) == len(operands) <= 64 and len(set(params)) == len(params)
                and row["id"] not in params, "invalid OLAP kernel parameters")
        bindings = {}
        for index, (parameter, operand) in enumerate(zip(params, operands)):
            children(parameter, "Argument", arity=0)
            require(nodes[parameter]["argument_index"] in (index, 65535), "invalid OLAP kernel argument index")
            bindings[parameter] = column_argument(operand)
        predicate = reader.scalar(result, None, {}, column_arguments=bindings)
        # CompileYqlKernelScalarApply preserves the lambda's return type.
        # An enclosing ?? consumes NULL and checks the result descriptor.
        require(predicate.type == "Bool", "OLAP kernel must return a Boolean")
        if _fails_on_input(predicate.expression):
            require(depth == 0 and not predicates and body == row["id"] and flow_type is None,
                    "failing initializer requires a single unconditional OLAP filter")
            return Scalar({"kind": FILTER_INIT_ERROR}, "Bool", False)
        require(_total(predicate.expression), "unsupported scalar in OLAP filter kernel")
        return predicate

    predicates = []
    while body != row["id"]:
        require(len(predicates) < 64, "OLAP filter exceeds the kernel budget")
        body, condition = children(body, "Callable", "KqpOlapFilter", 2)
        predicate = value(condition)
        require(predicate.type == "Bool", "OLAP filter requires a Boolean")
        predicates.append(predicate.expression)
    require(predicates, "empty OLAP filter")
    return predicates[0] if len(predicates) == 1 else {"kind": "and", "args": predicates[::-1]}
