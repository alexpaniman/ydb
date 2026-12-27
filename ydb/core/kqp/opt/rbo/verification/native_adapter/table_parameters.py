"""Resolve List<Struct> inputs to EmptySource, including typed zero-row lists."""

import re

from rbo_verifier.types import DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, is_decimal_type

from .archive import keys, require, unhex


def _type_constructor(lowerer, ident, constructor, text):
    expr = lowerer.archive.expressions[ident]
    lowerer.safe(expr)
    annotation = expr["type"]
    require(expr["kind"] == "Callable" and unhex(expr["content_hex"]) == constructor
            and annotation and annotation["kind"] == 9 and annotation["text"] == f"Type<{text}>",
            f"AS_TABLE {constructor} descriptor disagrees with its type")
    return expr["children"]


def _declaration(lowerer, value, row_type):
    lowerer.safe(value)
    kind = unhex(value["content_hex"])
    children = value["children"]
    require(value["kind"] == "Callable", "expected a List<Struct> constructor or parameter")
    if kind == "List":
        require(len(children) == 1, "only an empty typed list can be used as a constant source")
        name, descriptor = None, children[0]
    else:
        require(kind == "Parameter" and len(children) == 2, "AS_TABLE requires a direct external Parameter")
        atom, descriptor = children
        name = lowerer.atom(atom)
        require(re.fullmatch(r"\$[A-Za-z_][A-Za-z_0-9]*", name), "invalid AS_TABLE parameter name")
    annotation = value["type"]
    columns = row_type(annotation)
    require(columns, "AS_TABLE requires a nonempty struct")
    item = annotation["item"]
    require(annotation["text"] == f'List<{item["text"]}>', "AS_TABLE List type disagrees with its item")
    child = _type_constructor(lowerer, descriptor, "ListType", annotation["text"])
    require(len(child) == 1, "AS_TABLE ListType requires one item")
    fields = _type_constructor(lowerer, child[0], "StructType", item["text"])
    described = {}
    for ident in fields:
        field = lowerer.archive.expressions[ident]
        lowerer.safe(field)
        require(field["kind"] == "List" and len(field["children"]) == 2, "invalid AS_TABLE field descriptor")
        key, value = field["children"]
        column = lowerer.atom(key)
        require(column and column not in described, "invalid or repeated AS_TABLE field")
        described[column] = lowerer.descriptor(value, require_annotation=True)
    require(columns == described, "AS_TABLE fields disagree with the parameter annotation")
    return name, columns


def _field(kind, optional):
    """Supply the type of a projection evaluated on no rows."""
    if optional:
        return {"kind": "null", "type": kind}
    if kind in INTEGER_TYPES or kind in DATE_TIME_BOUNDS:
        value = 0
    elif kind == "Bool":
        value = False
    elif kind in STRING_TYPES:
        value = ""
    elif kind == "Double":
        value = {"bits": "0" * 16}
    elif is_decimal_type(kind):
        value = {"kind": "finite", "scaled": "0"}
    else:
        require(False, "unsupported empty-list column type")
    return {"kind": "literal", "type": kind, "value": value}


def _empty_list(lowerer, node, schema):
    # Plain EmptySource is the unit relation (one row). An iterator
    # over List(ListType(...)) has zero rows, including on an empty DB.
    unit = lowerer.internal_node({"op": "empty_source"}, {})
    zero = lowerer.internal_node({"op": "filter", "input": unit,
                                 "predicate": {"kind": "literal", "type": "Bool", "value": False}}, {})
    lowerer.stage_expansions[node["id"]] = [unit, zero]
    lowerer.uses_binary64 |= any(t == "Double" for t, _ in schema.values())
    return {"op": "project", "input": zero, "ordered": True,
            "columns": [{"output": output, "expression": _field(*t)} for output, t in schema.items()]}


def lower_source(lowerer, node, row_type):
    """Resolve names as ComputeTypes(TOpEmptySource) does, independent of IU order."""
    keys(node["fields"], set())
    require(not node["children"] and not node["complete"], "expected an external EmptySource")
    source = lowerer.roles(node, {"input"})["input"]
    require(source is not None, "incomplete EmptySource lacks an input")
    name, fields = _declaration(lowerer, lowerer.archive.expressions[source], row_type)
    columns = []
    schema = row_type(node["type"])
    for ident, expected in schema.items():
        unit = lowerer.archive.registry.get(ident)
        require(unit and not unit["alias_hex"], "invalid AS_TABLE output binding")
        key = unhex(unit["column_hex"])
        require(fields.get(key) == expected, "AS_TABLE output differs from declared field")
        columns.append({"source": key, "output": ident})
    if name is None:
        return _empty_list(lowerer, node, schema)
    if lowerer.execution is None:
        require(node["stage_id"] is None and not node["physical_properties_present"],
                "AS_TABLE requires a logical leaf")
    else:
        require(node["stage_id"] is not None and node["physical_properties_present"],
                "missing routed AS_TABLE leaf")
    # Repeated parameters share all rows, including duplicates. No key,
    # storage width, distribution or physical scan order is implied.
    table = {"name": f"AS_TABLE({name})", "unique_keys": [], "columns": [
        {"name": key, "type": t, "nullable": optional} for key, (t, optional) in sorted(fields.items())
    ]}
    require(lowerer.parameter_tables.setdefault(name, table) == table,
            f"inconsistent AS_TABLE declarations for {name}")
    return {"op": "scan", "table": table["name"], "columns": columns}
