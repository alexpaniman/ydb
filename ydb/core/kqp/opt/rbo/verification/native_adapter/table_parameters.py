"""Interpret a logical EmptySource whose input is a List<Struct> parameter."""

import re

from .archive import keys, require, unhex


def _type_constructor(lowerer, ident, constructor, text):
    expr = lowerer.archive.expressions[ident]
    lowerer.safe(expr)
    annotation = expr["type"]
    require(expr["kind"] == "Callable" and unhex(expr["content_hex"]) == constructor
            and annotation and annotation["kind"] == 9 and annotation["text"] == f"Type<{text}>",
            f"AS_TABLE {constructor} descriptor disagrees with its type")
    return expr["children"]


def _declaration(lowerer, parameter, row_type):
    lowerer.safe(parameter)
    require(parameter["kind"] == "Callable" and unhex(parameter["content_hex"]) == "Parameter"
            and len(parameter["children"]) == 2, "AS_TABLE requires a direct external Parameter")
    atom, descriptor = parameter["children"]
    name = lowerer.atom(atom)
    require(re.fullmatch(r"\$[A-Za-z_][A-Za-z_0-9]*", name), "invalid AS_TABLE parameter name")
    annotation = parameter["type"]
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


def lower_source(lowerer, node, row_type):
    """Resolve names as ComputeTypes(TOpEmptySource) does, independent of IU order."""
    keys(node["fields"], set())
    require(not node["children"] and node["stage_id"] is None and not node["physical_properties_present"],
            "AS_TABLE requires a logical leaf")
    source = lowerer.roles(node, {"input"})["input"]
    require(source is not None, "incomplete EmptySource lacks an input")
    name, fields = _declaration(lowerer, lowerer.archive.expressions[source], row_type)
    columns = []
    for ident, expected in row_type(node["type"]).items():
        unit = lowerer.archive.registry.get(ident)
        require(unit and not unit["alias_hex"], "invalid AS_TABLE output binding")
        key = unhex(unit["column_hex"])
        require(fields.get(key) == expected, "AS_TABLE output differs from declared field")
        columns.append({"source": key, "output": ident})
    # Repeated parameters share all rows, including duplicates. No key,
    # storage width, distribution or physical scan order is implied.
    table = {"name": f"AS_TABLE({name})", "unique_keys": [], "columns": [
        {"name": key, "type": t, "nullable": optional} for key, (t, optional) in sorted(fields.items())
    ]}
    return name, table, {"op": "scan", "table": table["name"], "columns": columns}
