"""Decode native type annotations, including checked Decimal AVG carriers."""

from rbo_verifier import products
from rbo_verifier.types import DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, TZ_TIMESTAMP, is_decimal_type

from . import decimal_states
from .archive import require, unhex


# TzTimestamp is derived from a checked UTC boundary. Float has its own
# explicitly audited descriptor paths and 32-bit storage in floating mode.
SCALARS = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {"Bool", "Double", "JsonDocument", "DyNumber"}


def supported_type(name):
    return name in SCALARS or is_decimal_type(name)


def scalar_type(raw, *, allow_float=False):
    require(raw is not None, "missing scalar annotation")
    if raw["kind"] == 11 and raw["text"] == "Void":
        return "Void", False
    nullable = raw["kind"] == 8
    item = raw["item"] if nullable else raw
    if item["kind"] in (2, 3):
        name = item["text"]
        fields = products.parse_type(name)
        expected = "Tuple<" if item["kind"] == 2 else "Struct<"
        require(fields and name.startswith(expected), "unreviewed scalar type")
        if item["kind"] == 3:
            require(len(fields) == len(item["items"]), "struct type arity differs from its fields")
            for field, part in zip(fields, item["items"], strict=True):
                require(part["type"]["kind"] == (8 if field.nullable else 6)
                        and (not field.nullable or part["type"]["item"]["kind"] == 6)
                        and field.name == unhex(part["name_hex"])
                        and (field.type, field.nullable) == scalar_type(part["type"]),
                        "struct type text and fields disagree")
        if nullable:
            require(raw["text"] in {f"Optional<{name}>", f"{name}?"}, "Optional type text/structure disagree")
        return name, nullable
    if nullable and item["kind"] == 8:
        # A present outer Optional can itself hold a missing value.
        require(item["item"]["kind"] == 6, "unreviewed nested optional type")
        dtype, _ = scalar_type(item)
        box = f"Optional<{dtype}>"
        require(products.parse_type(box) and raw["text"] in {
            f"{dtype}??", f"Optional<{dtype}?>", f"Optional<{box}>", f"{box}?",
        }, "unreviewed nested optional type")
        return box, True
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
