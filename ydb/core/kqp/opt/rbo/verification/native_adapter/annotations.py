"""Decode native type annotations, including checked Decimal AVG carriers."""

from rbo_verifier.types import DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, TZ_TIMESTAMP, is_decimal_type

from . import decimal_states
from .archive import require, unhex


# TzTimestamp is derived from a checked UTC boundary. Float has its own
# explicitly audited descriptor paths and is opaque in the row model.
SCALARS = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {"Bool", "Double", "JsonDocument", "DyNumber"}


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
