"""Replay a per-row JSON disagreement under an explicit storage hypothesis.

The archive does not select an accessor. This diagnostic can never change
the ordinary verdict, which keeps the two function interpretations separate.
"""

import json

from rbo_verifier.bounds import column_integer_range, table_dependencies, table_key_row_bounds, table_rows
from rbo_verifier.ir import NATIVE_UDF_FINGERPRINT_PREFIX
from rbo_verifier.row_lifting import bag_shape
from rbo_verifier.types import INTEGER_TYPES, STRING_TYPES

from .contracts import JSON_SCALAR, JSON_STORAGE, json_member_name


def _rows(table, column, documents, bound):
    """Fill unused columns with legal values, respecting every declared key."""
    rows = [{column: doc} for doc in documents]
    for field in table.columns:
        if field.name == column:
            if field.type != "JsonDocument":
                return None
            continue
        if field.type in INTEGER_TYPES:
            low, high = column_integer_range(bound, table, field.name) or (0, 1)
            # Use two consecutive values when possible, even for an interval
            # disjoint from the usual 0 and 1.
            first = max(low, min(0, high - 1))
            for i, row in enumerate(rows):
                row[field.name] = min(first + i, high)
            continue
        if field.type in STRING_TYPES:
            value = ""  # Fits even an explicit zero-byte cap.
        elif field.type == "Bool":
            value = False
        elif field.type in {"Date", "Datetime", "Timestamp"}:
            value = 0
        elif field.nullable:
            value = None
        else:
            return None
        for row in rows:
            row[field.name] = value
    if len(rows) == 2:
        left, right = rows
        fixed = {name for name in left if left[name] == right[name]}
        # A nullable UNIQUE key permits repeated NULLs only when the
        # concrete key actually contains NULL. Check the proposed values,
        # not just the largest possible group in the column's domain.
        for key in table.unique_keys:
            if key.nulls_distinct and any(left[k] is None for k in key.columns):
                continue
            if set(key.columns) <= fixed:
                return None
        if any(cap.maximum < 2 and set(cap.columns) <= fixed for cap in table_key_row_bounds(bound, table)):
            return None
        if any(set(dep.columns) <= fixed and dep.dependent not in fixed for dep in table_dependencies(bound, table)):
            return None
    return rows


def subcolumn_example(before, condition, bound):
    """Instantiate a checked function_condition on one or two stored documents.

    The trace has already ruled out predicates, hidden grouping keys, other
    visible expressions and unequal DISTINCT/TAKE wrappers. Never exceed a
    TAKE, so selection and ties cannot influence the displayed bags.
    """
    scalar = NATIVE_UDF_FINGERPRINT_PREFIX + JSON_SCALAR
    storage = NATIVE_UDF_FINGERPRINT_PREFIX + JSON_STORAGE
    if {condition["before"], condition["after"]} != {scalar, storage}:
        return None
    args = condition["literal_arguments"]
    if len(args) != 1 or args[0]["type"] != "Utf8":
        return None
    path = args[0]["value"]
    member = json_member_name(path)
    if member is None:
        return None
    shape = bag_shape(before)
    if shape is None or shape.table != condition["table"] or len(before.tables) != 1:
        return None
    table, = before.tables
    column = condition["column"]
    # Json2 uses ToString(double), with ten significant digits. VisitValues
    # prints these exactly representable integral doubles as signed integers.
    # Restrict the calculation to this pair, checked by json_replay/main.cpp.
    precision = 10
    for count in (2, 1):
        if count > table_rows(bound, table) or (shape.limit is not None and count > shape.limit):
            continue
        numbers = range(10**precision, 10**precision + count)
        documents = [json.dumps({member: n}, separators=(",", ":")) for n in numbers]
        rows = _rows(table, column, documents, bound)
        if rows is None:
            continue
        values = {scalar: [format(float(n), f".{precision}g") for n in numbers],
                  storage: [str(n) for n in numbers]}
        outcomes = {}
        for side in ("before", "after"):
            strings = values[condition[side]]
            outcomes[side] = list(dict.fromkeys(strings)) if shape.distinct else strings
        if sorted(outcomes["before"]) == sorted(outcomes["after"]):
            return None
        premise = {"storage_function": storage, "accessor": "ColumnShard.SubColumns.VisitValues",
                   "value_types": ["BinaryJson", "Double"]}
        return {
            "status": "COUNTEREXAMPLE_CONDITIONAL",
            "condition": premise,
            "assumptions": [{"kind": "subcolumn_storage", **premise}],
            "witness": {table.name: rows},
            "output_bags": outcomes,
            "replay": ["kqp_rbo_json_replay", "--example-rows", str(count), path],
        }
    return None
