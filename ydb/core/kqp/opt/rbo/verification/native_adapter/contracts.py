"""Closed descriptors for total deterministic scalar calls.

An unrecognized callable, a shape hash and CSE safety are insufficient to
establish totality. Additional UDFs require an explicit caller assumption.
"""

from dataclasses import dataclass
import re

from rbo_verifier.ir import NATIVE_UDF_FINGERPRINT_PREFIX
from rbo_verifier.types import (
    ASCII_CASE, DATE_TIME_BOUNDS, FROM_UNITS, INTEGER_TYPES, STRING_TYPES, TO_UNITS, UNICODE_CASE, UNICODE_TEXT, UTC_START,
    UTC_TYPES, is_decimal_type,
)
from .archive import keys, load_json_artifact, require
from .scalars import DATE_ONLY, Scalar, _just


@dataclass(frozen=True)
class TotalUdf:
    args: tuple[str, ...]
    result: str
    automap: bool = True
    blocks: bool = False
    strict: bool = True


# Total UDFs with the default configuration, no captures and no hidden
# inputs. The adapter verifies both encodings of the complete signature.
REVIEWED = {
    "Digest.IntHash64": TotalUdf(("Uint64",), "Uint64"),
    "Digest.NumericHash": TotalUdf(("Uint64",), "Uint64"),
    "Digest.Crc32c": TotalUdf(("String",), "Uint32"),
    "Digest.Md5Hex": TotalUdf(("String",), "String"),
    "Digest.Md5Raw": TotalUdf(("String",), "String"),
    "Digest.Md5HalfMix": TotalUdf(("String",), "Uint64"),
    "Digest.Sha1": TotalUdf(("String",), "String"),
    "Digest.Sha256": TotalUdf(("String",), "String"),
    "Digest.FarmHashFingerprint": TotalUdf(("Uint64",), "Uint64"),
    "Digest.FarmHashFingerprint32": TotalUdf(("String",), "Uint32"),
    "Digest.FarmHashFingerprint64": TotalUdf(("String",), "Uint64"),
    # url_base_udf.h returns either a slice of the input bytes or NULL
    # (including empty slices). Keep both the slice and absence abstract.
    "Url.GetHost": TotalUdf(("String?",), "String?", automap=False, blocks=True, strict=False),
    "Url.CutWWW": TotalUdf(("String?",), "String?", automap=False, blocks=True, strict=False),
    "String.HexDecode": TotalUdf(("String?",), "String?", automap=False, blocks=True),
    # TCheckAllChars in unicode_base_udf.h visits each code point of
    # a well-formed Utf8 value. Its character tables are left abstract.
    **{"Unicode.Is" + kind: TotalUdf(("Utf8",), "Bool", blocks=True)
       for kind in ("Ascii", "Space", "Upper", "Lower", "Digit", "Alpha", "Alnum", "Hex")},
}

_TYPES = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {"Bool"}
DOUBLE_FUNCTIONS = {
    "Math.Abs": "abs_double", "Math.IsNaN": "is_nan_double", "Math.IsInf": "is_inf_double",
    "Math.IsFinite": "is_finite_double", "Math.Sqrt": "sqrt_double", "Math.Floor": "floor_double",
    "Math.Ceil": "ceil_double", "Math.Trunc": "trunc_double",
}
CALENDAR_FIELDS = {
    "DateTime2.GetYear": "utc_year", "DateTime2.GetMonth": "utc_month",
    "DateTime2.GetDayOfMonth": "utc_day", "DateTime2.GetDayOfWeek": "utc_weekday",
    "DateTime2.GetDayOfYear": "utc_ordinal", "DateTime2.GetWeekOfYear": "utc_week",
    "DateTime2.GetWeekOfYearIso8601": "utc_iso_week",
}
MAKE_UTC = {"DateTime2.MakeDate": "to_date", "DateTime2.MakeDatetime": "to_datetime",
            "DateTime2.MakeTimestamp": "to_timestamp"}
START_PERIOD = {"DateTime2.StartOf" + kind.removeprefix("utc_start_").title(): kind for kind in UTC_START}
CLOCK_FIELDS = {
    "DateTime2.GetHour": "utc_hour", "DateTime2.GetMinute": "utc_minute", "DateTime2.GetSecond": "utc_second",
    "DateTime2.GetMillisecondOfSecond": "utc_millisecond", "DateTime2.GetMicrosecondOfSecond": "utc_microsecond",
}
READ_UNITS = {"DateTime2.To" + unit.title(): kind for kind, unit in TO_UNITS.items()}
BUILD_TIME = {
    "DateTime2." + ("Interval" if result == "Interval" else "") + "From" + unit.title(): kind
    for kind, (unit, _, result) in FROM_UNITS.items()
}
STRING_PREDICATES = {"String.Contains": "StringContains", "String.StartsWith": "StartsWith", "String.EndsWith": "EndsWith"}
ASCII_STRING_PREDICATES = {
    "String._yql_AsciiEqualsIgnoreCase": "EqualsIgnoreCase",
    "String._yql_AsciiStartsWithIgnoreCase": "StartsWithIgnoreCase",
    "String._yql_AsciiEndsWithIgnoreCase": "EndsWithIgnoreCase",
    "String._yql_AsciiContainsIgnoreCase": "StringContainsIgnoreCase",
}
_SPECIAL = {*ASCII_CASE, *UNICODE_CASE, *UNICODE_TEXT, *STRING_PREDICATES,
            *ASCII_STRING_PREDICATES,
            "Math.Round", "DateTime2.Parse", "DateTime2.Split", *DOUBLE_FUNCTIONS,
            *CALENDAR_FIELDS, *MAKE_UTC, *CLOCK_FIELDS, *READ_UNITS, *BUILD_TIME,
            "DateTime2.MakeTzTimestamp", *START_PERIOD}


def load_assumptions(path):
    """Load a user assertion, never a rule supplied by a captured plan."""
    doc, digest = load_json_artifact(path)
    keys(doc, {"format", "functions"})
    require(doc["format"] == "total-deterministic-udfs-v1", "unknown UDF contract format")
    entries = doc["functions"]
    require(type(entries) is list and 1 <= len(entries) <= 128, "expected 1 to 128 total UDF contracts")
    contracts = {}
    for item in entries:
        keys(item, {"name", "args", "result", "automap", "blocks"})
        name, args = item["name"], item["args"]
        require(type(name) is str and len(name) <= 128 and re.fullmatch(r"[a-zA-Z_]\w*\.[a-zA-Z_]\w*", name, re.ASCII),
                "expected Module.Function UDF name")
        require(name not in REVIEWED and name not in _SPECIAL and name not in contracts,
                f"duplicate or reserved UDF contract {name}")
        require(type(args) is list and 1 <= len(args) <= 16, "expected 1 to 16 UDF arguments")
        require(all(type(t) is str and t.removesuffix("?") in _TYPES for t in [*args, item["result"]]),
                "unsupported UDF contract scalar type")
        require(type(item["automap"]) is bool and type(item["blocks"]) is bool, "expected boolean UDF settings")
        contracts[name] = TotalUdf(tuple(args), item["result"], item["automap"], item["blocks"])
    return contracts, {**doc, "sha256": digest}


def total_call(identity, values, result):
    """Nullable presence and value are shared on identical typed arguments."""
    name, nullable = result.removesuffix("?"), result.endswith("?")
    return Scalar({"kind": "opaque", "fingerprint": NATIVE_UDF_FINGERPRINT_PREFIX + identity,
                   "args": [v.expression for v in values], "type": name, "nullable": nullable}, name, nullable)


def abstract_cast(source: Scalar, target) -> Scalar | None:
    """Total SafeCast overloads whose result is transported symbolically.

    Pass only present values to the function. Allow an extra NULL
    result only for conversions that can fail on a present input.
    """
    src = source.type
    dst, nullable = target
    if src in STRING_TYPES:
        if dst not in {"Bool", "Double", "Float", "Datetime"} and not is_decimal_type(dst):
            return None
        if source.expression["kind"] == "literal":
            if is_decimal_type(dst) or dst == "Datetime" and DATE_ONLY.fullmatch(source.expression["value"]):
                return None  # Preserve the checked literal folds.
        fallible = True
    elif src == "Double" and dst in STRING_TYPES | {"Bool", "Float"}:
        fallible = dst == "Bool"
    elif is_decimal_type(src) and dst in STRING_TYPES | {"Double", "Float"}:
        fallible = False
    elif dst == "Float" and (src in INTEGER_TYPES or src in UTC_TYPES or src == "Bool"):
        fallible = False
    else:
        return None
    require(nullable or not (source.nullable or fallible), "SafeCast can return NULL")
    arg = Scalar({"kind": "bound", "depth": 0}, src, False) if source.nullable else source
    value = total_call(f"builtin:SafeCast.{src}To{dst}", [arg], dst + ("?" if fallible else ""))
    if nullable and not fallible:
        value = _just("Just", [value])
    if not source.nullable:
        return value
    return Scalar({"kind": "if_present", "optional": source.expression, "present": value.expression,
                   "missing": {"kind": "null", "type": dst}, "type": dst, "nullable": True}, dst, True)


def _dynumber_literal(value: Scalar) -> tuple[bool, str, str] | None:
    """Canonical identity of an admitted SafeCast, never of an opaque column.

    For exponent-free decimals of at most 38 digits ParseDyNumberString
    (yql/essentials/types/dynumber/dynumber.cpp) always succeeds. The power
    lies within [-38, 38]. Its packed digits omit leading integer and trailing
    fractional zeros, and zero has a single representation. Keep the decimal
    point here so the power remains recoverable. No floating conversion.
    """
    call = value.expression
    if (call["kind"] != "opaque"
            or call["fingerprint"] != NATIVE_UDF_FINGERPRINT_PREFIX + "builtin:SafeCast.DyNumber"
            or len(call["args"]) != 1):
        return None
    arg = call["args"][0]
    if arg["kind"] != "literal" or arg["type"] != "String":
        return None
    match = re.fullmatch(r"([+-]?)([0-9]+)(?:\.([0-9]+))?", arg["value"])
    if match is None:
        return None
    sign, whole, fraction = match.groups("")
    if len(whole) + len(fraction) > 38:
        return None
    whole, fraction = whole.lstrip("0"), fraction.rstrip("0")
    negative = sign == "-" and bool(whole or fraction)
    return negative, whole, fraction


def dynumber_equal(left: Scalar, right: Scalar) -> Scalar:
    a, b = _dynumber_literal(left), _dynumber_literal(right)
    if a is None or b is None:
        return total_call("builtin:DyNumber.Equal", [left, right], "Bool?")
    result = Scalar({"kind": "literal", "type": "Bool", "value": a == b}, "Bool", False)
    return _just("Just", [result])


JSON_SCALAR = "builtin:JsonValue.NullOnEmptyOrError"
JSON_STORAGE = "storage:KqpOlapJsonValue"


def json_member_name(path):
    """Recognize one static member without evaluating JSONPath escapes."""
    if not isinstance(path, str) or not path.startswith("$."):
        return None
    name = path[2:]
    # In JsonPath.g, UNDERSCORE precedes IDENTIFIER. The single character
    # ties on length and is not an identifier. Longer identifiers can use
    # underscores, and ID_CORE also includes a dollar sign.
    if name != "_" and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9$]*", name):
        return name
    if len(name) > 2 and name[0] in ('"', "'") and name[-1] == name[0]:
        value = name[1:-1]
        if value.isprintable() and name[0] not in value and "\\" not in value:
            return value
    return None


def json_member(document, key, *, storage=False):
    require(document.type == "JsonDocument" and key.signature == ("Utf8", False)
            and key.expression["kind"] == "literal"
            and json_member_name(key.expression["value"]) is not None,
            "JsonValue requires a static single-member path")
    # A storage kernel can implement different path or output conversions.
    # Sharing a function with YQL would assume the very rewrite under test.
    return total_call(JSON_STORAGE if storage else JSON_SCALAR, [document, key], "Utf8?")
