"""Closed descriptors for total deterministic scalar calls.

An unrecognized callable, a shape hash and CSE safety are insufficient to
establish totality. Additional UDFs require an explicit caller assumption.
"""

from dataclasses import dataclass
import re

from rbo_verifier.ir import NATIVE_UDF_FINGERPRINT_PREFIX
from rbo_verifier.types import ASCII_CASE, DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES
from .archive import keys, load_json_artifact, require
from .scalars import Scalar, _just


@dataclass(frozen=True)
class TotalUdf:
    args: tuple[str, ...]
    result: str
    automap: bool = True
    blocks: bool = False


# Strict UDFs with the default configuration, no captures and no hidden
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
    "String.HexDecode": TotalUdf(("String?",), "String?", automap=False, blocks=True),
}

_TYPES = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {"Bool"}
DOUBLE_FUNCTIONS = {
    "Math.Abs": "abs_double", "Math.IsNaN": "is_nan_double", "Math.IsInf": "is_inf_double",
    "Math.IsFinite": "is_finite_double", "Math.Sqrt": "sqrt_double", "Math.Floor": "floor_double",
    "Math.Ceil": "ceil_double", "Math.Trunc": "trunc_double",
}
_SPECIAL = {*ASCII_CASE, "Math.Round", "Unicode.ToUpper", "DateTime2.IntervalFromDays", "DateTime2.GetYear",
            "DateTime2.Parse", "DateTime2.Split", "DateTime2.MakeDate", *DOUBLE_FUNCTIONS}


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
