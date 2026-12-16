"""Exact scalar identities supported by semantic snapshot version one."""

from . import decimal, regexp

BOOL = "Bool"
DATE = "Date"
DOUBLE = "Double"
VOID = "Void"
# DataShard cells are capped at 16 MiB. ColumnShard Arrow binary offsets
# are nonnegative signed 32-bit integers. This bound holds for either store.
MAX_STORED_TEXT_BYTES = 2**31 - 1
STORED_TEXT_BYTES = {"row": 16 * 1024**2, "column": MAX_STORED_TEXT_BYTES}

# Mirrors NYql::NUdf::MAX_DATE.  Date is an unsigned day-since-epoch value and
# this upper bound is non-inclusive.
MAX_DATE = 49_673
MICROS_PER_UNIT = {
    "Date": 86_400_000_000, "Datetime": 1_000_000, "Timestamp": 1, "Interval": 1,
    "Date32": 86_400_000_000, "Datetime64": 1_000_000, "Timestamp64": 1, "Interval64": 1,
}
MAX_TIMESTAMP = MAX_DATE * MICROS_PER_UNIT["Date"]
MIN_TIMESTAMP64 = -4_611_669_897_600_000_000
MAX_TIMESTAMP64 = 4_611_669_811_199_999_999
MAX_INTERVAL64 = MAX_TIMESTAMP64 - MIN_TIMESTAMP64
# Inclusive lower and exclusive upper bounds, mirroring udf_data_type.h.
DATE_TIME_BOUNDS = {
    DATE: (0, MAX_DATE),
    "Datetime": (0, MAX_DATE * 86_400),
    "Timestamp": (0, MAX_TIMESTAMP),
    "Interval": (1 - MAX_TIMESTAMP, MAX_TIMESTAMP),
    "Date32": (-53_375_809, 53_375_808),
    "Datetime64": (-4_611_669_897_600, 4_611_669_811_200),
    "Timestamp64": (MIN_TIMESTAMP64, MAX_TIMESTAMP64 + 1),
    "Interval64": (-MAX_INTERVAL64, MAX_INTERVAL64 + 1),
}

# Calendar UDFs below only accept ordinary UTC instants. Extended instants
# share their unit conversions but include dates before 1970.
UTC_TYPES = {"Date": "Uint16", "Datetime": "Uint32", "Timestamp": "Uint64"}
EXTENDED_TIME = {"Date32": "Int32", "Datetime64": "Int64", "Timestamp64": "Int64", "Interval64": "Int64"}
INTERVALS = frozenset({"Interval", "Interval64"})
TEMPORAL_LAYOUTS = {**UTC_TYPES, "Interval": "Int64", **EXTENDED_TIME}
TEMPORAL_CASTS = {f"to_{name.lower()}": name for name in TEMPORAL_LAYOUTS}
# Only derived values with timezone id 0 are admitted. Keep this result
# distinct from a Timestamp, even though its payload is the same instant.
TZ_TIMESTAMP = "TzTimestamp"
UTC_START = frozenset(f"utc_start_{unit}" for unit in ("year", "quarter", "month", "week", "day"))
UTC_COMPONENTS = {
    "utc_year": "Uint16", "utc_month": "Uint8", "utc_day": "Uint8",
    "utc_weekday": "Uint8", "utc_ordinal": "Uint16", "utc_week": "Uint8", "utc_iso_week": "Uint8",
    "utc_hour": "Uint8", "utc_minute": "Uint8", "utc_second": "Uint8",
    "utc_millisecond": "Uint32", "utc_microsecond": "Uint32",
}
UNIT_MICROS = {
    "days": MICROS_PER_UNIT["Date"], "hours": 3_600_000_000, "minutes": 60_000_000,
    "seconds": 1_000_000, "milliseconds": 1_000, "microseconds": 1,
}
EPOCH_UNITS = {"seconds": "Uint32", "milliseconds": "Uint64", "microseconds": "Uint64"}
INTERVAL_UNITS = {unit: "Int64" if unit in EPOCH_UNITS else "Int32" for unit in UNIT_MICROS}
TO_UNITS = {f"to_{unit}": unit for unit in UNIT_MICROS}
FROM_UNITS = {
    **{f"timestamp_from_{unit}": (unit, source, "Timestamp") for unit, source in EPOCH_UNITS.items()},
    **{f"interval_from_{unit}": (unit, source, "Interval") for unit, source in INTERVAL_UNITS.items()},
}
TEMPORAL_UNARY = frozenset({"temporal_to_int", "int_to_utc", *TEMPORAL_CASTS, *UTC_COMPONENTS,
                            *TO_UNITS, *FROM_UNITS, *UTC_START})


def temporal_peers(left: str, right: str) -> bool:
    """Instants compare with instants and durations with durations."""
    return (left in TEMPORAL_LAYOUTS and right in TEMPORAL_LAYOUTS
            and (left in INTERVALS) == (right in INTERVALS))


def narrows_time(source: str, target: str) -> bool:
    return source in EXTENDED_TIME and target in TEMPORAL_LAYOUTS and target not in EXTENDED_TIME


def microsecond_type(name: str) -> str:
    if name in INTERVALS:
        return name
    return "Timestamp64" if name in EXTENDED_TIME else "Timestamp"


def temporal_result(kind: str, source: str) -> str | None:
    if kind in TEMPORAL_CASTS:
        target = TEMPORAL_CASTS[kind]
        return target if temporal_peers(source, target) else None
    if kind in FROM_UNITS:
        _, expected, result = FROM_UNITS[kind]
        return result if source == expected else None
    if kind in TO_UNITS:
        unit = TO_UNITS[kind]
        if source == "Interval":
            return INTERVAL_UNITS[unit]
        return EPOCH_UNITS.get(unit) if source in UTC_TYPES else None
    if source in UTC_TYPES:
        if kind in UTC_START:
            return TZ_TIMESTAMP
        return UTC_COMPONENTS.get(kind)
    return None


def temporal_int_fits(source: str, target: str) -> bool:
    low, high = DATE_TIME_BOUNDS[source]
    minimum, maximum = integer_bounds(target)
    return minimum <= low and high <= maximum


def integer_fits_utc(source: str, target: str) -> bool:
    low, high = integer_bounds(source)
    minimum, maximum = DATE_TIME_BOUNDS[target]
    return minimum <= low and high <= maximum


def temporal_arithmetic(operation: str, left: str, right: str) -> tuple[str, bool] | None:
    """MiniKQL overload result and whether arithmetic itself can produce NULL."""
    if operation not in {"add", "sub"} or left not in MICROS_PER_UNIT or right not in MICROS_PER_UNIT:
        return None
    duration = "Interval64" if left in EXTENDED_TIME or right in EXTENDED_TIME else "Interval"
    if left in INTERVALS and right in INTERVALS:
        return duration, True
    if right in INTERVALS:
        return left, True
    if left in INTERVALS:
        return (right, True) if operation == "add" else None
    return (duration, False) if operation == "sub" else None


INTEGER_TYPES = frozenset(
    {
        "Int8",
        "Int16",
        "Int32",
        "Int64",
        "Uint8",
        "Uint16",
        "Uint32",
        "Uint64",
    }
)

STRING_TYPES = frozenset({"String", "Utf8"})
# Both -2**63 and 2**64 - 1 take twenty decimal bytes including any sign.
MAX_FORMATTED_INTEGER_BYTES = 20
ASCII_CASE = ("String.AsciiToLower", "String.AsciiToUpper", "String.AsciiToTitle")
ASCII_PREDICATES = ("StringContainsIgnoreCase", "StartsWithIgnoreCase", "EndsWithIgnoreCase", "EqualsIgnoreCase")
TOTAL_TEXT_PREDICATES = (*ASCII_PREDICATES, *regexp.OPERATIONS, "Like", "ILike")
UNICODE_CASE = ("Unicode.ToLower", "Unicode.ToUpper", "Unicode.ToTitle")
# Each accepted operation is total on valid Utf8. ReplaceAll is limited
# to non-growing replacements by the expression validator.
UNICODE_TEXT = {"Unicode.GetLength": 1, "Unicode.Strip": 1, "Unicode.Substring": 3, "Unicode.ReplaceAll": 3}
UTC_FORMAT_BYTES = {"FormatDate": 10, "FormatDatetime": 20, "FormatTimestamp": 27}
TEXT_CONVERSIONS = frozenset({"ParseInteger", "FormatInteger", *ASCII_CASE, *UTC_FORMAT_BYTES})


def sum_result_type(input_type: str) -> str | None:
    """Modeled subset of YQL GetSumResultType, before applying optionality."""
    if input_type in INTEGER_TYPES:
        return "Uint64" if input_type.startswith("Uint") else "Int64"
    return decimal.sum_type(input_type)


# Separate allowlists for two independent runtime implementations.
# Decimal also requires validation of its precision and scale.
NULL_EQUAL_JOIN_TYPES = INTEGER_TYPES | STRING_TYPES | {BOOL, DATE, "Datetime", "Timestamp"}
STABLE_PICKLE_TYPES = INTEGER_TYPES | STRING_TYPES | {BOOL, DATE, "Datetime", "Timestamp"}
# Opaque input tokens support identity and transport only. Their arbitrary
# SMT representatives cannot be decoded into concrete database witnesses.
OPAQUE_INPUT_TYPES = frozenset({"JsonDocument", "DyNumber", "Float"})
FIXED_SCALAR_TYPES = frozenset({BOOL, DOUBLE, TZ_TIMESTAMP, *DATE_TIME_BOUNDS}) | INTEGER_TYPES | STRING_TYPES | OPAQUE_INPUT_TYPES


def is_decimal_type(scalar_type: str) -> bool:
    return decimal.is_type(scalar_type)


def supports_stable_pickle(scalar_type: str | None) -> bool:
    """Same-type packed equality, including a single optional layer."""
    return isinstance(scalar_type, str) and (scalar_type in STABLE_PICKLE_TYPES or is_decimal_type(scalar_type))


def supports_null_equal_join(scalar_type: str) -> bool:
    """BlockHashJoin compares the stored key including Decimal NaN."""
    return scalar_type in NULL_EQUAL_JOIN_TYPES or is_decimal_type(scalar_type)


def key_matches_itself(scalar_type: str, nullable: bool, *, equal_nulls: bool) -> bool:
    """Can a validated join always reattach a key to its exact copy?"""
    # Grouping equality includes NULL and Decimal NaN. Ordinary equality
    # misses either value, even when the Decimal column is required.
    return equal_nulls or (not nullable and (
        scalar_type in INTEGER_TYPES or scalar_type in STRING_TYPES
        or scalar_type in DATE_TIME_BOUNDS or scalar_type == BOOL
    ))


def is_scalar_type(scalar_type: str) -> bool:
    return scalar_type in FIXED_SCALAR_TYPES or is_decimal_type(scalar_type)


def partition_reduction_type(function: str, dtype: str, nullable: bool, *, explicit_frame=False) -> tuple[str, bool] | None:
    """Whole frames include the current row. COUNT is required even on all-NULL input."""
    if function == "count":
        if (dtype == VOID and not nullable) or (is_scalar_type(dtype) and dtype not in OPAQUE_INPUT_TYPES):
            return "Uint64", False
        return None
    if explicit_frame and function == "sum" and dtype == "Interval":
        return "Interval", True
    if explicit_frame and function in {"min", "max"} and is_decimal_type(dtype):
        return dtype, nullable
    if explicit_frame and dtype in INTEGER_TYPES:
        if function in {"min", "max"}:
            return dtype, nullable
        if function == "avg":
            return DOUBLE, nullable
        if function == "sum":
            return sum_result_type(dtype), nullable
        return None
    result = decimal.window_type(function, dtype)
    return (result, nullable) if result is not None else None


def integer_width(scalar_type: str) -> int | None:
    if scalar_type.startswith("Uint"):
        suffix = scalar_type[4:]
    elif scalar_type.startswith("Int"):
        suffix = scalar_type[3:]
    else:
        return None
    return int(suffix) if suffix in {"8", "16", "32", "64"} else None


def integer_bounds(scalar_type: str) -> tuple[int, int] | None:
    """Inclusive lower and exclusive upper bounds for one YQL integer type."""

    width = integer_width(scalar_type)
    if width is None:
        return None
    if scalar_type.startswith("Uint"):
        return 0, 1 << width
    half = 1 << (width - 1)
    return -half, half


BIT_SHIFTS = frozenset({"shift_left", "shift_right", "rotate_left", "rotate_right"})
BIT_BINARY = BIT_SHIFTS | {"bit_and", "bit_or", "bit_xor"}
BIT_OPERATIONS = BIT_BINARY | {"bit_not"}


def bit_result(kind: str, operands: tuple[tuple[str, bool], ...]) -> tuple[str, bool] | None:
    """MiniKQL registers unsigned operands, with a required Uint8 shift count."""
    if kind not in BIT_OPERATIONS or len(operands) != (1 if kind == "bit_not" else 2):
        return None
    if any(t not in INTEGER_TYPES or not t.startswith("Uint") for t, _ in operands):
        return None
    if kind in BIT_SHIFTS:
        return operands[0] if operands[1] == ("Uint8", False) else None
    widest = max((t for t, _ in operands), key=integer_width)
    return widest, any(nullable for _, nullable in operands)


def integer_arithmetic_type(left: str, right: str) -> str | None:
    """MiniKQL binary integral overloads use the wider slot, signed on a tie."""
    if left not in INTEGER_TYPES or right not in INTEGER_TYPES:
        return None
    return max((left, right), key=lambda t: (integer_width(t), t.startswith("Int")))


def integer_comparison_compatible(left: str, right: str) -> bool:
    """Whether YQL's common integer type preserves both operands exactly."""

    left_width = integer_width(left)
    right_width = integer_width(right)
    if left_width is None or right_width is None:
        return False
    left_signed = left.startswith("Int")
    right_signed = right.startswith("Int")
    if left_signed == right_signed:
        return True
    signed_width = left_width if left_signed else right_width
    unsigned_width = right_width if left_signed else left_width
    return signed_width > unsigned_width


def ordinary_integer_comparison_compatible(left: str, right: str) -> bool:
    """Whether ordinary DataCompare has exact mathematical-integer semantics."""

    return left in INTEGER_TYPES and right in INTEGER_TYPES


def equality_comparison_compatible(left: str, right: str) -> bool:
    """Whether ordinary equality compares both scalar values without loss."""

    if DOUBLE in {left, right} or OPAQUE_INPUT_TYPES.intersection((left, right)):
        return False
    return (
        left == right
        or ordinary_integer_comparison_compatible(left, right)
        or string_comparison_compatible(left, right)
        or decimal_comparison_compatible(left, right)
    )


def static_in_comparison_compatible(left: str, right: str) -> bool:
    """Static IN admits lossless integers and raw-byte String/Utf8 equality."""

    if DOUBLE in {left, right} or OPAQUE_INPUT_TYPES.intersection((left, right)):
        return False
    return (
        left == right
        or integer_comparison_compatible(left, right)
        or string_comparison_compatible(left, right)
    )


def shuffle_key_type(hash_function: str, scalar_type: str) -> str:
    """Identity of the per-key runtime hash used in a DQ partition vector."""
    if scalar_type in STRING_TYPES:
        return "String/Utf8"
    if hash_function == "HashV2" and scalar_type in INTEGER_TYPES:
        # Row and block V2 hash the unwrapped DataType. Both reach
        # GetIntegerHash<T>, whose integral std::hash is a cast to size_t.
        return "integer"
    if hash_function == "HashV2" and (dtype := decimal.parse_type(scalar_type)):
        # DQ hashes the two halves of the stored coefficient before the
        # join converts keys to a common scale. Equal values share a code
        # across precision changes but can be routed apart across scales.
        return f"Decimal(scale={dtype.scale})"
    return scalar_type


def string_comparison_compatible(left: str, right: str) -> bool:
    """YQL compares String and Utf8 by their common raw byte representation."""

    return left in STRING_TYPES and right in STRING_TYPES


def decimal_comparison_compatible(left: str, right: str) -> bool:
    left_decimal = is_decimal_type(left)
    right_decimal = is_decimal_type(right)
    compatible_families = (
        (left_decimal and (right_decimal or right in INTEGER_TYPES))
        or (right_decimal and left in INTEGER_TYPES)
    )
    return compatible_families and decimal.alignment_supported(left, right)


def ordering_comparison_compatible(left: str, right: str) -> bool:
    return (
        ordinary_integer_comparison_compatible(left, right)
        or string_comparison_compatible(left, right)
        or (left == right and left in DATE_TIME_BOUNDS)
        or decimal_comparison_compatible(left, right)
    )


def is_ascii_needle(value: str | bytes) -> bool:
    """Simple ILIKE kernel domain. strnicmp can stop at an embedded NUL."""
    return bool(value) and value.isascii() and ("\0" not in value if isinstance(value, str) else b"\0" not in value)


def family(scalar_type: str) -> str:
    if scalar_type == VOID:
        return "unit"
    if scalar_type == BOOL:
        return "bool"
    if scalar_type in INTEGER_TYPES:
        return "int"
    if scalar_type in STRING_TYPES:
        return "string"
    if scalar_type in DATE_TIME_BOUNDS:
        return "date"
    if scalar_type == DOUBLE:
        return "carrier"
    if is_decimal_type(scalar_type) or scalar_type in OPAQUE_INPUT_TYPES or scalar_type == TZ_TIMESTAMP:
        return "atom"
    raise ValueError(f"unsupported scalar type {scalar_type!r}")


def is_ordered_type(scalar_type: str) -> bool:
    return (
        scalar_type in INTEGER_TYPES
        or scalar_type in STRING_TYPES
        or scalar_type in DATE_TIME_BOUNDS
        or is_decimal_type(scalar_type)
    )


SCALAR_EXTREMA = frozenset({"least", "greatest"})


def supports_scalar_extrema(scalar_type: str) -> bool:
    """Data slots with reviewed MiniKQL scalar Min and Max overloads."""
    return scalar_type in {BOOL, DOUBLE} or (is_ordered_type(scalar_type) and scalar_type != "Timestamp64")


def is_exact_group_type(scalar_type: str) -> bool:
    """Grouping preserves one exact value, including NULL and Decimal NaN.

    These types also support MIN on a singleton. Ordinary join equality
    has different semantics, see key_matches_itself.
    """
    return scalar_type == BOOL or is_ordered_type(scalar_type)
