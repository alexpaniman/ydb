"""Typed YQL operations over the verifier's scalar IR."""

from dataclasses import dataclass
from datetime import date
from decimal import Decimal, InvalidOperation
import math
import re
import struct

from rbo_verifier import decimal, products
from rbo_verifier.ir import NATIVE_UDF_FINGERPRINT_PREFIX
from rbo_verifier.types import (
    ASCII_PREDICATES, FLOAT_TYPES,
    DATE_TIME_BOUNDS, INTEGER_TYPES, MICROS_PER_UNIT, STRING_TYPES, bit_result, equality_comparison_compatible, integer_bounds,
    integer_arithmetic_type, integer_cast_is_complete, integer_fits_utc, is_ascii_needle, is_decimal_type,
    ordering_comparison_compatible,
    supports_scalar_extrema,
    INTERVALS, TEMPORAL_LAYOUTS, UTC_TYPES, narrows_time, supports_stable_pickle, temporal_arithmetic, temporal_peers,
)

from .archive import AdapterError, require


@dataclass(frozen=True)
class Scalar:
    expression: dict
    type: str
    nullable: bool
    # Exact non-optional expression when this Optional is statically present.
    guaranteed_value: dict | None = None

    @property
    def signature(self):
        return self.type, self.nullable


def _boolean_call(name, args):
    require(all(arg.type == "Bool" for arg in args), f"{name} requires Bool operands")
    require(len(args) == 1 if name == "Not" else len(args) >= 1,
            f"invalid {name} arity")
    if name == "Not":
        expression = {"kind": "not", "arg": args[0].expression}
    else:
        expression = {"kind": name.lower(), "args": [arg.expression for arg in args]}
    return Scalar(expression, "Bool", any(arg.nullable for arg in args))


AGGREGATE_EQUALITY = ("AggrEquals", "AggrNotEquals")
NULL_SAFE_EQUALITY = ("IsNotDistinctFrom", "IsDistinctFrom", *AGGREGATE_EQUALITY)
EQUALITY_CALLS = ("==", "!=", *NULL_SAFE_EQUALITY)
COMPARISON_CALLS = (*EQUALITY_CALLS, "<", "<=", ">", ">=")


def _mixed_distinct(name, args):
    """YQL unwraps optionals before choosing equality on different numeric slots.

    OptimizeDistinctFrom selects ordinary equality for two present
    operands of different types. In particular two NaNs compare unequal.
    AggrEqualOpt still equates two missing inputs.
    """
    same = _comparison("==", args)
    if same.nullable:
        present = _boolean_call("Or", [_exists("Exists", [a]) for a in args])
        same = _coalesce("Coalesce", [same, _boolean_call("Not", [present])])
    return same if name == "IsNotDistinctFrom" else _boolean_call("Not", [same])


def floating_operands(args):
    """Promote only an integer operand, using the other operand's slot.

    The encoder aligns two floating widths for comparison without a
    materialized cast. Neither original payload is replaced.
    """
    slots = {arg.type for arg in args}
    target = "Double" if "Double" in slots else "Float"
    require(target in slots and slots <= FLOAT_TYPES | INTEGER_TYPES, f"unsupported {target} comparison operands")
    return [numeric_cast("Convert", arg, (target, arg.nullable)) if arg.type in INTEGER_TYPES else arg
            for arg in args]


def _comparison(name, args):
    equality = name in EQUALITY_CALLS
    null_safe = name in NULL_SAFE_EQUALITY
    compatible = equality_comparison_compatible if equality else ordering_comparison_compatible
    require(len(args) == 2, "comparison needs two operands")
    if name in AGGREGATE_EQUALITY:
        require(args[0].signature == args[1].signature, f"{name} requires identical operand types")
    elif (null_safe and args[0].type != args[1].type
          and any(a.type in FLOAT_TYPES or is_decimal_type(a.type) for a in args)):
        return _mixed_distinct(name, args)
    if args[0].type != args[1].type and temporal_peers(args[0].type, args[1].type):
        # Compare exact signed microseconds. The core deliberately rejects
        # raw comparisons between different temporal slots.
        common = "Interval64" if args[0].type in INTERVALS else "Timestamp64"
        args = [numeric_cast("SafeCast", arg, (common, arg.nullable)) for arg in args]
    if any(arg.type in FLOAT_TYPES for arg in args):
        args = floating_operands(args)
    else:
        require(compatible(args[0].type, args[1].type), "unsupported comparison operands")
    expression = {"kind": "eq" if equality else {"<": "lt", "<=": "lte", ">": "gt", ">=": "gte"}[name],
                  "left": args[0].expression, "right": args[1].expression}
    if null_safe:
        expression["null_safe"] = True
    if name in {"!=", "IsDistinctFrom", "AggrNotEquals"}:
        expression = {"kind": "not", "arg": expression}
    nullable = any(arg.nullable for arg in args) or products.has_nullable_field(args[0].type)
    return Scalar(expression, "Bool", not null_safe and nullable)


def tuple_comparison(name, left, right):
    """Mirror SqlEqualTuples and SqlCompareTuplesImpl for equal-width rows."""
    require(name in {"==", "!=", "<", "<=", ">", ">="} and 1 <= len(left) == len(right) <= 32,
            "expected equal nonempty tuple widths up to 32")

    def compare(operator, pair):
        # A bare Null has no data slot and gives an unknown comparison.
        if None in pair:
            return Scalar({"kind": "null", "type": "Bool"}, "Bool", True)
        return _comparison(operator, pair)

    pairs = list(zip(left, right))
    if name in {"==", "!="}:
        # One definite difference settles inequality even beside a NULL.
        return _boolean_call("And" if name == "==" else "Or", [compare(name, p) for p in pairs])

    # Continue only on a definite tie. A missing component yields NULL
    # even if a later component would settle the order.
    result = compare(name, pairs[-1])
    for pair in reversed(pairs[:-1]):
        equal = compare("==", pair)
        if equal.nullable:
            false = Scalar({"kind": "literal", "type": "Bool", "value": False}, "Bool", False)
            equal = _coalesce("Coalesce", [equal, false])
        result = _conditional("If", [equal, result, compare(name[0], pair)])
    return result


def _exists(name, args):
    require(len(args) == 1, "Exists requires one operand")
    return Scalar({"kind": "exists", "arg": args[0].expression}, "Bool", False)


_BIT_OPERATIONS = {
    "BitAnd": "bit_and", "BitOr": "bit_or", "BitXor": "bit_xor", "BitNot": "bit_not",
    "ShiftLeft": "shift_left", "ShiftRight": "shift_right", "RotLeft": "rotate_left", "RotRight": "rotate_right",
}


def _extremum(name, args):
    require(len(args) >= 2 and supports_scalar_extrema(args[0].type)
            and all(a.signature == args[0].signature for a in args),
            f"{name} requires at least two operands converted to the same supported type")
    dtype, nullable = args[0].signature

    def combine(begin, end):
        # TProgramBuilder::BuildMinMax splits at size / 2. Retain the
        # captured order even when YQL sets its unordered children flag.
        if end == begin + 1:
            return args[begin].expression
        middle = (begin + end) // 2
        return {"kind": "least" if name == "Min" else "greatest", "type": dtype, "nullable": nullable,
                "left": combine(begin, middle), "right": combine(middle, end)}

    return Scalar(combine(0, len(args)), dtype, nullable)


def _bit_operation(name, args):
    kind = _BIT_OPERATIONS[name]
    result = bit_result(kind, tuple(arg.signature for arg in args))
    require(result is not None, f"invalid {name} operand types or count")
    fields = ("arg",) if len(args) == 1 else ("left", "right")
    inputs = {field: arg.expression for field, arg in zip(fields, args)}
    return Scalar({"kind": kind, "type": result[0], "nullable": result[1], **inputs}, *result)


def _unary_numeric(name, args):
    require(len(args) == 1 and (args[0].type in INTEGER_TYPES or args[0].type == "Double"
                                or is_decimal_type(args[0].type)),
            f"{name} requires one numeric argument")
    arg = args[0]
    if name == "Plus":
        return arg
    if arg.type == "Double":
        # 0.0 - x would lose the sign of a negated positive zero.
        kind = "negate_double" if name == "Minus" else "abs_double"
    elif name == "Minus":
        # SafeNeg wraps in the input width. Decimal subtraction from
        # zero also preserves NaN and swaps the two infinities.
        value = 0 if arg.type in INTEGER_TYPES else decimal_literal("0", arg.type)
        zero = Scalar({"kind": "literal", "type": arg.type, "value": value}, arg.type, False)
        return _arithmetic("-", (zero, arg))
    else:
        kind = "integer_abs" if arg.type in INTEGER_TYPES else "decimal_abs"
    return Scalar({"kind": kind, "arg": arg.expression, "type": arg.type, "nullable": arg.nullable}, *arg.signature)


def ascii_predicate(name, args):
    """Share the exact simple ILIKE contract between YQL and ColumnShard."""
    require(name in ASCII_PREDICATES and len(args) == 2 and all(a.type in STRING_TYPES for a in args)
            and not args[1].nullable and args[1].expression["kind"] == "literal",
            "expected text and a literal for simple ILIKE")
    pattern = args[1].expression["value"]
    # ExpandContainsIgnoreCase dispatches non-ASCII patterns to RE2.
    require(is_ascii_needle(pattern), "expected nonempty NUL-free ASCII pattern")
    needle = {"kind": "literal", "type": "String", "value": pattern.lower()}
    return Scalar({"kind": "text_call", "name": name, "args": [args[0].expression, needle],
                   "type": "Bool", "nullable": False}, "Bool", False)


def _starts_with(name, args):
    require(len(args) == 2 and all(arg.type in {"String", "Utf8"} for arg in args),
            "StartsWith needs two byte strings")
    value, prefix = args
    if prefix.expression["kind"] != "literal":
        return _text_call(name, args)
    raw = prefix.expression["value"].encode("utf-8")
    if not raw:
        return _comparison("==", [value, value])
    # All strings with this byte prefix occupy one half-open lexicographic interval.
    # The current literal carrier represents bounds that are valid UTF-8.
    try:
        end = (raw[:-1] + bytes([raw[-1] + 1])).decode("utf-8")
    except UnicodeDecodeError:
        return _text_call(name, args)
    upper = Scalar({"kind": "literal", "type": prefix.type, "value": end}, prefix.type, False)
    return _boolean_call("And", [_comparison(">=", [value, prefix]), _comparison("<", [value, upper])])


def _size(name, args):
    require(len(args) == 1 and args[0].type in {"String", "Utf8"}, "Size requires one byte string")
    arg = args[0]
    if arg.expression["kind"] == "literal":
        return Scalar({"kind": "literal", "type": "Uint32", "value": len(arg.expression["value"].encode("utf-8"))},
                      "Uint32", False)
    return Scalar({"kind": "text_call", "name": name, "args": [arg.expression],
                   "type": "Uint32", "nullable": arg.nullable}, "Uint32", arg.nullable)


def _text_call(name, args):
    if name == "Substring":
        require(len(args) == 3 and args[0].type == "String" and all(a.type == "Uint32" for a in args[1:]),
                "Substring needs String and two Uint32 bounds")
        result, nullable = "String", args[0].nullable
    else:
        require(len(args) == 2 and all(a.type in {"String", "Utf8"} for a in args), f"{name} requires text operands")
        result = ("Utf8" if all(a.type == "Utf8" for a in args) else "String") if name == "Concat" else "Bool"
        nullable = any(a.nullable for a in args)
    if all(arg.expression["kind"] == "literal" for arg in args):
        source, *rest = [arg.expression["value"] for arg in args]
        if name == "Substring":
            sliced = source.encode("utf-8")[rest[0]:rest[0] + rest[1]]
            try:
                value = sliced.decode("utf-8")
            except UnicodeDecodeError:
                value = None
        elif name == "Concat":
            value = source + rest[0]
        elif name == "StringContains":
            value = rest[0] in source
        elif name == "EndsWith":
            value = source.endswith(rest[0])
        else:
            value = source.startswith(rest[0])
        if value is not None:
            return Scalar({"kind": "literal", "type": result, "value": value}, result, False)
    return Scalar({"kind": "text_call", "name": name, "args": [a.expression for a in args],
                   "type": result, "nullable": nullable}, result, nullable)


def _normal_double_quotient(left, right):
    """IEEE round-to-nearest, ties-to-even for two finite normal literals."""
    a, b = (int(value["bits"], 16) for value in (left, right))
    exponent_a, exponent_b = ((bits >> 52) & 0x7ff for bits in (a, b))
    if not (0 < exponent_a < 0x7ff and 0 < exponent_b < 0x7ff):
        return None
    unit = 1 << 52
    numerator, denominator = (unit | (bits & (unit - 1)) for bits in (a, b))
    exponent = exponent_a - exponent_b + 1023
    if numerator < denominator:
        numerator <<= 1
        exponent -= 1
    # Subnormal results need a different rounding position.
    if exponent <= 0:
        return None
    significand, remainder = divmod(numerator << 52, denominator)
    if 2 * remainder > denominator or (2 * remainder == denominator and significand % 2):
        significand += 1
    if significand == 2 * unit:
        significand = unit
        exponent += 1
    if exponent >= 0x7ff:
        return None
    sign = (a ^ b) & (1 << 63)
    return {"bits": f"{sign | (exponent << 52) | (significand - unit):016x}"}


def _integer_operand(arg, target):
    """MiniKQL converts both arguments to the registered result slot."""
    if integer_cast_is_complete(arg.type, target):
        return numeric_cast("Convert", arg, (target, arg.nullable))
    # Equal-width unsigned to signed, or a narrower signed integer to
    # unsigned. Out-of-range values wrap instead of becoming NULL.
    return Scalar({"kind": "wrap_integral", "arg": arg.expression, "type": target, "nullable": arg.nullable},
                  target, arg.nullable)


def float_literal(text):
    """Keep the original binary32 payload, including negative zero."""
    require(len(text) <= 128, "Float literal exceeds the length limit")
    double_literal(text)
    number = float(text)
    try:
        exact = Decimal(text) == Decimal.from_float(number)
    except InvalidOperation as error:
        raise AdapterError("invalid Float literal") from error
    require(exact and abs(number) <= float.fromhex("0x1.fffffep127")
            and struct.unpack(">f", struct.pack(">f", number))[0] == number,
            "expected an exactly representable Float literal")
    bits = {"bits": struct.pack(">f", number).hex()}
    return Scalar({"kind": "literal", "type": "Float", "value": bits}, "Float", False)


def _at_integer_zero(operation, args, otherwise):
    """Adding or subtracting a normal Float at integer zero only selects its sign."""
    if operation not in ("add", "sub") or all(a.type == "Float" for a in args):
        return otherwise
    index = 0 if args[0].type == "Float" else 1
    literal, integer = args[index], args[1 - index]
    if literal.expression["kind"] != "literal":
        return otherwise
    bits = int(literal.expression["value"]["bits"], 16)
    # Leave zero, subnormals and non-finite arithmetic abstract.
    if ((bits >> 23) & 0xff) in (0, 0xff):
        return otherwise
    if operation == "sub" and index == 1:
        bits ^= 1 << 31
    exact = Scalar({"kind": "literal", "type": "Float", "value": {"bits": f"{bits:08x}"}}, "Float", False)
    zero = Scalar({"kind": "literal", "type": integer.type, "value": 0}, integer.type, False)
    guard = _comparison("IsNotDistinctFrom", [integer, zero])
    return _conditional("If", [guard, exact, otherwise])


def _single_precision(operation, args):
    """A distinct total function for each binary32 operator and operand pair.

    The arguments keep their original slots. The function returns an
    arbitrary 32-bit pattern and propagates NULL from either operand.
    """
    require(all(a.type == "Float" or a.type in INTEGER_TYPES for a in args),
            "expected integers or Float values for single-precision arithmetic")
    if operation in ("div", "rem"):
        require(args[1].expression["kind"] == "literal", "expected a constant divisor for Float arithmetic")
        divisor = args[1].expression["value"]
        if args[1].type == "Float":
            divisor = int(divisor["bits"], 16) & ((1 << 31) - 1)  # Reject both signs of zero.
        require(divisor != 0, "expected a nonzero divisor for Float arithmetic")
    identity = f"builtin:Float.{operation}({args[0].type},{args[1].type})"
    value = Scalar({"kind": "opaque", "fingerprint": NATIVE_UDF_FINGERPRINT_PREFIX + identity,
                    "args": [arg.expression for arg in args], "type": "Float", "nullable": False}, "Float", False)
    value = _at_integer_zero(operation, args, value)
    for arg in args:
        if arg.nullable:
            missing = Scalar({"kind": "null", "type": "Float"}, "Float", True)
            value = _conditional("If", [_exists("Exists", [arg]), value, missing])
    return value


def _literal_shift(operation, args, result_type):
    """Fold a constant duration in whole result units, with no rounding."""
    if args[1].type not in INTERVALS:
        return None
    value, interval = (arg.guaranteed_value or arg.expression for arg in args)
    if value["kind"] != "literal" or interval["kind"] != "literal":
        return None
    offset, remainder = divmod(interval["value"], MICROS_PER_UNIT[result_type])
    if remainder:
        return None
    shifted = value["value"] + (offset if operation == "add" else -offset)
    low, high = DATE_TIME_BOUNDS[result_type]
    if not low <= shifted < high:
        return Scalar({"kind": "null", "type": result_type}, result_type, True)
    result = Scalar({"kind": "literal", "type": result_type, "value": shifted}, result_type, False)
    return _just("Just", [result])


def _arithmetic(name, args):
    require(len(args) == 2, "arithmetic needs two operands")
    operation = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem",
                 "DecimalMul": "mul", "DecimalDiv": "div", "DecimalMod": "rem"}[name]
    if any(arg.type == "Float" for arg in args):
        require(name in {"+", "-", "*", "/", "%"}, "invalid Float operator")
        if not any(arg.type == "Double" for arg in args):
            return _single_precision(operation, args)
        args = [numeric_cast("Convert", arg, ("Double", arg.nullable)) for arg in args]
    if name == "/" and all(arg.signature == ("Double", False) and arg.expression["kind"] == "literal" for arg in args):
        value = _normal_double_quotient(*(arg.expression["value"] for arg in args))
        if value is not None:
            return Scalar({"kind": "literal", "type": "Double", "value": value}, "Double", False)
    temporal = temporal_arithmetic(operation, args[0].type, args[1].type)
    if temporal is not None:
        result_type, can_overflow = temporal
        nullable = can_overflow or any(arg.nullable for arg in args)
        if (shifted := _literal_shift(operation, args, result_type)) is not None:
            return shifted
        return Scalar({"kind": operation, "type": result_type, "nullable": nullable,
                       "left": args[0].expression, "right": args[1].expression}, result_type, nullable)
    if name in {"DecimalMul", "DecimalDiv", "DecimalMod"}:
        require(len(args) == 2 and is_decimal_type(args[0].type) and
                (args[1].type == args[0].type or args[1].type in INTEGER_TYPES), "invalid Decimal arithmetic")
        nullable = any(arg.nullable for arg in args)
        return Scalar({"kind": operation, "type": args[0].type,
                       "nullable": nullable, "left": args[0].expression, "right": args[1].expression},
                      args[0].type, nullable)
    if args[0].type != args[1].type:
        numeric = {a.type for a in args}
        if "Double" in numeric and numeric <= INTEGER_TYPES | {"Double"}:
            args = [numeric_cast("Convert", a, ("Double", a.nullable)) for a in args]
        elif numeric <= INTEGER_TYPES:
            target = integer_arithmetic_type(args[0].type, args[1].type)
            args = [_integer_operand(a, target) for a in args]
    require(len(args) == 2 and args[0].type == args[1].type, "arithmetic operand types differ")
    scalar_type = args[0].type
    require(scalar_type == "Double" or scalar_type in INTEGER_TYPES or (name in {"+", "-"} and is_decimal_type(scalar_type)),
            "unsupported arithmetic operand type")
    nullable = (name in {"/", "%"} and scalar_type in INTEGER_TYPES) or any(arg.nullable for arg in args)
    return Scalar({"kind": operation, "type": scalar_type,
                   "nullable": nullable, "left": args[0].expression, "right": args[1].expression},
                  scalar_type, nullable)


def _conditional(name, args):
    require(len(args) == 3 and args[0].signature == ("Bool", False) and args[1].type == args[2].type,
            "If needs a Bool condition and matching branch types")
    condition, success, failure = args
    nullable = success.nullable or failure.nullable
    return Scalar({"kind": "if", "condition": condition.expression, "then": success.expression,
                   "else": failure.expression, "type": success.type, "nullable": nullable}, success.type, nullable)


def _optional_if(name, args):
    # KQP expands OptionalIf(p, v) to If(p, Just(v), Nothing).
    require(len(args) == 2 and not args[1].nullable, "OptionalIf needs a condition and a non-optional value")
    condition, value = args
    missing = Scalar({"kind": "null", "type": value.type}, value.type, True)
    return _conditional("If", [condition, value, missing])


def _just(name, args):
    require(len(args) == 1 and not args[0].nullable, "nested optional is unsupported")
    value = args[0]
    wrapped = _conditional("If", [
        Scalar({"kind": "literal", "type": "Bool", "value": True}, "Bool", False),
        value, Scalar({"kind": "null", "type": value.type}, value.type, True),
    ])
    return Scalar(wrapped.expression, value.type, True, value.expression)


def _unwrap(name, args):
    require(len(args) == 1 and args[0].nullable and args[0].guaranteed_value is not None,
            "Unwrap can raise on a reachable NULL")
    return Scalar(args[0].guaranteed_value, args[0].type, False)


def _coalesce(name, args):
    require(len(args) == 2 and args[0].nullable and args[0].type == args[1].type,
            "Coalesce needs an optional and a matching fallback")
    value, fallback = args
    if fallback.expression["kind"] == "literal" and value.guaranteed_value == fallback.expression:
        return fallback
    if fallback.guaranteed_value is not None:
        return _just("Just", [_coalesce(name, [value, _unwrap("Unwrap", [fallback])])])
    present = Scalar({"kind": "bound", "depth": 0}, value.type, False)
    if fallback.nullable:
        present = _just("Just", [present])
    return Scalar({"kind": "if_present", "optional": value.expression, "present": present.expression,
                   "missing": fallback.expression, "type": value.type, "nullable": fallback.nullable},
                  value.type, fallback.nullable)


DATE_ONLY = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}")


def _from_bool(source, target):
    """MiniKQL prints lower-case Boolean text and converts true to one."""
    name, nullable = target
    require(nullable == source.nullable, "Boolean conversion must preserve nullability")

    def literal(bit):
        if name in STRING_TYPES:
            value = "true" if bit else "false"
        elif name == "Double":
            value = double_literal(str(bit))
        else:
            value = bit
        return {"kind": "literal", "type": name, "value": value}

    # A missing condition selects neither branch of the IR conditional.
    return Scalar({"kind": "if", "condition": source.expression, "then": literal(1), "else": literal(0),
                   "type": name, "nullable": nullable}, *target)


def _strict_result(source, value, target, *, may_lose):
    """Apply the equality filter in ExpandCastOverOptionalData<true>.

    Failure of the weak cast propagates. Only MayLoseData conversions
    test equality. A complete Decimal widening must keep a NaN.
    """
    name, nullable = target
    require(value.type == name and (nullable or not value.nullable), "StrictCast cannot remove NULL")
    if not may_lose:
        return _just("Just", [value]) if nullable and not value.nullable else value
    require(nullable, "lossy StrictCast needs an optional result")
    keep = _comparison("==", [source, value])
    if keep.nullable:
        keep = _coalesce("Coalesce", [keep, Scalar({"kind": "literal", "type": "Bool", "value": False}, "Bool", False)])
    missing = Scalar({"kind": "null", "type": name}, name, True)
    return _conditional("If", [keep, value, missing])


def _strict_cast(source, target):
    """Check YQL CastResult for non-integral pairs before applying the weak cast."""
    name, nullable = target
    require(nullable or not source.nullable, "StrictCast cannot remove NULL")
    if name in FLOAT_TYPES and source.type in INTEGER_TYPES:
        # Comparing the integer to its cast promotes it again. Even a
        # rounded value passes, e.g. an Int64 just beyond 2**53.
        value = numeric_cast("Convert", source, (name, source.nullable))
        return _strict_result(source, value, target, may_lose=False)
    if name in FLOAT_TYPES and source.type in FLOAT_TYPES:
        value = numeric_cast("SafeCast", source, target)
        return _strict_result(source, value, target, may_lose=source.type == "Double" and name == "Float")
    if source.type in FLOAT_TYPES and name in INTEGER_TYPES:
        require(nullable, "floating to integer StrictCast requires an optional result")
        return _strict_result(source, numeric_cast("SafeCast", source, target), target, may_lose=True)
    if source.type in STRING_TYPES and name in STRING_TYPES:
        # String -> Utf8 can fail validation. It never replaces bytes.
        return numeric_cast("SafeCast", source, target)
    if temporal_peers(source.type, name):
        loses_units = MICROS_PER_UNIT[source.type] < MICROS_PER_UNIT[name]
        value = numeric_cast("SafeCast", source, target)
        return _strict_result(source, value, target, may_lose=loses_units)

    src, dst = decimal.parse_type(source.type), decimal.parse_type(name)
    if dst and (src or source.type in INTEGER_TYPES):
        require(dst.integral_digits >= 1 and (not src or decimal.cast_is_possible(src, dst)),
                "impossible Decimal StrictCast")
        complete = (dst.scale >= src.scale and dst.integral_digits >= src.integral_digits
                    if src else decimal.integral_cast_is_complete(source.type, name))
        require(complete or nullable, "required Decimal StrictCast must cover the entire input range")
        value = numeric_cast("SafeCast", source, (name, source.nullable))
        return _strict_result(source, value, target, may_lose=not complete)
    if src and name in INTEGER_TYPES:
        require(src.integral_digits > 0 and nullable, "Decimal to integer StrictCast requires an optional result")
        value = numeric_cast("SafeCast", source, target)
        # For a scale-zero source, every successful cast is already exact.
        return _strict_result(source, value, target, may_lose=src.scale > 0)
    raise AdapterError("unsupported StrictCast type pair")


def _integer_cast(callable_name, source, target):
    """StrictCast and SafeCast agree on integers. Convert may wrap."""
    name, nullable = target
    require(callable_name in {"Convert", "SafeCast", "StrictCast"}, "unsupported integer conversion")
    require(nullable or not source.nullable, f"{callable_name} cannot remove NULL")
    complete = integer_cast_is_complete(source.type, name)
    if callable_name == "StrictCast":
        # A present value survives exactly when it fits. The round-trip
        # equality check cannot reject a successful integer SafeCast.
        require(complete or nullable, "required StrictCast must cover the entire input range")
    if name == source.type:
        return source if source.nullable == nullable else _just("Just", [source])
    if callable_name == "Convert" and source.type.startswith("Int") and name == "Uint" + source.type[3:]:
        # ShiftWrapper converts a signed input to its unsigned bit pattern.
        require(nullable == source.nullable, "unsigned Convert must preserve nullability")
        return Scalar({"kind": "wrap_integral", "arg": source.expression,
                       "type": name, "nullable": nullable}, *target)
    low, high = integer_bounds(name)
    if source.expression["kind"] == "literal" and low <= source.expression["value"] < high:
        value = Scalar({"kind": "literal", "type": name, "value": source.expression["value"]}, name, False)
    elif complete:
        value = Scalar({"kind": "widen_integral", "arg": source.expression, "type": name,
                        "nullable": source.nullable}, name, source.nullable)
    else:
        require(callable_name != "Convert" and nullable, "narrowing integers require nullable SafeCast or StrictCast")
        return Scalar({"kind": "cast_integral", "arg": source.expression, "type": name, "nullable": True}, name, True)
    return _just("Just", [value]) if nullable and not value.nullable else value


def numeric_cast(callable_name, source, target):
    name, nullable = target
    if source.type in INTEGER_TYPES and name in INTEGER_TYPES:
        return _integer_cast(callable_name, source, target)
    if callable_name == "StrictCast":
        return _strict_cast(source, target)
    if source.signature == target:
        return source
    if name == source.type and nullable:
        return _just("Just", [source])
    if callable_name == "SafeCast" and source.type in INTEGER_TYPES and name == "Bool":
        require(nullable == source.nullable, "integer to Boolean conversion must preserve nullability")
        zero = Scalar({"kind": "literal", "type": source.type, "value": 0}, source.type, False)
        return _comparison("!=", [source, zero])
    if source.type == "Bool" and (
            callable_name == "SafeCast" and name in INTEGER_TYPES | STRING_TYPES | {"Double"}
            or callable_name == "ToString" and name in STRING_TYPES):
        return _from_bool(source, target)
    if callable_name in {"SafeCast", "ToString"} and source.type in INTEGER_TYPES and name in STRING_TYPES:
        require(nullable == source.nullable, "integer formatting must preserve nullability")
        return Scalar({"kind": "text_call", "name": "FormatInteger", "args": [source.expression],
                       "type": name, "nullable": nullable}, *target)
    if callable_name == "SafeCast" and source.type in STRING_TYPES and name in INTEGER_TYPES:
        require(nullable, "integer parsing must allow NULL on invalid input")
        return Scalar({"kind": "text_call", "name": "ParseInteger", "args": [source.expression],
                       "type": name, "nullable": True}, *target)
    if callable_name == "SafeCast" and source.type == "String" and target == ("Utf8", True):
        # The archive decoder has already validated UTF-8 for text literals.
        if source.expression["kind"] == "literal":
            return _just("Just", [Scalar({**source.expression, "type": "Utf8"}, "Utf8", False)])
        return Scalar({"kind": "text_call", "name": "ValidateUtf8", "args": [source.expression],
                       "type": "Utf8", "nullable": True}, "Utf8", True)
    if source.type == "Utf8" and name == "String":
        result = Scalar({"kind": "utf8_bytes", "arg": source.expression, "type": name,
                         "nullable": source.nullable}, name, source.nullable)
        return _just("Just", [result]) if nullable and not result.nullable else result
    if temporal_peers(source.type, name):
        require(callable_name == "SafeCast" or callable_name == "Convert" and source.type in UTC_TYPES and name == "Timestamp",
                "unsupported temporal conversion")
        optional = source.nullable or narrows_time(source.type, name)
        require(nullable or not optional, "temporal conversion requires optional output")
        if source.guaranteed_value is not None and not narrows_time(source.type, name):
            # Keep Just outside an exact conversion. Direct storage
            # comparisons can omit Just on a present constant.
            value = _unwrap("Unwrap", [source])
            return _just("Just", [numeric_cast(callable_name, value, (name, False))])
        result = Scalar({"kind": "to_" + name.lower(), "arg": source.expression, "type": name,
                         "nullable": optional}, name, optional)
        return _just("Just", [result]) if nullable and not result.nullable else result
    if (callable_name in {"SafeCast", "ToString"} and (source.type in UTC_TYPES or source.type in {"Float", "Double"})
            and name in STRING_TYPES):
        require(nullable == source.nullable, "formatting must preserve nullability")
        return Scalar({"kind": "text_call", "name": "Format" + source.type, "args": [source.expression],
                       "type": name, "nullable": nullable}, *target)
    if callable_name == "SafeCast" and source.type in UTC_TYPES and name == "Double":
        stored = numeric_cast("SafeCast", source, (UTC_TYPES[source.type], source.nullable))
        return numeric_cast("SafeCast", stored, target)
    if callable_name == "SafeCast" and source.type in TEMPORAL_LAYOUTS and name in INTEGER_TYPES:
        return Scalar({"kind": "temporal_to_int", "arg": source.expression, "type": name,
                       "nullable": nullable}, *target)
    if (callable_name == "SafeCast" and target == ("Date", True) and source.signature == ("Int32", False)
            and source.expression == {"kind": "literal", "type": "Int32", "value": 0}):
        return _just("Just", [Scalar({"kind": "literal", "type": "Date", "value": 0}, "Date", False)])
    if callable_name == "SafeCast" and source.type in INTEGER_TYPES and name in UTC_TYPES:
        require(nullable or not source.nullable and integer_fits_utc(source.type, name),
                "integer to UTC conversion can return NULL")
        return Scalar({"kind": "int_to_utc", "arg": source.expression, "type": name, "nullable": nullable}, *target)
    if name in FLOAT_TYPES and source.type in INTEGER_TYPES | FLOAT_TYPES:
        require(callable_name in {"Convert", "SafeCast"} and (nullable or not source.nullable),
                "floating conversion cannot remove NULL")
        value = Scalar({"kind": "cast_" + name.lower(), "arg": source.expression, "source_type": source.type,
                        "type": name, "nullable": source.nullable}, name, source.nullable)
        return _just("Just", [value]) if nullable and not value.nullable else value
    if callable_name == "SafeCast" and source.type in {"String", "Utf8"} and nullable and source.expression["kind"] == "literal":
        text = source.expression["value"]
        if name in ("Datetime", "Datetime64") and DATE_ONLY.fullmatch(text):
            # ParseDatetime and ParseDatetime64 require a time component.
            return Scalar({"kind": "null", "type": name}, *target)
        day_fields = re.fullmatch(r"([0-9]{1,4})-([0-9]{1,2})-([0-9]{1,2})", text)
        if name == "Date" or (name == "Date32" and day_fields):
            # MiniKQL ParseDate uses ParseNumber with a maximum field width.
            # Both hyphens and the end of the last numeric field are required.
            days = None
            if day_fields:
                try:
                    days = (date(*(int(part) for part in day_fields.groups())) - date(1970, 1, 1)).days
                except ValueError:
                    pass
            low, high = DATE_TIME_BOUNDS[name]
            if days is None or not low <= days < high:
                return Scalar({"kind": "null", "type": name}, *target)
            return _just("Just", [Scalar({"kind": "literal", "type": name, "value": days}, name, False)])
        if is_decimal_type(name):
            # Only fold spellings shared with MiniKQL's Decimal parser.
            value = decimal_literal(text, name)
            return _just("Just", [Scalar({"kind": "literal", "type": name, "value": value}, name, False)])
    if callable_name == "SafeCast" and source.type in {"String", "Utf8"} and nullable and name in {"Date", "Timestamp"}:
        return Scalar({"kind": "text_call", "name": f"Parse{name}", "args": [source.expression],
                       "type": name, "nullable": True}, name, True)
    if callable_name == "SafeCast" and is_decimal_type(source.type) and name in INTEGER_TYPES and nullable:
        return Scalar({"kind": "decimal_to_int", "arg": source.expression, "type": name, "nullable": True}, *target)
    if callable_name == "SafeCast" and source.type in FLOAT_TYPES and name in INTEGER_TYPES and nullable:
        return Scalar({"kind": source.type.lower() + "_to_int", "arg": source.expression,
                       "type": name, "nullable": True}, *target)
    if is_decimal_type(name):
        require(callable_name == "SafeCast" and (source.type in INTEGER_TYPES or is_decimal_type(source.type))
                and source.nullable == nullable, "unsupported conversion to Decimal")
        return Scalar({"kind": "cast_decimal", "arg": source.expression, "source_type": source.type,
                       "type": name, "nullable": nullable}, *target)
    raise AdapterError(f"unsupported {callable_name} from {source.type} to {name}")


def _stable_pickle(name, args):
    require(len(args) == 1 and supports_stable_pickle(args[0].type), "unreviewed StablePickle argument")
    return Scalar({"kind": "stable_pickle", "arg": args[0].expression, "source_type": args[0].type,
                   "type": "String", "nullable": False}, "String", False)


def decimal_literal(text, scalar_type):
    spec = decimal.parse_type(scalar_type)
    special = text.lower().lstrip("+-")
    if re.fullmatch(r"[+-]?(?:inf|nan)", text, re.IGNORECASE | re.ASCII):
        if special == "nan":
            return {"kind": "nan"}
        return {"kind": "neg_inf" if text.startswith("-") else "pos_inf"}
    require(re.fullmatch(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)", text),
            "unsupported Decimal literal spelling")
    whole, _, fraction = text.lstrip("+-").partition(".")
    whole = whole.lstrip("0")
    infinity = {"kind": "neg_inf" if text.startswith("-") else "pos_inf"}
    if len(whole) > spec.precision - spec.scale:
        return infinity
    digits = whole + fraction[:spec.scale].ljust(spec.scale, "0")
    value = int(digits or "0")
    rest = fraction[spec.scale:]
    if rest and (rest[0] > "5" or (rest[0] == "5" and (value % 2 or rest[1:].strip("0")))):
        value += 1
    if value == 10**spec.precision:
        return infinity
    return {"kind": "finite", "scaled": str(-value if text.startswith("-") else value)}


def double_literal(text):
    # Preserve the sign of zero. NaN payload spellings require a native parser.
    require(re.fullmatch(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?", text),
            "unsupported binary64 literal spelling")
    number = float(text)
    require(math.isfinite(number), "out-of-range binary64 literal")
    return {"bits": struct.pack(">d", number).hex()}


def bool_xor(name, args):
    """Parity under ordinary Boolean inequality propagates any missing input."""
    require(1 <= len(args) <= 64 and all(arg.type == "Bool" for arg in args), "Xor requires 1 to 64 Bool operands")
    # Keep the IR shallow for a flattened n-ary Xor.
    while len(args) > 1:
        args = [_comparison("!=", args[i:i + 2]) if i + 1 < len(args) else args[i] for i in range(0, len(args), 2)]
    return args[0]


DEFAULT_SCALAR_HANDLERS = {
    "Min": _extremum,
    "Max": _extremum,
    **{name: _bit_operation for name in _BIT_OPERATIONS},
    **{name: _boolean_call for name in ("And", "Or", "Not")},
    **{name: _comparison for name in COMPARISON_CALLS},
    **{name: _arithmetic for name in ("+", "-", "*", "/", "%", "DecimalMul", "DecimalDiv", "DecimalMod")},
    "StablePickle": _stable_pickle,
    "StartsWith": _starts_with,
    **{name: ascii_predicate for name in ASCII_PREDICATES},
    "Size": _size,
    **{name: _text_call for name in ("Substring", "EndsWith", "StringContains", "Concat")},
    **{name: _unary_numeric for name in ("Plus", "Minus", "Abs")},
    "If": _conditional,
    "OptionalIf": _optional_if,
    "Just": _just,
    "Unwrap": _unwrap,
    "Coalesce": _coalesce,
    "Exists": _exists,
    "Xor": bool_xor,
}
