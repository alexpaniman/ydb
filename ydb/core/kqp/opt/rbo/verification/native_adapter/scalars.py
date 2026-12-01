"""Typed YQL operations over the verifier's scalar IR."""

from dataclasses import dataclass
from datetime import date
import math
import re
import struct

from rbo_verifier import decimal
from rbo_verifier.types import (
    DATE_TIME_BOUNDS, INTEGER_TYPES, STABLE_PICKLE_TYPES, equality_comparison_compatible, integer_bounds,
    is_decimal_type, ordering_comparison_compatible, temporal_arithmetic,
)

from .archive import AdapterError, require


@dataclass(frozen=True)
class Scalar:
    expression: dict
    type: str
    nullable: bool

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


def _comparison(name, args):
    equality = name in {"==", "!=", "IsNotDistinctFrom"}
    compatible = equality_comparison_compatible if equality else ordering_comparison_compatible
    require(len(args) == 2, "comparison needs two operands")
    if any(arg.type == "Double" for arg in args):
        require(name != "IsNotDistinctFrom" and all(arg.type == "Double" or arg.type in INTEGER_TYPES for arg in args),
                "unsupported binary64 comparison operands")
        args = [numeric_cast("Convert", arg, ("Double", arg.nullable)) for arg in args]
    else:
        require(compatible(args[0].type, args[1].type), "unsupported comparison operands")
    expression = {"kind": "eq" if equality else {"<": "lt", "<=": "lte", ">": "gt", ">=": "gte"}[name],
                  "left": args[0].expression, "right": args[1].expression}
    if name == "IsNotDistinctFrom":
        require(args[0].type == args[1].type or not any(is_decimal_type(arg.type) for arg in args),
                "null-safe Decimal equality requires the same type")
        return Scalar({**expression, "null_safe": True}, "Bool", False)
    if name == "!=":
        expression = {"kind": "not", "arg": expression}
    return Scalar(expression, "Bool", any(arg.nullable for arg in args))


def _exists(name, args):
    require(len(args) == 1, "Exists requires one operand")
    return Scalar({"kind": "exists", "arg": args[0].expression}, "Bool", False)


def _arithmetic(name, args):
    require(len(args) == 2, "arithmetic needs two operands")
    operation = {"+": "add", "-": "sub", "*": "mul", "/": "div",
                 "DecimalMul": "mul", "DecimalDiv": "div"}[name]
    temporal = temporal_arithmetic(operation, args[0].type, args[1].type)
    if temporal is not None:
        result_type, can_overflow = temporal
        nullable = can_overflow or any(arg.nullable for arg in args)
        return Scalar({"kind": operation, "type": result_type, "nullable": nullable,
                       "left": args[0].expression, "right": args[1].expression}, result_type, nullable)
    if name in {"DecimalMul", "DecimalDiv"}:
        require(len(args) == 2 and is_decimal_type(args[0].type) and
                (args[1].type == args[0].type or args[1].type in INTEGER_TYPES), "invalid Decimal arithmetic")
        nullable = any(arg.nullable for arg in args)
        return Scalar({"kind": "mul" if name == "DecimalMul" else "div", "type": args[0].type,
                       "nullable": nullable, "left": args[0].expression, "right": args[1].expression},
                      args[0].type, nullable)
    require(len(args) == 2 and args[0].type == args[1].type, "arithmetic operand types differ")
    scalar_type = args[0].type
    require(scalar_type == "Double" or scalar_type in INTEGER_TYPES or (name in {"+", "-"} and is_decimal_type(scalar_type)),
            "unsupported arithmetic operand type")
    nullable = (name == "/" and scalar_type in INTEGER_TYPES) or any(arg.nullable for arg in args)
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


def _just(name, args):
    require(len(args) == 1 and not args[0].nullable, "nested optional is unsupported")
    value = args[0]
    return _conditional("If", [
        Scalar({"kind": "literal", "type": "Bool", "value": True}, "Bool", False),
        value, Scalar({"kind": "null", "type": value.type}, value.type, True),
    ])


def _coalesce(name, args):
    require(len(args) == 2 and args[0].nullable and args[0].type == args[1].type,
            "Coalesce needs an optional and a matching fallback")
    value, fallback = args
    present = Scalar({"kind": "bound", "depth": 0}, value.type, False)
    if fallback.nullable:
        present = _just("Just", [present])
    return Scalar({"kind": "if_present", "optional": value.expression, "present": present.expression,
                   "missing": fallback.expression, "type": value.type, "nullable": fallback.nullable},
                  value.type, fallback.nullable)


def numeric_cast(callable_name, source, target):
    name, nullable = target
    if source.signature == target:
        return source
    if name == source.type and nullable:
        return _just("Just", [source])
    if name == "Double" and source.type in INTEGER_TYPES and nullable == source.nullable:
        return Scalar({"kind": "cast_double", "arg": source.expression, "source_type": source.type,
                       "type": name, "nullable": nullable}, *target)
    if callable_name == "SafeCast" and source.type in {"String", "Utf8"} and nullable and source.expression["kind"] == "literal":
        text = source.expression["value"]
        if name == "Date" and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", text):
            try:
                days = (date.fromisoformat(text) - date(1970, 1, 1)).days
            except ValueError:
                days = -1
            if not 0 <= days < DATE_TIME_BOUNDS[name][1]:
                return Scalar({"kind": "null", "type": name}, *target)
            return _just("Just", [Scalar({"kind": "literal", "type": name, "value": days}, name, False)])
        if is_decimal_type(name):
            # Only fold spellings shared with MiniKQL's Decimal parser.
            value = decimal_literal(text, name)
            return _just("Just", [Scalar({"kind": "literal", "type": name, "value": value}, name, False)])
    if name in INTEGER_TYPES and source.type in INTEGER_TYPES:
        low, high = integer_bounds(source.type)
        dest_low, dest_high = integer_bounds(name)
        if dest_low <= low and high <= dest_high:
            result = Scalar({"kind": "widen_integral", "arg": source.expression, "type": name,
                             "nullable": source.nullable}, name, source.nullable)
            return _just("Just", [result]) if nullable and not result.nullable else result
        require(callable_name == "SafeCast" and nullable, "narrowing integers require nullable SafeCast")
        return Scalar({"kind": "cast_integral", "arg": source.expression, "type": name, "nullable": True}, name, True)
    if is_decimal_type(name):
        require(callable_name == "SafeCast" and (source.type in INTEGER_TYPES or is_decimal_type(source.type))
                and source.nullable == nullable, "unsupported conversion to Decimal")
        return Scalar({"kind": "cast_decimal", "arg": source.expression, "source_type": source.type,
                       "type": name, "nullable": nullable}, *target)
    raise AdapterError(f"unsupported {callable_name} from {source.type} to {name}")


def _stable_pickle(name, args):
    require(len(args) == 1 and args[0].type in STABLE_PICKLE_TYPES, "unreviewed StablePickle argument")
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
    """Example extension: native two-argument nonnullable Bool Xor.

    Adding this Python handler needs no change to the structural exporter or
    captured JSON. Optional Xor is deliberately excluded from this contract.
    """
    require(len(args) == 2 and all(arg.signature == ("Bool", False) for arg in args),
            "Xor requires two nonnullable Bool operands")
    left, right = (arg.expression for arg in args)
    return Scalar({"kind": "not", "arg": {"kind": "eq", "left": left, "right": right}}, "Bool", False)


DEFAULT_SCALAR_HANDLERS = {
    **{name: _boolean_call for name in ("And", "Or", "Not")},
    **{name: _comparison for name in ("==", "!=", "<", "<=", ">", ">=", "IsNotDistinctFrom")},
    **{name: _arithmetic for name in ("+", "-", "*", "/", "DecimalMul", "DecimalDiv")},
    "StablePickle": _stable_pickle,
    "If": _conditional,
    "Just": _just,
    "Coalesce": _coalesce,
    "Exists": _exists,
    "Xor": bool_xor,
}
