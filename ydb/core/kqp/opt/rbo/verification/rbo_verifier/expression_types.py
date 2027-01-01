"""Expression type and nullability inference under a column and binding scope.

The same checker runs on decoded expressions and typed plans constructed
directly in Python. Order checks also apply to staged merge keys.
"""

from __future__ import annotations

import re
from typing import Callable, Mapping, NamedTuple

from . import decimal, products, regexp
from .list_parameters import LIST_TYPES
from .operations import COMPARISONS, Rule, bind_handlers, check_shape
from .types import (
    ASCII_CASE, ASCII_PREDICATES, BOOL, DOUBLE, FLOAT, FLOAT_FORMATS, FLOAT_TYPES, FROM_UNITS, INTEGER_TYPES, OPAQUE_INPUT_TYPES,
    STRING_TYPES, TEMPORAL_LAYOUTS, TZ_TIMESTAMP, UNICODE_CASE, UNICODE_TEXT,
    UTC_FORMAT_BYTES, UTC_START, UTC_TYPES, VOID, bit_result, equality_comparison_compatible,
    integer_arithmetic_type, integer_bounds, integer_cast_is_complete, integer_comparison_compatible, integer_fits_utc,
    is_ascii_needle,
    is_ordered_type, is_scalar_type, narrows_time, ordering_comparison_compatible, partition_reduction_type,
    static_in_comparison_compatible, supports_scalar_extrema, supports_stable_pickle, temporal_arithmetic,
    temporal_int_fits, temporal_result,
)
from .model import (
    BINARY64_ORDER_COMPARISON, Column, DECIMAL_KEY_ORDERS, DOUBLE_TESTS, Expr, INTEGRAL_AVG_RANK_COMPARISON,
    OPAQUE_DOUBLE_FINGERPRINT_PREFIX, RESTRICTED_CONCAT_FINGERPRINT_PREFIX, SortOrder, ValueType,
    WHOLE_PARTITION_DECIMAL_SUM_TYPE, WINDOW_FRAME_KINDS, WINDOW_ORDERED_KINDS, WINDOW_PARTITION_KINDS,
    WINDOW_ROWS_KINDS, _bool, _fail, _string, _validate_literal,
)


def infer_expression(
    expr: Expr,
    columns: Mapping[str, Column],
    path: str,
    bindings: tuple[ValueType, ...] = (),
    *,
    binary64_mode: bool = False,
) -> ValueType:
    """Check all operations under the same schema and current IfPresent stack."""
    return _Scope(columns, bindings, binary64_mode).infer(expr, path)


class _Scope(NamedTuple):
    columns: Mapping[str, Column]
    bindings: tuple[ValueType, ...]
    binary64_mode: bool

    def infer(self, expr: Expr, path: str) -> ValueType:
        check_shape(expr, path)
        # Without active binary64 semantics only a passive opaque token
        # can produce Double. Only a direct column can transport it.
        if not self.binary64_mode and expr.kind not in {"column", "opaque_double"}:
            if self._shallow_type(expr) == DOUBLE:
                _fail(path, "Double may be returned only by opaque_double or a direct column")
            if any(self._shallow_type(arg) == DOUBLE for arg in expr.args):
                _fail(path, f"{expr.kind} may not consume Double")
        result = TYPE_HANDLERS[expr.kind](self, expr, path)
        # Python callers may annotate a column, binding or predicate whose
        # wire representation infers the result. Check every supplied fact.
        if expr.result_type is not None and expr.result_type != result.name:
            _fail(path, f"{expr.kind} result type disagrees with inferred {result.name}")
        if expr.nullable is not None and expr.nullable is not result.nullable:
            _fail(path, f"{expr.kind} nullability disagrees with inferred {result.nullable}")
        return result

    def _shallow_type(self, candidate: Expr) -> str | None:
        if candidate.kind == "column":
            column = self.columns.get(candidate.column or "")
            return None if column is None else column.type
        if candidate.kind == "bound":
            if type(candidate.depth) is not int or not 0 <= candidate.depth < len(self.bindings):
                return None
            return self.bindings[candidate.depth].name
        if candidate.kind == "void":
            return VOID
        if candidate.kind in COMPARISONS or candidate.kind in {"and", "or", "not", "exists", "in", *DECIMAL_KEY_ORDERS}:
            return BOOL
        return candidate.result_type

    def _check_input(self, expr: Expr, path: str) -> ValueType:
        if expr.kind == "column":
            if expr.column not in self.columns:
                _fail(path, f"column {expr.column!r} is not available")
            value_type = self.columns[expr.column].value_type
            if value_type.name == VOID:
                _fail(path, "void may only flow transparently to a canonical count aggregate")
            return value_type

        if expr.kind == "bound":
            if type(expr.depth) is not int or not 0 <= expr.depth < len(self.bindings):
                _fail(path, "bound expression does not refer to an enclosing IfPresent handler")
            return self.bindings[expr.depth]

        if expr.kind == "void":
            _fail(path, "void may only flow transparently to a canonical count aggregate")

        if expr.result_type == TZ_TIMESTAMP and expr.kind != "null":
            _fail(path, "TzTimestamp requires a checked UTC period boundary")
        if expr.result_type == FLOAT and expr.kind == "literal" and not self.binary64_mode:
            _fail(path, "Float literal requires explicit binary64 mode")
        if expr.kind == "literal":
            # A typed rewrite may retain the optional slot when it folds
            # a computation to a present value. Its payload must still fit.
            _validate_literal(expr.value, expr.result_type, path)
        elif expr.kind == "null":
            if not expr.nullable or expr.value is not None:
                _fail(path, "null must be nullable with no payload")

        return ValueType(expr.result_type, expr.nullable)

    def _check_logic(self, expr: Expr, path: str) -> ValueType:
        if expr.kind in {"and", "or", "not"}:
            argument_types = [
                self.infer(arg, f"{path}.args[{index}]")
                for index, arg in enumerate(expr.args)
            ]
            if any(argument.name != BOOL for argument in argument_types):
                _fail(path, f"{expr.kind} requires Boolean arguments")
            return ValueType(BOOL, any(argument.nullable for argument in argument_types))

        if expr.kind == "exists":
            self.infer(expr.args[0], f"{path}.arg")
            return ValueType(BOOL, False)
        _fail(path, f"unsupported expression kind {expr.kind!r}")

    def _check_decimal_key_order(self, expr: Expr, path: str) -> ValueType:
        left = self.infer(expr.args[0], f"{path}.left")
        right = self.infer(expr.args[1], f"{path}.right")
        if left != right or left.nullable or not decimal.is_type(left.name):
            _fail(path, "storage order needs two required Decimals of the same type")
        return ValueType(BOOL, False)

    def _check_comparison(self, expr: Expr, path: str) -> ValueType:
        left = self.infer(expr.args[0], f"{path}.left")
        right = self.infer(expr.args[1], f"{path}.right")
        if FLOAT_TYPES.intersection((left.name, right.name)):
            if not self.binary64_mode or not {left.name, right.name} <= FLOAT_TYPES:
                _fail(path, "floating comparison requires Float or Double operands and explicit binary64 mode")
            return ValueType(BOOL, False if expr.null_safe else left.nullable or right.nullable)
        if not equality_comparison_compatible(left.name, right.name):
            label = "equality" if expr.kind == "eq" else "comparison"
            _fail(path, f"{label} type mismatch: {left.name!r} and {right.name!r}")
        if (
            expr.null_safe
            and (decimal.is_type(left.name) or decimal.is_type(right.name))
            and left.name != right.name
        ):
            _fail(path, "null-safe Decimal equality requires exactly matching types")
        if expr.kind != "eq" and not ordering_comparison_compatible(left.name, right.name):
            _fail(path, f"{expr.kind} requires integer, String/Utf8, Date, or Decimal arguments")
        nullable = left.nullable or right.nullable or products.has_nullable_field(left.name)
        return ValueType(BOOL, nullable and not expr.null_safe)

    def _check_membership(self, expr: Expr, path: str) -> ValueType:
        if expr.kind == "in_parameter":
            if expr.parameter_type not in LIST_TYPES or type(expr.ansi) is not bool:
                _fail(path, "malformed IN parameter expression")
            lookup = self.infer(expr.args[0], f"{path}.lookup")
            if lookup.name != "String":
                _fail(path, "IN parameter lookup must be exactly String or Optional<String>")
            nullable = lookup.nullable or (expr.ansi and expr.parameter_type == "List<Optional<String>>")
            if expr.result_type != BOOL or type(expr.nullable) is not bool or expr.nullable != nullable:
                _fail(path, "IN parameter result type/nullability disagrees with native SQL semantics")
            return ValueType(BOOL, nullable)

        if expr.kind == "in":
            lookup = self.infer(expr.args[0], f"{path}.lookup")
            item_name = None
            for index, item_expr in enumerate(expr.args[1:]):
                item_path = f"{path}.items[{index}]"
                item = self.infer(item_expr, item_path)
                if item.nullable:
                    _fail(item_path, "IN items must be non-nullable")
                if item_name is None:
                    item_name = item.name
                elif item.name != item_name:
                    _fail(item_path, f"IN items must have one type, starting with {item_name!r}")
                if decimal.is_type(lookup.name) or decimal.is_type(item.name):
                    _fail(item_path, "Decimal IN is not supported")
                if lookup.name == item.name == DOUBLE and self.binary64_mode:
                    # Both the hash-set and SQL comparison implementations of
                    # IN agree for finite constants, including either sign of zero.
                    if item_expr.kind != "literal" or (item_expr.value >> 52) & 0x7FF == 0x7FF:
                        _fail(item_path, "Double IN requires finite Double literals")
                elif not static_in_comparison_compatible(lookup.name, item.name):
                    _fail(
                        item_path,
                        "IN item is not equality-compatible with its lookup: "
                        f"{lookup.name!r} and {item.name!r}",
                    )
            return ValueType(BOOL, lookup.nullable)
        _fail(path, f"unsupported expression kind {expr.kind!r}")

    def _check_conditional(self, expr: Expr, path: str) -> ValueType:
        if expr.kind == "if":
            condition = self.infer(expr.args[0], f"{path}.condition")
            if condition.name != BOOL:
                _fail(f"{path}.condition", "If condition must be Boolean")
            then = self.infer(expr.args[1], f"{path}.then")
            otherwise = self.infer(expr.args[2], f"{path}.else")
            if then.name != expr.result_type or otherwise.name != expr.result_type:
                _fail(path, "If branch types must exactly match its result type")
            expected_nullable = condition.nullable or then.nullable or otherwise.nullable
            if expr.nullable != expected_nullable:
                _fail(path, "If nullability must equal the OR of condition and branches")
            return ValueType(expr.result_type, expr.nullable)

        if expr.kind == "if_present":
            optional = self.infer(expr.args[0], f"{path}.optional")
            if not optional.nullable:
                _fail(f"{path}.optional", "IfPresent optional must be nullable")
            result = ValueType(expr.result_type, expr.nullable)
            nested = _Scope(self.columns, (ValueType(optional.name, False), *self.bindings), self.binary64_mode)
            present = nested.infer(expr.args[1], f"{path}.present")
            missing = self.infer(expr.args[2], f"{path}.missing")
            if present != result:
                _fail(
                    f"{path}.present",
                    "IfPresent handler type and nullability must exactly match its result",
                )
            if missing != result:
                _fail(
                    f"{path}.missing",
                    "IfPresent missing type and nullability must exactly match its result",
                )
            return result
        _fail(path, f"unsupported expression kind {expr.kind!r}")

    def _check_arithmetic(self, expr: Expr, path: str) -> ValueType:
        left = self.infer(expr.args[0], f"{path}.left")
        right = self.infer(expr.args[1], f"{path}.right")
        temporal = temporal_arithmetic(expr.kind, left.name, right.name)
        if temporal is not None:
            result_type, can_overflow = temporal
            result = ValueType(result_type, left.nullable or right.nullable or can_overflow)
            if result != ValueType(expr.result_type, expr.nullable):
                _fail(path, "temporal arithmetic result type or nullability disagrees with its operands")
            return result
        if expr.result_type == DOUBLE:
            if not self.binary64_mode or left.name != DOUBLE or right.name != DOUBLE:
                _fail(path, "binary64 arithmetic requires two Double operands in explicit mode")
        elif decimal.is_type(expr.result_type):
            if left.name != expr.result_type:
                _fail(path, f"Decimal {expr.kind} left operand must exactly match its result type")
            accepts_integer = expr.kind in {"mul", "div", "rem"}
            right_may_be_integral = accepts_integer and right.name in INTEGER_TYPES
            if right.name != expr.result_type and not right_may_be_integral:
                _fail(
                    path,
                    f"Decimal {expr.kind} right operand must exactly match its result type"
                    + (" or be integral" if accepts_integer else ""),
                )
        else:
            if expr.result_type not in INTEGER_TYPES:
                _fail(
                    path,
                    (
                        "integral div requires a fixed-width integer result"
                        if expr.kind == "div"
                        else f"{expr.kind} requires an integer result"
                    ),
                )
            if left.name != expr.result_type or right.name != expr.result_type:
                _fail(
                    path,
                    f"{expr.kind} operands and result must have exactly the same type: "
                    f"{left.name!r}, {right.name!r}, and {expr.result_type!r}",
                )
        partial = expr.kind in {"div", "rem"} and expr.result_type in INTEGER_TYPES
        nullable = partial or left.nullable or right.nullable
        if expr.nullable != nullable:
            _fail(
                path,
                (
                    f"integral {expr.kind} result must be nullable"
                    if partial
                    else f"{expr.kind} nullability must equal the OR of operand nullability"
                ),
            )
        return ValueType(expr.result_type, nullable)

    def _check_absolute(self, expr: Expr, path: str) -> ValueType:
        argument = self.infer(expr.args[0], f"{path}.arg")
        if expr.kind == "integer_abs":
            if argument.name not in INTEGER_TYPES or argument != ValueType(expr.result_type, expr.nullable):
                _fail(path, "integer_abs must preserve the integer type and nullability")
            return argument

        if expr.kind == "decimal_abs":
            if not decimal.is_type(argument.name) or argument != ValueType(expr.result_type, expr.nullable):
                _fail(path, "decimal_abs must preserve the Decimal type and nullability")
            return argument
        _fail(path, f"unsupported expression kind {expr.kind!r}")

    def _check_extremum(self, expr: Expr, path: str) -> ValueType:
        left = self.infer(expr.args[0], f"{path}.left")
        right = self.infer(expr.args[1], f"{path}.right")
        if (left != right or not supports_scalar_extrema(left.name)
                or (left.name == DOUBLE and not self.binary64_mode)
                or (expr.result_type, expr.nullable) != (left.name, left.nullable)):
            _fail(path, f"invalid {expr.kind} operands, result type or nullability")
        return left

    def _check_bitwise(self, expr: Expr, path: str) -> ValueType:
        args = tuple(self.infer(arg, f"{path}.args[{i}]") for i, arg in enumerate(expr.args))
        expected = bit_result(expr.kind, tuple((arg.name, arg.nullable) for arg in args))
        if expected != (expr.result_type, expr.nullable):
            _fail(path, f"invalid {expr.kind} operands, result width or nullability")
        return ValueType(*expected)

    def _check_conversion(self, expr: Expr, path: str) -> ValueType:
        argument = self.infer(expr.args[0], f"{path}.arg")
        if expr.kind == "utf8_bytes":
            if argument.name != "Utf8" or expr.result_type != "String" or expr.nullable != argument.nullable:
                _fail(path, "invalid utf8_bytes input, result or nullability")
            return ValueType("String", argument.nullable)

        if expr.kind == "cast_decimal":
            if expr.source_type is None:
                _fail(path, "Decimal cast requires its audited source type")
            if expr.source_type != argument.name:
                _fail(
                    path,
                    "Decimal cast source type annotation does not match its "
                    f"serialized argument: {expr.source_type!r} != {argument.name!r}",
                )
            result = decimal.parse_type(expr.result_type)
            if result is None:
                _fail(path, "Decimal cast result must be a canonical Decimal type")
            if result.integral_digits < 1:
                _fail(path, "Decimal cast result must have at least one integral digit")
            if argument.name not in INTEGER_TYPES:
                source = decimal.parse_type(argument.name)
                if source is None:
                    _fail(path, "Decimal cast source must be integral or Decimal")
                if not decimal.cast_is_possible(source, result):
                    _fail(path, "Decimal cast has impossible precision/scale overlap")
            if expr.nullable != argument.nullable:
                _fail(path, "Decimal cast result nullability must match its source")
            return ValueType(expr.result_type, expr.nullable)

        if expr.kind == "decimal_to_int":
            dtype = decimal.parse_type(argument.name)
            if dtype is None or dtype.integral_digits < 1 or integer_bounds(expr.result_type) is None or expr.nullable is not True:
                _fail(path, "decimal_to_int requires a Decimal with integral digits and a nullable integer result")
            return ValueType(expr.result_type, True)

        if expr.kind == "wrap_integral":
            unsigned_bits = argument.name.startswith("Int") and expr.result_type == "Uint" + argument.name[3:]
            if (expr.result_type not in INTEGER_TYPES or argument.name not in INTEGER_TYPES
                    or expr.nullable != argument.nullable
                    or (not unsigned_bits and integer_arithmetic_type(argument.name, expr.result_type) != expr.result_type)
                    or integer_comparison_compatible(argument.name, expr.result_type)):
                _fail(path, "invalid signedness conversion for integer arithmetic")
            return ValueType(expr.result_type, argument.nullable)

        if expr.kind in {"cast_integral", "widen_integral"}:
            if argument.name not in INTEGER_TYPES:
                _fail(path, "integral SafeCast source must be an integer")
            if expr.result_type not in INTEGER_TYPES:
                _fail(path, "integral SafeCast result must be an integer")
            complete = integer_cast_is_complete(argument.name, expr.result_type)
            if expr.kind == "widen_integral":
                if not complete or expr.nullable != argument.nullable:
                    _fail(path, "integer widening must preserve the complete input domain and nullability")
                return ValueType(expr.result_type, argument.nullable)
            if not expr.nullable:
                _fail(path, "integral SafeCast result must be nullable")
            if complete:
                _fail(path, "integral SafeCast must be a partial conversion")
            return ValueType(expr.result_type, True)
        _fail(path, f"unsupported expression kind {expr.kind!r}")

    def _check_product(self, expr: Expr, path: str) -> ValueType:
        fields = products.parse_type(expr.result_type)
        if not fields or len(fields) != len(expr.args) or expr.nullable is not False:
            _fail(path, "product requires a non-optional constructor and matching arity")
        for i, (arg, field) in enumerate(zip(expr.args, fields, strict=True)):
            if self.infer(arg, f"{path}.args[{i}]") != ValueType(field.type, field.nullable):
                _fail(path, f"product field {i} has the wrong type or nullability")
        return ValueType(expr.result_type, False)

    def _check_pickle(self, expr: Expr, path: str) -> ValueType:
        if (not supports_stable_pickle(expr.source_type)
                or expr.result_type != "String" or expr.nullable is not False):
            _fail(path, "StablePickle requires an audited scalar and non-null String result")
        argument = self.infer(expr.args[0], f"{path}.arg")
        if argument.name != expr.source_type:
            _fail(path, "StablePickle source_type disagrees with its argument")
        return ValueType("String", False)

    def _check_binary64(self, expr: Expr, path: str) -> ValueType:
        if expr.kind in {"double_to_int", "float_to_int"}:
            argument = self.infer(expr.args[0], f"{path}.arg")
            source = FLOAT if expr.kind == "float_to_int" else DOUBLE
            if not self.binary64_mode or argument.name != source or expr.result_type not in INTEGER_TYPES or not expr.nullable:
                _fail(path, f"{expr.kind} requires binary64 mode, a {source} input and a nullable integer result")
            return ValueType(expr.result_type, True)

        if expr.kind == "round_double":
            argument = self.infer(expr.args[0], f"{path}.left")
            precision = self.infer(expr.args[1], f"{path}.right")
            if (not self.binary64_mode or argument.name != DOUBLE or precision.name != "Int32"
                    or ValueType(expr.result_type, expr.nullable) != argument):
                _fail(path, "round_double requires binary64 mode, Double and Int32 precision")
            return argument

        if not self.binary64_mode:
            _fail(path, "active Double expressions require explicit binary64 semantics")
        argument = self.infer(expr.args[0], f"{path}.arg")
        if expr.kind in {"cast_double", "cast_float"}:
            target, other = (DOUBLE, FLOAT) if expr.kind == "cast_double" else (FLOAT, DOUBLE)
            if expr.source_type != argument.name or argument.name not in INTEGER_TYPES | {other}:
                _fail(path, f"{expr.kind} requires the exact source slot of an integer or {other}")
            if expr.result_type != target or expr.nullable != argument.nullable:
                _fail(path, f"{expr.kind} must return {target} with the source nullability")
            return ValueType(target, argument.nullable)
        expected_type = BOOL if expr.kind in DOUBLE_TESTS else DOUBLE
        if expr.result_type != expected_type or expr.nullable != argument.nullable:
            _fail(path, "binary64 unary result type and source nullability must match exactly")
        if argument.name != DOUBLE:
            _fail(path, f"{expr.kind} requires a Double argument")
        return ValueType(expected_type, argument.nullable)

    def _check_temporal(self, expr: Expr, path: str) -> ValueType:
        argument = self.infer(expr.args[0], f"{path}.arg")
        if expr.kind == "int_to_utc":
            result = expr.result_type
            if (argument.name not in INTEGER_TYPES or result not in UTC_TYPES
                    or not expr.nullable and (argument.nullable or not integer_fits_utc(argument.name, result))):
                _fail(path, "invalid integer to UTC cast or missing optional result")
            return ValueType(result, expr.nullable)
        if expr.kind == "temporal_to_int":
            result = expr.result_type
            if (argument.name not in TEMPORAL_LAYOUTS or result not in INTEGER_TYPES
                    or not expr.nullable and (argument.nullable or not temporal_int_fits(argument.name, result))):
                _fail(path, "invalid temporal integer cast or missing optional result")
            return ValueType(result, expr.nullable)
        result = temporal_result(expr.kind, argument.name)
        nullable = (argument.nullable or expr.kind in FROM_UNITS or expr.kind in UTC_START
                    or narrows_time(argument.name, result))
        if result is None or expr.result_type != result or expr.nullable != nullable:
            _fail(path, f"invalid {expr.kind} input, result or nullability")
        return ValueType(result, nullable)

    def _check_text(self, expr: Expr, path: str) -> ValueType:
        args = [self.infer(arg, f"{path}.args[{i}]") for i, arg in enumerate(expr.args)]
        if expr.fingerprint == "Size":
            if args[0].name not in {"String", "Utf8"}:
                _fail(path, "byte size requires String or Utf8")
            expected = ValueType("Uint32", args[0].nullable)
        elif expr.fingerprint in ASCII_PREDICATES:
            needle = expr.args[1]
            if (args[0].name not in STRING_TYPES or args[1] != ValueType("String", False)
                    or needle.kind != "literal" or not is_ascii_needle(needle.value)):
                _fail(path, "ASCII predicate needs text and a nonempty NUL-free ASCII literal")
            expected = ValueType("Bool", False)
        elif expr.fingerprint in regexp.OPERATIONS:
            if (args != [ValueType("String", True), ValueType("String", False)]
                    or expr.args[1].kind != "literal" or regexp.parse(expr.args[1].value) is None):
                _fail(path, "RE2 predicate needs Optional<String> and a checked literal pattern")
            expected = ValueType("Bool", False)
        elif expr.fingerprint in ("Like", "ILike"):
            if (args != [ValueType("String", True), ValueType("String", False)] or expr.args[1].kind != "literal"
                    or not re.fullmatch(regexp.LIKE_PATTERN, expr.args[1].value)):
                _fail(path, "compiled LIKE requires Optional<String> and a supported literal pattern")
            expected = ValueType("Bool", False)
        elif expr.fingerprint == "ValidateUtf8":
            if args[0].name != "String":
                _fail(path, "UTF-8 validation needs a byte String")
            expected = ValueType("Utf8", True)
        elif expr.fingerprint == "ParseInteger":
            if args[0].name not in STRING_TYPES or expr.result_type not in INTEGER_TYPES:
                _fail(path, "integer parsing requires String or Utf8 and an integer target")
            expected = ValueType(expr.result_type, True)
        elif expr.fingerprint == "FormatInteger":
            if args[0].name not in INTEGER_TYPES or expr.result_type not in STRING_TYPES:
                _fail(path, "integer formatting requires an integer and a String or Utf8 target")
            expected = ValueType(expr.result_type, args[0].nullable)
        elif expr.fingerprint in FLOAT_FORMATS:
            if (not self.binary64_mode or args[0].name != expr.fingerprint.removeprefix("Format")
                    or expr.result_type not in STRING_TYPES):
                _fail(path, "floating formatting requires the corresponding IEEE slot and a String or Utf8 target")
            expected = ValueType(expr.result_type, args[0].nullable)
        elif expr.fingerprint in UTC_FORMAT_BYTES:
            if args[0].name != expr.fingerprint.removeprefix("Format") or expr.result_type not in STRING_TYPES:
                _fail(path, "UTC formatting requires the corresponding instant type and a String or Utf8 target")
            expected = ValueType(expr.result_type, args[0].nullable)
        elif expr.fingerprint in UNICODE_TEXT:
            if args[0].name != "Utf8":
                _fail(path, f"{expr.fingerprint} needs a Utf8 value")
            if expr.fingerprint == "Unicode.Substring" and [a.name for a in args[1:]] != ["Uint64", "Uint64"]:
                _fail(path, "Unicode.Substring needs two Uint64 bounds")
            if expr.fingerprint == "Unicode.ReplaceAll":
                if args[1:] != [ValueType("Utf8", False)] * 2:
                    _fail(path, "Unicode.ReplaceAll needs required Utf8 pattern and replacement")
                _, pattern, replacement = expr.args
                # SubstGlobal skips an empty pattern. Otherwise every
                # non-overlapping occurrence takes at least one byte.
                width = len(pattern.value.encode("utf-8")) if pattern.kind == "literal" else 1
                if replacement.kind != "literal" or (width and len(replacement.value.encode("utf-8")) > width):
                    _fail(path, "Unicode.ReplaceAll needs a non-growing literal replacement")
            expected = ValueType("Uint64" if expr.fingerprint == "Unicode.GetLength" else "Utf8", args[0].nullable)
        elif expr.fingerprint in UNICODE_CASE or expr.fingerprint in ASCII_CASE:
            carrier = "Utf8" if expr.fingerprint in UNICODE_CASE else "String"
            if args[0].name != carrier:
                _fail(path, f"{expr.fingerprint} needs a {carrier} value")
            expected = args[0]
        elif expr.fingerprint == "Concat":
            if any(a.name not in {"Utf8", "String"} for a in args):
                _fail(path, "Concat needs String or Utf8 arguments")
            expected = ValueType("Utf8" if all(a.name == "Utf8" for a in args) else "String", any(a.nullable for a in args))
        elif expr.fingerprint == "Substring":
            if [a.name for a in args] != ["String", "Uint32", "Uint32"]:
                _fail(path, "Substring needs String and two Uint32 bounds")
            expected = ValueType("String", args[0].nullable)
        elif expr.fingerprint in {"ParseDate", "ParseTimestamp"}:
            if args[0].name not in {"Utf8", "String"}:
                _fail(path, "text date parser requires String or Utf8")
            expected = ValueType(expr.fingerprint.removeprefix("Parse"), True)
        else:
            if any(a.name not in {"Utf8", "String"} for a in args):
                _fail(path, "text predicate needs String or Utf8 arguments")
            expected = ValueType("Bool", any(a.nullable for a in args))
        if ValueType(expr.result_type, expr.nullable) != expected:
            _fail(path, "text result type or nullability differs")
        return expected

    def _check_window(self, expr: Expr, path: str) -> ValueType:
        if expr.kind in WINDOW_PARTITION_KINDS:
            window_input = self.columns.get(expr.window_input)
            if window_input is None:
                _fail(path, f"window input column {expr.window_input!r} is not available")
            reduction = partition_reduction_type(expr.kind.removeprefix("window_"), window_input.type, window_input.nullable,
                                                 explicit_frame=True)
            if reduction is None:
                if expr.kind == "window_count":
                    _fail(path, "window_count requires a supported scalar or COUNT(*) carrier")
                _fail(path, f"unsupported {expr.kind} input type {window_input.type!r}")
            expected = ValueType(*reduction)
            if expected.name == DOUBLE and not self.binary64_mode:
                _fail(path, "integer window AVG requires binary64 semantics")
            if ValueType(expr.result_type, expr.nullable) != expected:
                result_type, _ = reduction
                description = f"Optional<{result_type}>" if expected.nullable else result_type
                _fail(path, f"{expr.kind} result must be {description}")
            for name in expr.partition_by:
                partition = self.columns.get(name)
                if partition is None:
                    _fail(path, f"window partition column {name!r} is not available")
                if not is_scalar_type(partition.type) or partition.type in FLOAT_TYPES or partition.type in OPAQUE_INPUT_TYPES:
                    _fail(path, f"{expr.kind} partition key type {partition.type!r} is unsupported")
            return expected

        if expr.kind in WINDOW_ROWS_KINDS:
            window_input = self.columns.get(expr.window_input)
            if window_input is None:
                _fail(path, f"window input column {expr.window_input!r} is not available")
            if window_input.value_type != ValueType(WHOLE_PARTITION_DECIMAL_SUM_TYPE, True):
                _fail(
                    path,
                    f"{expr.kind} input must be Optional<Decimal(35,2)>",
                )
            partition_name = expr.partition_by[0]
            partition = self.columns.get(partition_name)
            if partition is None:
                _fail(path, f"window partition column {partition_name!r} is not available")
            if not is_scalar_type(partition.type) or partition.type in FLOAT_TYPES or partition.type in OPAQUE_INPUT_TYPES:
                _fail(path, f"{expr.kind} partition key type {partition.type!r} is unsupported")
            order = expr.order_by[0]
            key = self.columns.get(order.column)
            if key is None:
                _fail(path, f"window order column {order.column!r} is not available")
            validate_order_column(key, order, path)
            return ValueType(WHOLE_PARTITION_DECIMAL_SUM_TYPE, True)

        if expr.kind in WINDOW_ORDERED_KINDS:
            if expr.kind in WINDOW_FRAME_KINDS:
                frame = expr.window_frame
                argument = self.columns.get(expr.window_input)
                if argument is None:
                    _fail(path, "missing window argument")
                reduction = frame.result_type(expr.kind.removeprefix("window_frame_"), argument.type, argument.nullable)
                if reduction is None or reduction != (expr.result_type, expr.nullable):
                    _fail(path, "moving window result differs from the typed reduction")
                if expr.result_type == DOUBLE and not self.binary64_mode:
                    _fail(path, "integer window AVG requires binary64 semantics")
                if frame.uses_key_distance:
                    key = self.columns.get(expr.order_by[0].column)
                    if len(expr.order_by) != 1 or key is None or key.type not in INTEGER_TYPES | {DOUBLE}:
                        _fail(path, "RANGE offsets require a single integer or Double order key")
            for order in expr.order_by:
                if order.comparison is not None and not self.binary64_mode:
                    _fail(path, "Double window order requires binary64 semantics")
                key = self.columns.get(order.column)
                if key is None:
                    _fail(path, f"window rank order column {order.column!r} is not available")
                validate_order_column(key, order, path)
            for partition in expr.partition_by:
                column = self.columns.get(partition)
                if column is None:
                    _fail(path, f"window rank partition column {partition!r} is not available")
                if not is_scalar_type(column.type) or column.type in FLOAT_TYPES or column.type in OPAQUE_INPUT_TYPES:
                    _fail(path, f"window rank partition type {column.type!r} is unsupported")
            return ValueType(expr.result_type, expr.nullable)
        _fail(path, f"unsupported expression kind {expr.kind!r}")

    def _check_opaque(self, expr: Expr, path: str) -> ValueType:
        if expr.kind == "opaque":
            if products.parse_type(expr.result_type):
                _fail(path, "product values require an explicit constructor")
            if expr.result_type == TZ_TIMESTAMP:
                _fail(path, "TzTimestamp requires a checked UTC period boundary")
            _string(expr.fingerprint, f"{path}.fingerprint")
            for index, arg in enumerate(expr.args):
                self.infer(arg, f"{path}.args[{index}]")
            return ValueType(expr.result_type, expr.nullable)

        if expr.kind == "checked_concat":
            if expr.result_type not in STRING_TYPES or expr.nullable:
                _fail(path, "checked_concat result must be non-null String or Utf8")
            prefix, label = RESTRICTED_CONCAT_FINGERPRINT_PREFIX, "root-Concat"
        elif expr.kind == "opaque_double":
            if expr.result_type != DOUBLE or expr.nullable is not True:
                _fail(path, "opaque_double result must be Optional<Double>")
            prefix, label = OPAQUE_DOUBLE_FINGERPRINT_PREFIX, "passive-Double"
        else:
            _fail(path, f"unsupported expression kind {expr.kind!r}")

        # Audited calls capture distinct source columns. The identity
        # suffix distinguishes their bodies when the inputs are the same.
        fingerprint = expr.fingerprint
        if not isinstance(fingerprint, str) or not fingerprint.startswith(prefix) or fingerprint == prefix:
            _fail(f"{path}.fingerprint",
                  f"{expr.kind} requires the audited {label} fingerprint prefix and a non-empty identity suffix")
        if any(arg.kind != "column" or arg.column is None for arg in expr.args):
            _fail(path, f"{expr.kind} arguments must be direct column references")
        if len({arg.column for arg in expr.args}) != len(expr.args):
            required = "three distinct" if expr.kind == "opaque_double" else "distinct"
            _fail(path, f"{expr.kind} arguments must reference {required} columns")
        for index, arg in enumerate(expr.args):
            arg_path = f"{path}.args[{index}]"
            argument = self.infer(arg, arg_path)
            if expr.kind == "opaque_double":
                if argument != ValueType("Int64", True):
                    _fail(arg_path, "opaque_double arguments must be Optional<Int64>")
            elif argument.name not in STRING_TYPES:
                _fail(arg_path, "checked_concat arguments must be stored String or Utf8 columns")
            elif expr.result_type == "Utf8" and argument.name != "Utf8":
                _fail(path, "Utf8 checked_concat cannot consume a stored String column")
        return ValueType(expr.result_type, expr.nullable)


TYPE_HANDLERS: Mapping[str, Callable[[_Scope, Expr, str], ValueType]] = bind_handlers({
    Rule.INPUT: _Scope._check_input,
    Rule.LOGIC: _Scope._check_logic,
    Rule.COMPARISON: _Scope._check_comparison,
    Rule.DECIMAL_KEY_ORDER: _Scope._check_decimal_key_order,
    Rule.MEMBERSHIP: _Scope._check_membership,
    Rule.CONDITIONAL: _Scope._check_conditional,
    Rule.ARITHMETIC: _Scope._check_arithmetic,
    Rule.ABSOLUTE: _Scope._check_absolute,
    Rule.EXTREMUM: _Scope._check_extremum,
    Rule.BITWISE: _Scope._check_bitwise,
    Rule.CONVERSION: _Scope._check_conversion,
    Rule.PICKLE: _Scope._check_pickle,
    Rule.PRODUCT: _Scope._check_product,
    Rule.BINARY64: _Scope._check_binary64,
    Rule.TEMPORAL: _Scope._check_temporal,
    Rule.TEXT: _Scope._check_text,
    Rule.WINDOW: _Scope._check_window,
    Rule.OPAQUE: _Scope._check_opaque,
})


def validate_order_column(
    column: Column,
    item: SortOrder,
    path: str,
) -> None:
    """Admit Double ordering only for one independently derived AVG lineage."""

    _bool(item.ascending, f"{path}.ascending")
    _bool(item.nulls_first, f"{path}.nulls_first")
    if column.type == DOUBLE:
        if item.comparison == BINARY64_ORDER_COMPARISON:
            return
        if item.comparison != INTEGRAL_AVG_RANK_COMPARISON:
            _fail(
                path,
                "completed integral AVG Double ordering requires comparison "
                f"{INTEGRAL_AVG_RANK_COMPARISON!r}",
            )
        if not column.integral_avg_rank:
            _fail(
                path,
                "integral AVG rank comparison requires a completed integral "
                "AVG output",
            )
        return
    if item.comparison is not None:
        _fail(path, "ordering comparison tags may only be used with Double")
    if not is_ordered_type(column.type):
        _fail(
            path,
            f"ordering type {column.type!r} is unsupported; "
            "modeled types are integers, String/Utf8, Date, Decimal, "
            "and certified completed integral AVG Double",
        )
