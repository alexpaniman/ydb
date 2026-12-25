"""Expression type and nullability inference under a column and binding scope.

The same checker runs on decoded expressions and typed plans constructed
directly in Python. Order checks also apply to staged merge keys.
"""

from __future__ import annotations

import re
from typing import Mapping

from . import decimal, regexp
from .list_parameters import LIST_TYPES
from .types import (
    ASCII_CASE, ASCII_PREDICATES, BIT_OPERATIONS, BOOL, DOUBLE, FROM_UNITS, INTEGER_TYPES, OPAQUE_INPUT_TYPES,
    SCALAR_EXTREMA, STRING_TYPES, TEMPORAL_LAYOUTS, TEMPORAL_UNARY, TZ_TIMESTAMP, UNICODE_CASE, UNICODE_TEXT,
    UTC_FORMAT_BYTES, UTC_START, UTC_TYPES, VOID, bit_result, equality_comparison_compatible,
    integer_arithmetic_type, integer_bounds, integer_comparison_compatible, integer_fits_utc, is_ascii_needle,
    is_ordered_type, is_scalar_type, narrows_time, ordering_comparison_compatible, partition_reduction_type,
    static_in_comparison_compatible, supports_scalar_extrema, supports_stable_pickle, temporal_arithmetic,
    temporal_int_fits, temporal_result,
)
from .ir import (
    BINARY64_ORDER_COMPARISON, Column, DOUBLE_TESTS, DOUBLE_UNARY, Expr, INTEGRAL_AVG_RANK_COMPARISON,
    OPAQUE_DOUBLE_FINGERPRINT_PREFIX, RESTRICTED_CONCAT_FINGERPRINT_PREFIX, SortOrder, ValueType,
    WHOLE_PARTITION_DECIMAL_SUM_TYPE, WINDOW_FRAME_KINDS, WINDOW_ORDERED_KINDS, WINDOW_PARTITION_KINDS,
    WINDOW_RANK_FRAME, WINDOW_RANK_RESULT_TYPE, WINDOW_ROWS_KINDS, WINDOW_ROWS_ORDER_TYPE,
    WINDOW_ROWS_PARTITION_TYPE, WindowFrame, _bool, _fail, _string, _validate_literal,
)


def infer_expression(
    expr: Expr,
    columns: Mapping[str, Column],
    path: str,
    bindings: tuple[ValueType, ...] = (),
    *,
    binary64_mode: bool = False,
) -> ValueType:
    def infer(child, scope, child_path, bound=bindings):
        return infer_expression(child, scope, child_path, bound, binary64_mode=binary64_mode)

    def shallow_type(candidate: Expr) -> str | None:
        if candidate.kind == "column":
            column = columns.get(candidate.column or "")
            return None if column is None else column.type
        if candidate.kind == "bound":
            if candidate.depth is None or not 0 <= candidate.depth < len(bindings):
                return None
            return bindings[candidate.depth].name
        if candidate.kind == "void":
            return VOID
        if candidate.kind in {
            "and",
            "or",
            "not",
            "exists",
            "in",
            "eq",
            "lt",
            "lte",
            "gt",
            "gte",
        }:
            return BOOL
        return candidate.result_type

    # Double has no interpreted scalar semantics in v1.  It is only an SMT
    # identity token created by the one audited constructor and thereafter
    # transported by direct column references.
    if not binary64_mode and expr.kind not in {"column", "opaque_double"}:
        if shallow_type(expr) == DOUBLE:
            _fail(
                path,
                "Double may be returned only by opaque_double or a direct column",
            )
        if any(shallow_type(argument) == DOUBLE for argument in expr.args):
            _fail(path, f"{expr.kind} may not consume Double")

    if expr.kind == "column":
        if expr.column not in columns:
            _fail(path, f"column {expr.column!r} is not available")
        value_type = columns[expr.column].value_type
        if value_type.name == VOID:
            _fail(path, "void may only flow transparently to a canonical count aggregate")
        return value_type

    if expr.kind == "bound":
        if expr.depth is None or not 0 <= expr.depth < len(bindings):
            _fail(path, "bound expression does not refer to an enclosing IfPresent handler")
        return bindings[expr.depth]

    if expr.kind == "void":
        _fail(path, "void may only flow transparently to a canonical count aggregate")

    if expr.kind == "stable_pickle":
        if (not supports_stable_pickle(expr.source_type)
                or expr.result_type != "String" or expr.nullable is not False
                or len(expr.args) != 1):
            _fail(path, "StablePickle requires an audited scalar and non-null String result")
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
        if argument.name != expr.source_type:
            _fail(path, "StablePickle source_type disagrees with its argument")
        return ValueType("String", False)

    if expr.kind == "text_call":
        args = [infer(arg, columns, f"{path}.args[{i}]", bindings) for i, arg in enumerate(expr.args)]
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

    if expr.kind in {"literal", "null", "opaque", "parameter"}:
        if not isinstance(expr.result_type, str) or not is_scalar_type(expr.result_type) or type(expr.nullable) is not bool:
            _fail(path, f"{expr.kind} requires a scalar type and exact nullability")
        if expr.result_type == TZ_TIMESTAMP and expr.kind != "null":
            _fail(path, "TzTimestamp requires a checked UTC period boundary")
        if expr.kind != "opaque" and expr.args:
            _fail(path, f"{expr.kind} cannot have arguments")
        if expr.kind == "literal":
            # A typed rewrite may retain the optional slot when it folds
            # a computation to a present value. Its payload must still fit.
            _validate_literal(expr.value, expr.result_type, path)
        elif expr.kind == "null":
            if not expr.nullable or expr.value is not None:
                _fail(path, "null must be nullable with no payload")
        elif expr.kind == "opaque":
            _string(expr.fingerprint, f"{path}.fingerprint")
            for index, arg in enumerate(expr.args):
                infer(arg, columns, f"{path}.args[{index}]", bindings)
        return ValueType(expr.result_type, expr.nullable)

    if expr.kind in WINDOW_PARTITION_KINDS:
        if expr.window_input is None or expr.partition_by is None:
            _fail(path, f"{expr.kind} must name its argument and partition")
        window_input = columns.get(expr.window_input)
        if window_input is None:
            _fail(path, f"window input column {expr.window_input!r} is not available")
        reduction = partition_reduction_type(expr.kind.removeprefix("window_"), window_input.type, window_input.nullable,
                                             explicit_frame=True)
        if reduction is None:
            if expr.kind == "window_count":
                _fail(path, "window_count requires a supported scalar or COUNT(*) carrier")
            _fail(path, f"unsupported {expr.kind} input type {window_input.type!r}")
        expected = ValueType(*reduction)
        if expected.name == DOUBLE and not binary64_mode:
            _fail(path, "integer window AVG requires binary64 semantics")
        if ValueType(expr.result_type, expr.nullable) != expected:
            result_type, _ = reduction
            description = f"Optional<{result_type}>" if expected.nullable else result_type
            _fail(path, f"{expr.kind} result must be {description}")
        for name in expr.partition_by:
            partition = columns.get(name)
            if partition is None:
                _fail(path, f"window partition column {name!r} is not available")
            if not is_scalar_type(partition.type) or partition.type == DOUBLE or partition.type in OPAQUE_INPUT_TYPES:
                _fail(path, f"{expr.kind} partition key type {partition.type!r} is unsupported")
        return expected

    if expr.kind in WINDOW_ROWS_KINDS:
        if (
            expr.result_type != WHOLE_PARTITION_DECIMAL_SUM_TYPE
            or expr.nullable is not True
            or expr.window_input is None
            or expr.partition_by is None
            or len(expr.partition_by) != 1
            or expr.window_name is None
            or not expr.window_name
            or expr.execution_order is None
            or expr.order_by is None
            or len(expr.order_by) != 1
            or expr.window_frame != WINDOW_RANK_FRAME
        ):
            _fail(path, f"{expr.kind} must carry the audited q51 ROWS shape")
        window_input = columns.get(expr.window_input)
        if window_input is None:
            _fail(path, f"window input column {expr.window_input!r} is not available")
        if window_input.value_type != ValueType(WHOLE_PARTITION_DECIMAL_SUM_TYPE, True):
            _fail(
                path,
                f"{expr.kind} input must be Optional<Decimal(35,2)>",
            )
        partition_name = expr.partition_by[0]
        partition = columns.get(partition_name)
        if partition is None:
            _fail(path, f"window partition column {partition_name!r} is not available")
        if partition.type != WINDOW_ROWS_PARTITION_TYPE:
            _fail(path, f"{expr.kind} partition key must be Int64 or Optional<Int64>")
        order = expr.order_by[0]
        if (
            not order.ascending
            or not order.nulls_first
            or order.comparison is not None
        ):
            _fail(
                path,
                f"{expr.kind} requires one ascending nulls-first direct order key",
            )
        key = columns.get(order.column)
        if key is None:
            _fail(path, f"window order column {order.column!r} is not available")
        if key.value_type not in {ValueType(t, True) for t in (WINDOW_ROWS_ORDER_TYPE, "String", "Utf8")}:
            _fail(path, f"{expr.kind} order key must be Optional<Date>, Optional<String> or Optional<Utf8>")
        return ValueType(WHOLE_PARTITION_DECIMAL_SUM_TYPE, True)

    if expr.kind in WINDOW_ORDERED_KINDS:
        if expr.kind in WINDOW_FRAME_KINDS:
            frame = expr.window_frame
            if not isinstance(frame, WindowFrame) or not frame.valid() or not expr.order_by:
                _fail(path, "moving windows require a valid frame and ORDER BY")
            argument = columns.get(expr.window_input)
            if argument is None:
                _fail(path, "missing window argument")
            reduction = frame.result_type(expr.kind.removeprefix("window_frame_"), argument.type, argument.nullable)
            if reduction is None or reduction != (expr.result_type, expr.nullable):
                _fail(path, "moving window result differs from the typed reduction")
            if expr.result_type == DOUBLE and not binary64_mode:
                _fail(path, "integer window AVG requires binary64 semantics")
            if frame.uses_key_distance:
                key = columns.get(expr.order_by[0].column)
                if len(expr.order_by) != 1 or key is None or key.type not in INTEGER_TYPES | {DOUBLE}:
                    _fail(path, "RANGE offsets require a single integer or Double order key")
        elif (expr.window_frame != WINDOW_RANK_FRAME or expr.result_type != WINDOW_RANK_RESULT_TYPE
              or expr.nullable is not False):
            _fail(path, "invalid ranking frame or result")
        if (
            expr.partition_by is None
            or len(expr.partition_by) > 4
            or expr.window_name is None
            or not expr.window_name
            or expr.execution_order is None
            or expr.order_by is None
            or len(expr.order_by) > 2
        ):
            _fail(path, f"{expr.kind} must carry a valid ranking window definition")
        for order in expr.order_by:
            # RANGE with no offset compares peer ranks. Rank ordering and
            # numeric endpoints both use MiniKQL's binary64 order on keys.
            if order.comparison is not None and not (
                    expr.kind in WINDOW_FRAME_KINDS and expr.window_frame.unit == "range"
                    and binary64_mode and order.comparison == BINARY64_ORDER_COMPARISON):
                _fail(path, f"{expr.kind} requires untagged direct order keys")
            key = columns.get(order.column)
            if key is None:
                _fail(path, f"window rank order column {order.column!r} is not available")
            validate_order_column(key, order, path)
        for partition in expr.partition_by:
            column = columns.get(partition)
            if column is None:
                _fail(path, f"window rank partition column {partition!r} is not available")
            if not is_scalar_type(column.type) or column.type == DOUBLE or column.type in OPAQUE_INPUT_TYPES:
                _fail(path, f"window rank partition type {column.type!r} is unsupported")
        return ValueType(expr.result_type, expr.nullable)

    if expr.kind == "checked_concat":
        if expr.result_type not in {"String", "Utf8"} or expr.nullable:
            _fail(path, "checked_concat result must be non-null String or Utf8")
        fingerprint = expr.fingerprint
        if not (
            isinstance(fingerprint, str)
            and fingerprint.startswith(RESTRICTED_CONCAT_FINGERPRINT_PREFIX)
            and len(fingerprint) > len(RESTRICTED_CONCAT_FINGERPRINT_PREFIX)
        ):
            _fail(
                f"{path}.fingerprint",
                "checked_concat requires the audited root-Concat fingerprint prefix "
                "and a non-empty identity suffix",
            )
        if not 1 <= len(expr.args) <= 2:
            _fail(path, "checked_concat requires one or two stored-text arguments")
        if any(
            argument.kind != "column" or argument.column is None
            for argument in expr.args
        ):
            _fail(path, "checked_concat arguments must be direct column references")
        argument_columns = tuple(argument.column for argument in expr.args)
        if len(set(argument_columns)) != len(argument_columns):
            _fail(path, "checked_concat arguments must reference distinct columns")
        for index, arg in enumerate(expr.args):
            argument = infer(
                arg,
                columns,
                f"{path}.args[{index}]",
                bindings,
            )
            if argument.name not in {"String", "Utf8"}:
                _fail(
                    f"{path}.args[{index}]",
                    "checked_concat arguments must be stored String or Utf8 columns",
                )
            if expr.result_type == "Utf8" and argument.name != "Utf8":
                _fail(path, "Utf8 checked_concat cannot consume a stored String column")
        return ValueType(expr.result_type, False)

    if expr.kind == "opaque_double":
        if expr.result_type != DOUBLE or expr.nullable is not True:
            _fail(path, "opaque_double result must be Optional<Double>")
        fingerprint = expr.fingerprint
        if not (
            isinstance(fingerprint, str)
            and fingerprint.startswith(OPAQUE_DOUBLE_FINGERPRINT_PREFIX)
            and len(fingerprint) > len(OPAQUE_DOUBLE_FINGERPRINT_PREFIX)
        ):
            _fail(
                f"{path}.fingerprint",
                "opaque_double requires the audited passive-Double fingerprint prefix "
                "and a non-empty identity suffix",
            )
        if len(expr.args) != 3:
            _fail(path, "opaque_double requires exactly three arguments")
        if any(
            argument.kind != "column" or argument.column is None
            for argument in expr.args
        ):
            _fail(path, "opaque_double arguments must be direct column references")
        argument_columns = tuple(argument.column for argument in expr.args)
        if len(set(argument_columns)) != 3:
            _fail(path, "opaque_double arguments must reference three distinct columns")
        for index, arg in enumerate(expr.args):
            argument = infer(
                arg,
                columns,
                f"{path}.args[{index}]",
                bindings,
            )
            if argument != ValueType("Int64", True):
                _fail(
                    f"{path}.args[{index}]",
                    "opaque_double arguments must be Optional<Int64>",
                )
        return ValueType(DOUBLE, True)

    if expr.kind in {"and", "or", "not"}:
        argument_types = [
            infer(arg, columns, f"{path}.args[{index}]", bindings)
            for index, arg in enumerate(expr.args)
        ]
        if any(argument.name != BOOL for argument in argument_types):
            _fail(path, f"{expr.kind} requires Boolean arguments")
        return ValueType(BOOL, any(argument.nullable for argument in argument_types))

    if expr.kind == "exists":
        infer(expr.args[0], columns, f"{path}.arg", bindings)
        return ValueType(BOOL, False)

    if expr.kind == "in_parameter":
        if len(expr.args) != 1 or expr.parameter_type not in LIST_TYPES or type(expr.ansi) is not bool:
            _fail(path, "malformed IN parameter expression")
        lookup = infer(expr.args[0], columns, f"{path}.lookup", bindings)
        if lookup.name != "String":
            _fail(path, "IN parameter lookup must be exactly String or Optional<String>")
        nullable = lookup.nullable or (expr.ansi and expr.parameter_type == "List<Optional<String>>")
        if expr.result_type != BOOL or type(expr.nullable) is not bool or expr.nullable != nullable:
            _fail(path, "IN parameter result type/nullability disagrees with native SQL semantics")
        return ValueType(BOOL, nullable)

    if expr.kind == "in":
        lookup = infer(expr.args[0], columns, f"{path}.lookup", bindings)
        item_name = None
        for index, item_expr in enumerate(expr.args[1:]):
            item_path = f"{path}.items[{index}]"
            item = infer(item_expr, columns, item_path, bindings)
            if item.nullable:
                _fail(item_path, "IN items must be non-nullable")
            if item_name is None:
                item_name = item.name
            elif item.name != item_name:
                _fail(item_path, f"IN items must have one type, starting with {item_name!r}")
            if decimal.is_type(lookup.name) or decimal.is_type(item.name):
                _fail(item_path, "Decimal IN is not supported")
            if lookup.name == item.name == DOUBLE and binary64_mode:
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

    if expr.kind in {"eq", "lt", "lte", "gt", "gte"}:
        if type(expr.null_safe) is not bool or expr.null_safe and expr.kind != "eq":
            _fail(path, "only equality may request null-safe comparison")
        left = infer(expr.args[0], columns, f"{path}.left", bindings)
        right = infer(expr.args[1], columns, f"{path}.right", bindings)
        if DOUBLE in {left.name, right.name}:
            if not binary64_mode or left.name != DOUBLE or right.name != DOUBLE:
                _fail(path, "binary64 comparison requires two Double operands and explicit binary64 mode")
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
        return ValueType(BOOL, False if expr.null_safe else left.nullable or right.nullable)

    if expr.kind in SCALAR_EXTREMA:
        left = infer(expr.args[0], columns, f"{path}.left", bindings)
        right = infer(expr.args[1], columns, f"{path}.right", bindings)
        if (left != right or not supports_scalar_extrema(left.name)
                or (left.name == DOUBLE and not binary64_mode)
                or (expr.result_type, expr.nullable) != (left.name, left.nullable)):
            _fail(path, f"invalid {expr.kind} operands, result type or nullability")
        return left

    if expr.kind in BIT_OPERATIONS:
        args = tuple(infer(arg, columns, f"{path}.args[{i}]", bindings) for i, arg in enumerate(expr.args))
        expected = bit_result(expr.kind, tuple((arg.name, arg.nullable) for arg in args))
        if expected != (expr.result_type, expr.nullable):
            _fail(path, f"invalid {expr.kind} operands, result width or nullability")
        return ValueType(*expected)

    if expr.kind in {"add", "sub", "mul", "div", "rem"}:
        assert expr.result_type is not None and expr.nullable is not None
        left = infer(expr.args[0], columns, f"{path}.left", bindings)
        right = infer(expr.args[1], columns, f"{path}.right", bindings)
        temporal = temporal_arithmetic(expr.kind, left.name, right.name)
        if temporal is not None:
            result_type, can_overflow = temporal
            result = ValueType(result_type, left.nullable or right.nullable or can_overflow)
            if result != ValueType(expr.result_type, expr.nullable):
                _fail(path, "temporal arithmetic result type or nullability disagrees with its operands")
            return result
        if expr.result_type == DOUBLE:
            if not binary64_mode or left.name != DOUBLE or right.name != DOUBLE:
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

    if expr.kind in TEMPORAL_UNARY or expr.kind == "utf8_bytes":
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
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
        if expr.kind == "utf8_bytes":
            result = "String" if argument.name == "Utf8" else None
        else:
            result = temporal_result(expr.kind, argument.name)
        nullable = (argument.nullable or expr.kind in FROM_UNITS or expr.kind in UTC_START
                    or narrows_time(argument.name, result))
        if result is None or expr.result_type != result or expr.nullable != nullable:
            _fail(path, f"invalid {expr.kind} input, result or nullability")
        return ValueType(result, nullable)

    if expr.kind == "double_to_int":
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
        if not binary64_mode or argument.name != DOUBLE or expr.result_type not in INTEGER_TYPES or not expr.nullable:
            _fail(path, "double_to_int requires binary64 mode, a Double input and a nullable integer result")
        return ValueType(expr.result_type, True)

    if expr.kind == "round_double":
        argument = infer(expr.args[0], columns, f"{path}.left", bindings)
        precision = infer(expr.args[1], columns, f"{path}.right", bindings)
        if (not binary64_mode or argument.name != DOUBLE or precision.name != "Int32"
                or ValueType(expr.result_type, expr.nullable) != argument):
            _fail(path, "round_double requires binary64 mode, Double and Int32 precision")
        return argument

    if expr.kind == "cast_double" or expr.kind in DOUBLE_UNARY:
        if not binary64_mode:
            _fail(path, "active Double expressions require explicit binary64 semantics")
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
        expected_type = BOOL if expr.kind in DOUBLE_TESTS else DOUBLE
        if expr.result_type != expected_type or expr.nullable != argument.nullable:
            _fail(path, "binary64 unary result type and source nullability must match exactly")
        if expr.kind == "cast_double":
            if expr.source_type != argument.name or integer_bounds(argument.name) is None:
                _fail(path, "cast_double requires its exact integral source type")
        elif argument.name != DOUBLE:
            _fail(path, f"{expr.kind} requires a Double argument")
        return ValueType(expected_type, argument.nullable)

    if expr.kind == "integer_abs":
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
        if argument.name not in INTEGER_TYPES or argument != ValueType(expr.result_type, expr.nullable):
            _fail(path, "integer_abs must preserve the integer type and nullability")
        return argument

    if expr.kind == "decimal_abs":
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
        if not decimal.is_type(argument.name) or argument != ValueType(expr.result_type, expr.nullable):
            _fail(path, "decimal_abs must preserve the Decimal type and nullability")
        return argument

    if expr.kind == "cast_decimal":
        assert expr.result_type is not None and expr.nullable is not None
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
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
        source = decimal.parse_type(argument.name)
        if argument.name in INTEGER_TYPES:
            pass
        elif source is None:
            _fail(path, "Decimal cast source must be integral or Decimal")
        elif not decimal.cast_is_possible(source, result):
            _fail(path, "Decimal cast has impossible precision/scale overlap")
        if expr.nullable != argument.nullable:
            _fail(path, "Decimal cast result nullability must match its source")
        return ValueType(expr.result_type, expr.nullable)

    if expr.kind == "decimal_to_int":
        arg = infer(expr.args[0], columns, f"{path}.arg", bindings)
        dtype = decimal.parse_type(arg.name)
        if dtype is None or dtype.integral_digits < 1 or integer_bounds(expr.result_type) is None or expr.nullable is not True:
            _fail(path, "decimal_to_int requires a Decimal with integral digits and a nullable integer result")
        return ValueType(expr.result_type, True)

    if expr.kind == "wrap_integral":
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
        unsigned_bits = argument.name.startswith("Int") and expr.result_type == "Uint" + argument.name[3:]
        if (expr.result_type not in INTEGER_TYPES or argument.name not in INTEGER_TYPES
                or expr.nullable != argument.nullable
                or (not unsigned_bits and integer_arithmetic_type(argument.name, expr.result_type) != expr.result_type)
                or integer_comparison_compatible(argument.name, expr.result_type)):
            _fail(path, "invalid signedness conversion for integer arithmetic")
        return ValueType(expr.result_type, argument.nullable)

    if expr.kind in {"cast_integral", "widen_integral"}:
        assert expr.result_type is not None and expr.nullable is not None
        argument = infer(expr.args[0], columns, f"{path}.arg", bindings)
        if argument.name not in INTEGER_TYPES:
            _fail(path, "integral SafeCast source must be an integer")
        if expr.result_type not in INTEGER_TYPES:
            _fail(path, "integral SafeCast result must be an integer")
        source_bounds = integer_bounds(argument.name)
        result_bounds = integer_bounds(expr.result_type)
        assert source_bounds is not None and result_bounds is not None
        source_lower, source_upper = source_bounds
        result_lower, result_upper = result_bounds
        if expr.kind == "widen_integral":
            if not (result_lower <= source_lower and source_upper <= result_upper and expr.nullable == argument.nullable):
                _fail(path, "integer widening must preserve the complete input domain and nullability")
            return ValueType(expr.result_type, argument.nullable)
        if not expr.nullable:
            _fail(path, "integral SafeCast result must be nullable")
        if result_lower <= source_lower and source_upper <= result_upper:
            _fail(path, "integral SafeCast must be a partial conversion")
        return ValueType(expr.result_type, True)

    if expr.kind == "if":
        assert expr.result_type is not None and expr.nullable is not None
        condition = infer(
            expr.args[0],
            columns,
            f"{path}.condition",
            bindings,
        )
        if condition.name != BOOL:
            _fail(f"{path}.condition", "If condition must be Boolean")
        then = infer(expr.args[1], columns, f"{path}.then", bindings)
        otherwise = infer(expr.args[2], columns, f"{path}.else", bindings)
        if then.name != expr.result_type or otherwise.name != expr.result_type:
            _fail(path, "If branch types must exactly match its result type")
        expected_nullable = condition.nullable or then.nullable or otherwise.nullable
        if expr.nullable != expected_nullable:
            _fail(path, "If nullability must equal the OR of condition and branches")
        return ValueType(expr.result_type, expr.nullable)

    if expr.kind == "if_present":
        assert expr.result_type is not None and expr.nullable is not None
        optional = infer(expr.args[0], columns, f"{path}.optional", bindings)
        if not optional.nullable:
            _fail(f"{path}.optional", "IfPresent optional must be nullable")
        result = ValueType(expr.result_type, expr.nullable)
        present = infer(
            expr.args[1],
            columns,
            f"{path}.present",
            (ValueType(optional.name, False), *bindings),
        )
        missing = infer(expr.args[2], columns, f"{path}.missing", bindings)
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
