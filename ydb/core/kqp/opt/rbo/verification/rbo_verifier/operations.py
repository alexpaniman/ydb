"""Closed grammar of scalar operations consumed by the proof engine.

Names and argument counts describe canonical IR. The expression type
checker decides which overloads and bindings are legal. Window leaves
take their inputs from named columns, so their expression arity is zero.
"""

from dataclasses import dataclass
from enum import Enum, auto
from types import MappingProxyType
from typing import Mapping, TypeVar

from . import products
from .model import (
    BINARY64_ORDER_COMPARISON, DECIMAL_KEY_ORDERS, DOUBLE_UNARY, MAX_EXPR_NODES, MAX_STATIC_IN_ITEMS,
    WHOLE_PARTITION_DECIMAL_SUM_TYPE, WINDOW_FRAME_KINDS, WINDOW_KINDS, WINDOW_PARTITION_KINDS,
    WINDOW_RANK_FRAME, WINDOW_RANK_RESULT_TYPE, WINDOW_RANKING_KINDS, WINDOW_ROWS_KINDS,
    Expr, SortOrder, WindowFrame, _bool, _fail, _index, _string, _unique,
)
from .types import (
    BIT_BINARY, SCALAR_EXTREMA, TEMPORAL_UNARY, TEXT_CONVERSIONS, TOTAL_TEXT_PREDICATES,
    UNICODE_CASE, UNICODE_TEXT, VOID, is_scalar_type,
)


COMPARISONS = frozenset({"eq", "lt", "lte", "gt", "gte"})
ARITHMETIC = frozenset({"add", "sub", "mul", "div", "rem"})
FLOATING_CONVERSIONS = frozenset({"cast_double", "cast_float", "double_to_int", "float_to_int"})
CONVERSIONS = FLOATING_CONVERSIONS | frozenset({
    "cast_integral", "widen_integral", "wrap_integral", "cast_decimal",
    "decimal_to_int", "utf8_bytes",
})
SOURCE_TYPED = frozenset({"cast_decimal", "cast_double", "cast_float", "stable_pickle"})
ABSOLUTE = frozenset({"integer_abs", "decimal_abs"})
OPAQUE_CALLS = frozenset({"opaque", "opaque_double", "checked_concat"})

# The wire format groups operators by fields instead of by overload.
TYPED_BINARY = ARITHMETIC | BIT_BINARY | SCALAR_EXTREMA | {"round_double"}
TYPED_UNARY = CONVERSIONS | ABSOLUTE | TEMPORAL_UNARY | DOUBLE_UNARY | {"bit_not", "stable_pickle"}
TEXT_ARITIES = MappingProxyType({
    "Size": 1, "ValidateUtf8": 1, "ParseDate": 1, "ParseTimestamp": 1,
    "Concat": 2, "Substring": 3, "EndsWith": 2, "StartsWith": 2, "StringContains": 2,
    **dict.fromkeys(TOTAL_TEXT_PREDICATES, 2),
    **dict.fromkeys(TEXT_CONVERSIONS, 1),
    **dict.fromkeys(UNICODE_CASE, 1),
    **UNICODE_TEXT,
})


class Rule(Enum):
    """The type checker and encoder must implement every semantic rule."""

    INPUT = auto()
    LOGIC = auto()
    COMPARISON = auto()
    DECIMAL_KEY_ORDER = auto()
    MEMBERSHIP = auto()
    CONDITIONAL = auto()
    ARITHMETIC = auto()
    ABSOLUTE = auto()
    EXTREMUM = auto()
    BITWISE = auto()
    CONVERSION = auto()
    PICKLE = auto()
    PRODUCT = auto()
    BINARY64 = auto()
    TEMPORAL = auto()
    TEXT = auto()
    WINDOW = auto()
    OPAQUE = auto()


@dataclass(frozen=True, slots=True)
class Signature:
    rule: Rule
    group: str
    kinds: frozenset[str]
    minimum: int
    maximum: int
    declares_result: bool = True

    @property
    def arity(self) -> str:
        return str(self.minimum) if self.minimum == self.maximum else f"{self.minimum}..{self.maximum}"


SIGNATURES = (
    Signature(Rule.INPUT, "References", frozenset({"column", "bound"}), 0, 0, False),
    Signature(Rule.INPUT, "Values", frozenset({"parameter", "literal", "null", "void"}), 0, 0),
    Signature(Rule.LOGIC, "Boolean folds", frozenset({"and", "or"}), 1, MAX_EXPR_NODES - 1, False),
    Signature(Rule.LOGIC, "Boolean tests", frozenset({"exists", "not"}), 1, 1, False),
    Signature(Rule.COMPARISON, "Comparisons", COMPARISONS, 2, 2, False),
    Signature(Rule.DECIMAL_KEY_ORDER, "Decimal storage order", DECIMAL_KEY_ORDERS, 2, 2, False),
    Signature(Rule.MEMBERSHIP, "Static membership", frozenset({"in"}), 2, MAX_STATIC_IN_ITEMS + 1, False),
    Signature(Rule.MEMBERSHIP, "List membership", frozenset({"in_parameter"}), 1, 1),
    Signature(Rule.CONDITIONAL, "Branches", frozenset({"if", "if_present"}), 3, 3),
    Signature(Rule.ARITHMETIC, "Arithmetic", ARITHMETIC, 2, 2),
    Signature(Rule.ABSOLUTE, "Absolute values", ABSOLUTE, 1, 1),
    Signature(Rule.EXTREMUM, "Extrema", SCALAR_EXTREMA, 2, 2),
    Signature(Rule.BITWISE, "Bit operations", BIT_BINARY, 2, 2),
    Signature(Rule.BITWISE, "Bit complement", frozenset({"bit_not"}), 1, 1),
    Signature(Rule.CONVERSION, "Conversions", CONVERSIONS - FLOATING_CONVERSIONS, 1, 1),
    Signature(Rule.PICKLE, "Stable serialization", frozenset({"stable_pickle"}), 1, 1),
    Signature(Rule.PRODUCT, "Product constructor", frozenset({"product"}), 1, products.MAX_FIELDS),
    Signature(Rule.BINARY64, "Floating conversions", FLOATING_CONVERSIONS, 1, 1),
    Signature(Rule.BINARY64, "Double operations", DOUBLE_UNARY, 1, 1),
    Signature(Rule.BINARY64, "Double rounding", frozenset({"round_double"}), 2, 2),
    Signature(Rule.TEMPORAL, "Time operations", TEMPORAL_UNARY, 1, 1),
    Signature(Rule.TEXT, "Text calls", frozenset({"text_call"}), min(TEXT_ARITIES.values()), max(TEXT_ARITIES.values())),
    Signature(Rule.WINDOW, "Partition windows", WINDOW_PARTITION_KINDS, 0, 0),
    Signature(Rule.WINDOW, "Framed windows", WINDOW_FRAME_KINDS, 0, 0),
    Signature(Rule.WINDOW, "Running windows", WINDOW_ROWS_KINDS, 0, 0),
    Signature(Rule.WINDOW, "Ranking", WINDOW_RANKING_KINDS, 0, 0),
    Signature(Rule.OPAQUE, "Opaque function", frozenset({"opaque"}), 0, MAX_EXPR_NODES - 1),
    Signature(Rule.OPAQUE, "Passive Double", frozenset({"opaque_double"}), 3, 3),
    Signature(Rule.OPAQUE, "Checked concatenation", frozenset({"checked_concat"}), 1, 2),
)


def _index_signatures():
    result = {}
    for signature in SIGNATURES:
        for kind in signature.kinds:
            if kind in result:
                raise ValueError(f"duplicate expression signature for {kind!r}")
            result[kind] = signature
    if {s.rule for s in SIGNATURES} != set(Rule):
        raise ValueError("each expression rule must cover a registered operation")
    return MappingProxyType(result)


OPERATIONS = _index_signatures()


_Handler = TypeVar("_Handler")


def bind_handlers(handlers: Mapping[Rule, _Handler]) -> Mapping[str, _Handler]:
    """Bind the complete grammar once. No fallback for an unimplemented rule."""
    if set(handlers) != set(Rule) or not all(callable(fn) for fn in handlers.values()):
        raise ValueError("expected one handler per expression rule")
    return MappingProxyType({kind: handlers[sig.rule] for kind, sig in OPERATIONS.items()})


def check_shape(expr: Expr, path: str) -> None:
    """Reject malformed typed trees before a checker indexes their arguments."""
    if not isinstance(expr, Expr) or not isinstance(expr.args, tuple):
        _fail(path, "expected an expression with an immutable argument tuple")
    signature = OPERATIONS.get(expr.kind) if isinstance(expr.kind, str) else None
    if signature is None:
        _fail(path, f"unsupported expression kind {expr.kind!r}")
    if not signature.minimum <= len(expr.args) <= signature.maximum:
        if expr.kind == "checked_concat":
            _fail(path, "checked_concat requires one or two stored-text arguments")
        if expr.kind == "opaque_double":
            _fail(path, "opaque_double requires exactly three arguments")
        _fail(path, f"wrong number of arguments for {expr.kind}, expected {signature.arity}, got {len(expr.args)}")
    for index, arg in enumerate(expr.args):
        if not isinstance(arg, Expr) or not isinstance(arg.kind, str):
            _fail(f"{path}.args[{index}]", "expected an expression with a named operation")
    if expr.kind == "void":
        if expr.result_type not in (None, VOID) or expr.nullable is not None and expr.nullable is not False:
            _fail(path, "void requires the non-null Void marker")
    elif signature.declares_result:
        if not isinstance(expr.result_type, str) or not is_scalar_type(expr.result_type):
            _fail(path, f"{expr.kind} requires a scalar type")
        _bool(expr.nullable, f"{path}.nullable")
    if type(expr.null_safe) is not bool or expr.null_safe and expr.kind != "eq":
        _fail(path, "only equality may request null-safe comparison")
    if expr.kind == "text_call":
        check_text_call(expr.fingerprint, len(expr.args), path)
    if expr.kind in WINDOW_KINDS:
        _check_window(expr, path)


def check_text_call(name: str | None, count: int, path: str) -> None:
    if not isinstance(name, str) or name not in TEXT_ARITIES:
        _fail(path, "unknown text operation")
    if count != TEXT_ARITIES[name]:
        _fail(path, "wrong text operation arity")


def _check_window(expr: Expr, path: str) -> None:
    """Checks independent of the input schema, projection and semantic mode."""
    kind = expr.kind
    columns = expr.partition_by
    if not isinstance(columns, tuple):
        _fail(f"{path}.partition_by", "expected a tuple of partition columns")
    if kind not in WINDOW_PARTITION_KINDS and len(columns) > 4:
        _fail(f"{path}.partition_by", f"{kind} admits at most four partition columns")
    for column in columns:
        _string(column, f"{path}.partition_by")
    _unique(columns, f"{path}.partition_by")
    if kind not in WINDOW_RANKING_KINDS:
        _string(expr.window_input, f"{path}.input")
    elif expr.window_input is not None:
        _fail(path, f"{kind} has no input column")
    if kind in WINDOW_PARTITION_KINDS:
        if any(value is not None for value in (expr.window_name, expr.execution_order, expr.order_by, expr.window_frame)):
            _fail(path, f"{kind} cannot carry an ordered frame")
        return

    _string(expr.window_name, f"{path}.window_name")
    _index(expr.execution_order, f"{path}.execution_order")
    order = expr.order_by
    if not isinstance(order, tuple) or len(order) > 2:
        _fail(f"{path}.order_by", f"{kind} admits at most two order keys")
    frame = expr.window_frame
    if kind in WINDOW_FRAME_KINDS:
        if not isinstance(frame, WindowFrame) or not frame.valid() or not order:
            _fail(path, "moving windows require a valid frame and ORDER BY")
    elif frame != WINDOW_RANK_FRAME:
        _fail(f"{path}.frame", f"{kind} frame must be {WINDOW_RANK_FRAME!r}")
    for key in order:
        if not isinstance(key, SortOrder):
            _fail(f"{path}.order_by", "expected a direct order key")
        _string(key.column, f"{path}.order_by.column")
        _bool(key.ascending, f"{path}.order_by.ascending")
        _bool(key.nulls_first, f"{path}.order_by.nulls_first")
        if key.comparison is not None and not (
            isinstance(frame, WindowFrame) and frame.unit == "range" and key.comparison == BINARY64_ORDER_COMPARISON
        ):
            _fail(f"{path}.order_by", f"{kind} requires untagged direct order keys")

    if kind in WINDOW_ROWS_KINDS:
        if len(columns) != 1:
            _fail(f"{path}.partition_by", f"{kind} requires exactly one partition key")
        if len(order) != 1:
            _fail(f"{path}.order_by", f"{kind} requires one direct order key")
        if expr.result_type != WHOLE_PARTITION_DECIMAL_SUM_TYPE or expr.nullable is not True:
            _fail(path, f"{kind} result must be Optional<Decimal(35,2)>")
    elif kind in WINDOW_RANKING_KINDS:
        if expr.result_type != WINDOW_RANK_RESULT_TYPE or expr.nullable is not False:
            _fail(path, f"{kind} result must be non-null Uint64")
