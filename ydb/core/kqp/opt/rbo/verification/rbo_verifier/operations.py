"""Closed grammar of scalar operations consumed by the proof engine.

Names and argument counts describe canonical IR. The expression type
checker decides which overloads and bindings are legal. Window leaves
take their inputs from named columns, so their expression arity is zero.
"""

from dataclasses import dataclass
from types import MappingProxyType

from .ir import (
    DOUBLE_UNARY, MAX_EXPR_NODES, MAX_STATIC_IN_ITEMS, WINDOW_FRAME_KINDS, WINDOW_PARTITION_KINDS,
    WINDOW_RANKING_KINDS, WINDOW_ROWS_KINDS, Expr, _fail,
)
from .types import (
    BIT_BINARY, SCALAR_EXTREMA, TEMPORAL_UNARY, TEXT_CONVERSIONS, TOTAL_TEXT_PREDICATES,
    UNICODE_CASE, UNICODE_TEXT, VOID, is_scalar_type,
)


COMPARISONS = frozenset({"eq", "lt", "lte", "gt", "gte"})
ARITHMETIC = frozenset({"add", "sub", "mul", "div", "rem"})
CONVERSIONS = frozenset({
    "cast_integral", "widen_integral", "wrap_integral", "cast_decimal", "cast_double",
    "decimal_to_int", "double_to_int", "utf8_bytes",
})
SOURCE_TYPED = frozenset({"cast_decimal", "cast_double", "stable_pickle"})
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


@dataclass(frozen=True, slots=True)
class Signature:
    group: str
    kinds: frozenset[str]
    minimum: int
    maximum: int
    declares_result: bool = True


SIGNATURES = (
    Signature("References", frozenset({"column", "bound"}), 0, 0, False),
    Signature("Values", frozenset({"parameter", "literal", "null", "void"}), 0, 0),
    Signature("Boolean folds", frozenset({"and", "or"}), 1, MAX_EXPR_NODES - 1, False),
    Signature("Boolean tests", frozenset({"exists", "not"}), 1, 1, False),
    Signature("Comparisons", COMPARISONS, 2, 2, False),
    Signature("Static membership", frozenset({"in"}), 2, MAX_STATIC_IN_ITEMS + 1, False),
    Signature("List membership", frozenset({"in_parameter"}), 1, 1),
    Signature("Branches", frozenset({"if", "if_present"}), 3, 3),
    Signature("Arithmetic", ARITHMETIC, 2, 2),
    Signature("Absolute values", ABSOLUTE, 1, 1),
    Signature("Extrema", SCALAR_EXTREMA, 2, 2),
    Signature("Bit operations", BIT_BINARY, 2, 2),
    Signature("Bit complement", frozenset({"bit_not"}), 1, 1),
    Signature("Conversions", CONVERSIONS, 1, 1),
    Signature("Stable serialization", frozenset({"stable_pickle"}), 1, 1),
    Signature("Double operations", DOUBLE_UNARY, 1, 1),
    Signature("Double rounding", frozenset({"round_double"}), 2, 2),
    Signature("Time operations", TEMPORAL_UNARY, 1, 1),
    Signature("Text calls", frozenset({"text_call"}), min(TEXT_ARITIES.values()), max(TEXT_ARITIES.values())),
    Signature("Partition windows", WINDOW_PARTITION_KINDS, 0, 0),
    Signature("Framed windows", WINDOW_FRAME_KINDS, 0, 0),
    Signature("Running windows", WINDOW_ROWS_KINDS, 0, 0),
    Signature("Ranking", WINDOW_RANKING_KINDS, 0, 0),
    Signature("Opaque function", frozenset({"opaque"}), 0, MAX_EXPR_NODES - 1),
    Signature("Passive Double", frozenset({"opaque_double"}), 3, 3),
    Signature("Checked concatenation", frozenset({"checked_concat"}), 1, 2),
)


def _index():
    result = {}
    for signature in SIGNATURES:
        for kind in signature.kinds:
            if kind in result:
                raise ValueError(f"duplicate expression signature for {kind!r}")
            result[kind] = signature
    return MappingProxyType(result)


OPERATIONS = _index()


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
        _fail(path, f"wrong number of arguments for {expr.kind}: {len(expr.args)}")
    if expr.kind == "void":
        if expr.result_type not in (None, VOID) or expr.nullable is not None and expr.nullable is not False:
            _fail(path, "void requires the non-null Void marker")
    elif signature.declares_result:
        if not isinstance(expr.result_type, str) or not is_scalar_type(expr.result_type) or type(expr.nullable) is not bool:
            _fail(path, f"{expr.kind} requires a scalar type and exact nullability")
    if type(expr.null_safe) is not bool or expr.null_safe and expr.kind != "eq":
        _fail(path, "only equality may request null-safe comparison")
    if expr.kind == "text_call":
        check_text_call(expr.fingerprint, len(expr.args), path)


def check_text_call(name: str | None, count: int, path: str) -> None:
    if not isinstance(name, str) or name not in TEXT_ARITIES:
        _fail(path, "unknown text operation")
    if count != TEXT_ARITIES[name]:
        _fail(path, "wrong text operation arity")
