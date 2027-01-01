"""The eight fixed-width YQL integers and their operation-specific promotions.

The mathematical integer used by SMT is unbounded. Every source slot
has an inclusive lower bound and exclusive upper bound. Ordinary comparison,
common-type conversion, bit operators and arithmetic use different rules.
"""

from types import MappingProxyType


_WIDTHS = MappingProxyType({
    f"{prefix}{bits}": bits for prefix in ("Int", "Uint") for bits in (8, 16, 32, 64)
})
INTEGER_TYPES = frozenset(_WIDTHS)
_BOUNDS = MappingProxyType({
    name: (0, 1 << bits) if name.startswith("Uint") else (-(1 << (bits - 1)), 1 << (bits - 1))
    for name, bits in _WIDTHS.items()
})


def integer_width(scalar_type: str) -> int | None:
    return _WIDTHS.get(scalar_type)


def integer_bounds(scalar_type: str) -> tuple[int, int] | None:
    return _BOUNDS.get(scalar_type)


def integer_cast_is_complete(source: str, target: str) -> bool:
    """Every present source value fits the target, independent of NULLs."""
    low, high = _BOUNDS[source]
    target_low, target_high = _BOUNDS[target]
    return target_low <= low and high <= target_high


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
