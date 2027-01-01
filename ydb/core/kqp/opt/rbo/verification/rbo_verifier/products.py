"""Derived YQL tuples, records and the inner value of a nested Optional.

The payload is one mathematical integer. Each component occupies a digit
whose base is its domain size, plus one if the field is nullable. Zero
then denotes a missing field. The independent outer NULL bit belongs to
the whole value. No assumption about the runtime byte layout is needed.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
import re

from . import smt
from .integer import INTEGER_TYPES, integer_bounds


MAX_FIELDS = 32
_FIELD = re.compile(r"'([a-zA-Z_][a-zA-Z_0-9]*)':(.+)")


@dataclass(frozen=True, slots=True)
class Field:
    name: str | None
    type: str
    nullable: bool

    @property
    def bounds(self):
        return (0, 2) if self.type == "Bool" else integer_bounds(self.type)

    @property
    def radix(self):
        low, high = self.bounds
        return high - low + int(self.nullable)


@lru_cache(maxsize=256)
def parse_type(name: str) -> tuple[Field, ...] | None:
    """Canonical flat types only. Field names, order and NULL bits are part of the type."""
    if not isinstance(name, str):
        return None
    kind, opening, body = name.partition("<")
    if kind not in {"Tuple", "Struct", "Optional"} or not opening or not body.endswith(">"):
        return None
    items = body[:-1].split(",", MAX_FIELDS)
    if len(items) > MAX_FIELDS or kind == "Optional" and len(items) != 1:
        return None
    fields = []
    seen = set()
    for item in items:
        label = None
        if kind == "Struct":
            match = _FIELD.fullmatch(item)
            if not match or match[1] in seen:
                return None
            label, item = match.groups()
            seen.add(label)
        if kind == "Optional":
            nullable = True
        else:
            nullable = item.endswith("?")
            item = item.removesuffix("?")
        if item not in INTEGER_TYPES and item != "Bool":
            return None
        fields.append(Field(label, item, nullable))
    return tuple(fields)


def has_nullable_field(name: str) -> bool:
    return any(f.nullable for f in parse_type(name) or ())


def encode(fields, values) -> smt.Term:
    """Every valid digit is in [0, radix). SOME selects the entire code."""
    code = smt.ZERO
    for field, cell in zip(fields, values, strict=True):
        assert cell.type == field.type
        value = smt.ite(cell.value, smt.ONE, smt.ZERO) if field.type == "Bool" else cell.value
        low, _ = field.bounds
        digit = smt.sub(value, smt.int_value(low - int(field.nullable)))
        if field.nullable:
            digit = smt.ite(cell.is_null, smt.ZERO, digit)
        code = smt.add(smt.mul(code, smt.int_value(field.radix)), digit)
    return code


def equality(fields, lhs: smt.Term, rhs: smt.Term) -> tuple[smt.Term, smt.Term]:
    """SQL equality of present products. A definite mismatch dominates an unknown field."""
    if not any(f.nullable for f in fields):
        return smt.FALSE, smt.eq(lhs, rhs)
    missing, differences = [], []
    for field in reversed(fields):
        a, b = smt.mod(lhs, field.radix), smt.mod(rhs, field.radix)
        unknown = smt.or_(smt.eq(a, smt.ZERO), smt.eq(b, smt.ZERO)) if field.nullable else smt.FALSE
        missing.append(unknown)
        differences.append(smt.and_(smt.not_(unknown), smt.not_(smt.eq(a, b))))
        lhs, rhs = smt.div(lhs, field.radix), smt.div(rhs, field.radix)
    possible = smt.not_(smt.or_(*differences))
    return smt.and_(possible, smt.or_(*missing)), possible
