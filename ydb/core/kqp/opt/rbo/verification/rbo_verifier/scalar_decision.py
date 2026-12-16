"""Sufficient tests for whether a filter must inspect a checked scalar.

If two present payloads give different WHERE decisions on the same probe,
skipping all reads cannot implement that filter. Candidate selection may
miss a distinction. Only evaluation of the full predicate can establish it.
"""

from dataclasses import dataclass
from datetime import date

from . import decimal, smt
from .ir import Column, Expr
from .scalar import Value, _wrap_integer
from .types import DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, UTC_TYPES, integer_bounds


def _integer_target(path, field, row, scalar):
    """Aim for equality at the first comparison, undoing simple arithmetic.

    The other operands must be independent of the checked field. Stay
    outside lambda bodies by taking only columns, literals or parameters.
    """
    def operand(expr, *, allow_utc=False):
        if expr.kind not in {"literal", "parameter", "column"} or expr.column == field.name:
            return None
        value = scalar.evaluate(expr, row.values)
        if value.type in INTEGER_TYPES or allow_utc and value.type in UTC_TYPES:
            return value.value
        return None

    for i, (test, index) in enumerate(path):
        if test.kind not in {"eq", "lt", "lte", "gt", "gte", "in"} or len(test.args) < 2:
            continue
        target = operand(test.args[1 if index == 0 else 0], allow_utc=True)
        if target is None:
            return None
        for step, port in reversed(path[:i]):
            if step.kind in {"cast_integral", "wrap_integral", "widen_integral", "int_to_utc"}:
                continue
            if step.kind not in {"add", "sub", "mul", "div"}:
                break
            other = operand(step.args[1 - port])
            if other is None:
                break
            if step.kind == "add":
                target = smt.sub(target, other)
            elif step.kind == "sub":
                target = smt.add(target, other) if port == 0 else smt.sub(other, target)
            elif step.kind == "mul" and other.operation == "int" and other.atom > 0:
                target = smt.div(target, other.atom)
            elif step.kind == "div" and port == 0:
                target = smt.mul(target, other)
            else:
                break
        return _wrap_integer(target, field.type)
    return None


def _comparison_literal(path):
    """Use one constant near the read. Do not copy expressions out of bindings."""
    for test, index in path:
        if test.kind in {"eq", "lt", "lte", "gt", "gte", "in"}:
            return next((arg for i, arg in enumerate(test.args) if i != index and arg.kind == "literal"), None)
    return None


def supports_decision(dtype):
    return (dtype == "Bool" or dtype in INTEGER_TYPES or dtype in UTC_TYPES
            or dtype in STRING_TYPES or decimal.is_type(dtype))


def _typed_candidates(dtype, path, scalar):
    """Small sets of present values in the checked field's own domain."""
    literal = _comparison_literal(path)
    number = literal.value if literal and literal.result_type in INTEGER_TYPES else None
    if dtype in STRING_TYPES:
        # Text is an interned byte sequence. Arbitrary integer codes need
        # not designate valid strings, especially for Utf8.
        yield scalar.script.string_atom("")
        if literal and literal.result_type in STRING_TYPES:
            yield scalar.script.string_atom(literal.value)
        if number is not None:
            for value in (number, number + 1, number - 1):
                yield scalar.script.string_atom(str(value))
        yield scalar.script.string_atom("1")
        return

    yield smt.ZERO
    if literal and literal.result_type == dtype:
        yield scalar.evaluate(literal, {}).value
    if dtype in UTC_TYPES:
        _, end = DATE_TIME_BOUNDS[dtype]
        # A proposed day for a text comparison is only a search hint.
        # The filter still runs the original formatter on this day.
        if dtype == "Date" and literal and literal.result_type in STRING_TYPES and len(literal.value) == 10:
            try:
                number = (date.fromisoformat(literal.value) - date(1970, 1, 1)).days
            except ValueError:
                pass
        if number is not None and 0 <= number < end:
            yield smt.int_value(number)
        yield smt.ONE
        yield smt.int_value(end - 1)
        return

    spec = decimal.parse_type(dtype)
    assert spec is not None
    limit = 10**spec.precision
    unit = 10**spec.scale
    if number is not None and abs(number * unit) < limit:
        yield smt.int_value(number * unit)
    yield smt.int_value(-min(unit, limit - 1))
    yield smt.int_value(limit - 1)


@dataclass(frozen=True)
class ScalarDecision:
    predicate: Expr
    field: Column
    gates: tuple[Expr, ...] | None
    path: tuple[tuple[Expr, int], ...]

    def changes(self, row, scalar):
        # Preserve NOT and substitute every occurrence simultaneously.
        # WHERE accepts TRUE and rejects both FALSE and NULL.
        def accepted(payload):
            probe = {**row.values, self.field.name: Value(self.field.type, smt.FALSE, payload)}
            return scalar.is_true(scalar.evaluate(self.predicate, probe))

        if self.field.type == "Bool":
            return smt.not_(smt.eq(accepted(smt.TRUE), accepted(smt.FALSE)))

        # No fresh free variable. Under a negated error obligation a
        # free witness could be chosen to avoid a necessary read.
        if self.field.type in INTEGER_TYPES:
            low, high = integer_bounds(self.field.type)
            target = _integer_target(self.path, self.field, row, scalar)
            candidates = (smt.ZERO, smt.ONE, target, smt.int_value(low), smt.int_value(high - 1))
        else:
            candidates = _typed_candidates(self.field.type, self.path, scalar)
        unique = iter(dict.fromkeys(candidates))
        baseline = accepted(next(unique))
        changes = []
        for value in unique:
            if value is None:
                continue
            different = smt.not_(smt.eq(accepted(value), baseline))
            if different == smt.TRUE:
                return smt.TRUE
            changes.append(different)
        return smt.or_(*changes)


ReadConditions = tuple[Expr, ...] | ScalarDecision
