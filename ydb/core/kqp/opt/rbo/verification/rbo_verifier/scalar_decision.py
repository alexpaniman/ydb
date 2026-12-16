"""Sufficient tests for whether a filter must inspect a checked scalar.

If two present payloads give different WHERE decisions on the same probe,
skipping all reads cannot implement that filter. Candidate selection may
miss a distinction. Only evaluation of the full predicate can establish it.
"""

from dataclasses import dataclass

from . import smt
from .ir import Column, Expr
from .scalar import Value, _wrap_integer
from .types import integer_bounds


def _integer_target(path, field, row, scalar):
    """Aim for equality at the first comparison, undoing simple arithmetic.

    The other operands must be independent of the checked field. Stay
    outside lambda bodies by taking only columns, literals or parameters.
    """
    def operand(expr):
        if expr.kind not in {"literal", "parameter", "column"} or expr.column == field.name:
            return None
        value = scalar.evaluate(expr, row.values)
        return value.value if integer_bounds(value.type) else None

    for i, (test, index) in enumerate(path):
        if test.kind not in {"eq", "lt", "lte", "gt", "gte", "in"} or len(test.args) < 2:
            continue
        target = operand(test.args[1 if index == 0 else 0])
        if target is None:
            return None
        for step, port in reversed(path[:i]):
            if step.kind in {"cast_integral", "wrap_integral", "widen_integral"}:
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

        low, high = integer_bounds(self.field.type)
        target = _integer_target(self.path, self.field, row, scalar)
        # No fresh free variable. Under a negated error obligation a
        # free witness could be chosen to avoid a necessary read.
        candidates = (smt.ONE, target, smt.int_value(low), smt.int_value(high - 1))
        baseline = accepted(smt.ZERO)
        changes = []
        for value in dict.fromkeys(candidates):
            if value is None or value == smt.ZERO:
                continue
            different = smt.not_(smt.eq(accepted(value), baseline))
            if different == smt.TRUE:
                return smt.TRUE
            changes.append(different)
        return smt.or_(*changes)


ReadConditions = tuple[Expr, ...] | ScalarDecision
