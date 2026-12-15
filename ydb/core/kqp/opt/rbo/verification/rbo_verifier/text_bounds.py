"""Byte limits for logical string expressions at one evaluation site.

Storage and the identities of Size computations are global to a signature.
A filter constrains only the rows reaching a particular consumer. Keep
each alternative of an OR separate, even when it limits a sum of sizes.
"""

from collections import Counter
from dataclasses import dataclass

from .ir import Expr
from .types import (
    ASCII_CASE, INTEGER_TYPES, MAX_FORMATTED_INTEGER_BYTES, STRING_TYPES, UNICODE_TEXT, UTC_FORMAT_BYTES, integer_bounds,
)


_MAX_BYTES = 2**32 - 1


@dataclass(frozen=True)
class _SizeSum:
    """An exact nonnegative sum when the integer expression is present."""
    fields: Counter[int]
    constant: int
    maximum: int


def _empty_default(expr):
    return (expr.kind == "if_present" and len(expr.args) == 3 and expr.args[1] == Expr("bound", depth=0)
            and expr.args[2].kind == "literal" and expr.args[2].result_type in STRING_TYPES
            and expr.args[2].value == "")


class TextBounds:
    def __init__(self):
        self.stored: dict[int, int] = {}
        self.sources: dict[int, int] = {}
        self.sizes: dict[int, _SizeSum] = {}

    def record(self, key, expr, args, literals):
        """Record byte-preserving aliases and arithmetic that cannot wrap."""
        if expr.kind == "utf8_bytes" or _empty_default(expr):
            # For byte accounting a missing field contributes zero bytes.
            self.sources[key] = self.sources.get(args[0], args[0])
        elif expr.kind == "text_call" and expr.fingerprint == "Size":
            field = self.sources.get(args[0], args[0])
            self.sizes[key] = _SizeSum(Counter({field: 1}), 0, self.stored.get(field, _MAX_BYTES))
        elif expr.kind == "widen_integral" and args[0] in self.sizes:
            self.sizes[key] = self.sizes[args[0]]
        elif expr.kind == "add" and expr.result_type in INTEGER_TYPES and any(a in self.sizes for a in args):
            fields = Counter()
            constant = maximum = 0
            for arg in args:
                if arg in self.sizes:
                    part = self.sizes[arg]
                    fields.update(part.fields)
                    constant += part.constant
                    maximum += part.maximum
                else:
                    literal = literals.get(arg)
                    if literal is None or literal.result_type not in INTEGER_TYPES or literal.value < 0:
                        return
                    constant += literal.value
                    maximum += literal.value
            # A later widening cannot recover the carry of an earlier add.
            if maximum < integer_bounds(expr.result_type)[1]:
                self.sizes[key] = _SizeSum(fields, constant, maximum)

    def _filtered(self, predicates, counts, conditions):
        # Integer keys limit a single field. Tuples of (field, multiplicity)
        # pairs also retain the joint budget, e.g. len(x) + len(y) <= n.
        limits = dict.fromkeys(counts.null_fields(predicates), 0)
        for size, (_, high) in counts.filtered_intervals(predicates).items():
            total = self.sizes.get(size)
            if total is None:
                continue
            available = max(0, high - 1 - total.constant)
            for field, copies in total.fields.items():
                limits[field] = min(limits.get(field, _MAX_BYTES), available // copies)
            if len(total.fields) > 1:
                terms = tuple(sorted(total.fields.items()))
                limits[terms] = min(limits.get(terms, available), available)
        for predicate in conditions.equalities.keys() & predicates:
            a, b = conditions.equalities[predicate]
            for field, literal in ((a, b), (b, a)):
                value = conditions.literals.get(literal)
                if (value is not None and value.result_type in STRING_TYPES
                        and conditions.equality_types.get(field) in STRING_TYPES):
                    size = len(value.value.encode("utf-8"))
                    limits[field] = min(limits.get(field, size), size)
        return limits

    def contexts(self, predicates, counts, conditions):
        # A true disjunction guarantees one of its arms. Keep each arm's
        # constraints together when two different operands can be shortened.
        # Dropping a disjunction beyond the budget only weakens the bound.
        cases = [self._filtered(predicates, counts, conditions)]
        for predicate in conditions.disjunctions.keys() & predicates:
            alternatives = conditions.disjunctions[predicate]
            if len(cases) * len(alternatives) > 8:
                continue
            bounds = [self._filtered(part, counts, conditions) for part in alternatives]
            if all(bounds):
                cases = [{**common, **{k: min(common.get(k, v), v) for k, v in arm.items()}}
                         for common in cases for arm in bounds]
        return tuple(((), case) for case in cases)

    def _field_bound(self, field, limits):
        source = self.sources.get(field, field)
        return min(self.stored.get(source, _MAX_BYTES), limits.get(source, _MAX_BYTES),
                   limits.get(field, _MAX_BYTES))

    def bound(self, expr, columns, bindings, limits):
        if expr.kind == "bound" and expr.depth < len(bindings):
            return bindings[expr.depth]
        if expr.kind == "column":
            return self._field_bound(columns[expr.column], limits)
        if expr.kind == "literal" and expr.result_type in STRING_TYPES:
            return len(expr.value.encode("utf-8"))
        if expr.result_type in STRING_TYPES:
            if expr.kind == "null":
                return 0
            if expr.kind == "text_call" and expr.fingerprint == "FormatInteger":
                return MAX_FORMATTED_INTEGER_BYTES
            if expr.kind == "text_call" and expr.fingerprint in UTC_FORMAT_BYTES:
                return UTC_FORMAT_BYTES[expr.fingerprint]
            if expr.kind == "utf8_bytes" or (expr.kind == "text_call" and expr.fingerprint in (*ASCII_CASE, *UNICODE_TEXT)):
                return self.bound(expr.args[0], columns, bindings, limits)
            if expr.kind == "text_call" and expr.fingerprint == "Substring":
                source, _, count = expr.args
                bound = self.bound(source, columns, bindings, limits)
                return min(bound, count.value) if count.kind == "literal" else bound
            if expr.kind == "if":
                return max(self.bound(a, columns, bindings, limits) for a in expr.args[1:])
            if expr.kind == "if_present":
                optional, present, missing = expr.args
                known = (self.bound(optional, columns, bindings, limits), *bindings)
                return max(self.bound(present, columns, known, limits), self.bound(missing, columns, bindings, limits))
            if expr.kind == "text_call" and expr.fingerprint == "Concat":
                # Each child is checked independently by scalar(). A successful
                # result also obeys the native ui32 string representation.
                return min(_MAX_BYTES, sum(self.bound(a, columns, bindings, limits) for a in expr.args))
        return _MAX_BYTES

    def concat_fits(self, expr, columns, bindings, limits):
        """Bound the sum of operand widths. The caller also checks each child."""
        if sum(self.bound(a, columns, bindings, limits) for a in expr.args) <= _MAX_BYTES:
            return True
        budgets = [key for key in limits if isinstance(key, tuple)]
        if not budgets:
            return False

        fields = Counter()
        fixed = 0
        pending = list(expr.args)
        while pending:
            arg = pending.pop()
            if arg.kind == "text_call" and arg.fingerprint == "Concat":
                pending.extend(arg.args)
            elif arg.kind == "utf8_bytes" or _empty_default(arg):
                pending.append(arg.args[0])
            elif arg.kind == "column":
                field = columns[arg.column]
                fields[self.sources.get(field, field)] += 1
            else:
                fixed += self.bound(arg, columns, bindings, limits)

        # A partial sum of nonnegative lengths fits the same budget.
        # Charge all unmatched occurrences separately, including repeats.
        for terms in budgets:
            uncovered = fields - Counter(dict(terms))
            extra = sum(n * self._field_bound(f, limits) for f, n in uncovered.items())
            if fixed + limits[terms] + extra <= _MAX_BYTES:
                return True
        return False
