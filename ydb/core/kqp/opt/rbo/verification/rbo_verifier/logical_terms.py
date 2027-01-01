"""Structural terms for logical equality, independent of explicit row allocation.

A term is an integer handle to a complete structural key. Equality is exact
within the shared interning table. Deriving facts about terms is local to one
signature. Missing bounds or unreviewed operations must decline the proof.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cache
from math import prod
from types import MappingProxyType
from typing import NamedTuple

from . import decimal, smt
from .aggregate_stability import power_of_two_divisor
from .integral_average import rounded_integer
from .effects import STRUCTURAL_TERMS, TOTAL_TEXT_TERMS, decimal_excludes_nan
from .ir import Expr, WINDOW_PARTITION_KINDS, _conjuncts, _disjuncts
from .predicate_facts import PredicateFacts, integer_comparison_interval, integer_cut
from .row_cardinality import RowCardinality
from .scalar import Encoder, decimal_additive_finite_abs_bound, decimal_integral_arithmetic_finite_abs_bound
from .text_bounds import TextBounds
from .types import (
    DATE_TIME_BOUNDS, INTEGER_TYPES, MAX_STORED_TEXT_BYTES, REFLEXIVE_TYPES, STRING_TYPES, UNICODE_CASE, VOID, integer_bounds,
)


class OutsideAlgebra(Exception):
    """Insufficient evidence for a structural signature. Try another proof method."""


TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
VOID_LITERAL = Expr("void", result_type=VOID, nullable=False)
FALSE = replace(TRUE, value=False)


@dataclass(frozen=True)
class LogicalRows:
    """One occurrence of each factor satisfying all predicates.

    Term IDs are local to a comparison. The size estimate and exactly_one
    certify further rewrites. They are never compared as result data.
    """

    factors: frozenset[int]
    predicates: frozenset[int]
    columns: dict[str, int]
    max_rows: int
    order: tuple | None = None
    limit: tuple | None = None
    exactly_one: bool = False

    def bag(self):
        if self.order is not None or self.limit is not None:
            raise OutsideAlgebra
        return self.factors, self.predicates


class ResultSignature(NamedTuple):
    """Equality requires all six parts, including error sites and the final slice."""

    factors: frozenset[int]
    predicates: frozenset[int]
    output: tuple[int, ...]
    scalar_errors: frozenset[int]
    order: tuple | None
    limit: tuple | None

    @property
    def observation(self) -> str:
        return "sequence" if self.order is not None else "bag"


UNFILTERED_TEXT = (((), MappingProxyType({})),)


class LogicalTerms:
    """Give scalar expressions identities and collect their proven properties.

    Each signature gets fresh facts, including each correlated body. Only
    the interning function crosses that boundary. Interning the same term
    shares its identity without transferring facts about a different input.
    """

    def __init__(self, intern, before_evaluation: bool, schemas):
        self.intern = intern
        self.before_evaluation = before_evaluation
        self.schemas = schemas
        self.literal_encoder = Encoder(smt.Script())
        self.conditions = PredicateFacts()
        self.counts = RowCardinality(self.conditions, before_evaluation)
        self.text = TextBounds()

        # Distinguish a finite-value magnitude from an always-finite value.
        # Totals are additionally scoped to the owning relation factor.
        self.finite_bounds: dict[int, int] = {}
        self.finite_totals: dict[tuple[int, int], int] = {}
        self.absolute_decimals: set[int] = set()
        self.finite_decimals: set[int] = set()
        # These can include either infinity. Never use them for SUM bounds.
        self.decimals_without_nan: set[int] = set()
        self.sum_bound_terms: dict[int, tuple[int, ...]] = {}

        # Exact integer facts used in reduction order and rounding checks.
        self.integer_widenings: dict[int, int] = {}
        self.integral_magnitudes: dict[int, int] = {}
        self.stored_integer_intervals: dict[int, tuple[int, int]] = {}
        self.integral_divisors: dict[int, int] = {}
        self.converted_constants: dict[int, int] = {}
        self.predicate_divisors: dict[int, tuple[int, int]] = {}
        self.group_key_choices: dict[int, set[int]] = {}
        self.packed_sources: dict[int, tuple[str, int]] = {}

        # Exact presence tests for marked lookups and counted prefixes.
        self.markers: dict[int, int] = {}
        self.count_presence: dict[int, int] = {}
        self.empty_count_tests: dict[int, int] = {}

    def integer_choices(self, field, predicates):
        choices = self.group_key_choices.get(field)
        for predicate in self.conditions.disjunctions.keys() & predicates:
            arms = self.conditions.disjunctions[predicate]
            if len(arms) > 128:
                continue
            values = set()
            for arm in arms:
                if len(arm) != 1:
                    break
                interval = self.conditions.integer_ranges.get(next(iter(arm)))
                if interval is None or interval[0] != field or interval[2] != interval[1] + 1:
                    break
                values.add(interval[1])
            else:
                choices = values if choices is None else choices & values
        return choices

    def finite_bound(self, source, node_id, name):
        if self.schemas is None:
            return None
        kind = decimal.parse_type(self.schemas[node_id][name].type)
        if kind is None:
            return None
        return self.finite_bounds.get(source.columns[name], 10**kind.precision - 1)

    def one_sided_sum(self, value, predicates, keys):
        # A group constant has just one sign. Abs also permits NaN, which
        # absorbs every addition. Once all other terms have the same sign,
        # overflow can only saturate in that direction, in any merge tree.
        if value in keys or value in self.conditions.literals or value in self.absolute_decimals:
            return True
        for predicate in predicates:
            if predicate not in self.conditions.comparisons:
                continue
            op, (left, right) = self.conditions.comparisons[predicate]
            if op.null_safe or value not in (left, right):
                continue
            other = self.conditions.literals.get(right if left == value else left)
            if other is None or not isinstance(other.value, decimal.Literal) or other.value.kind != decimal.FINITE:
                continue
            lower = op.kind in {"gt", "gte"} if left == value else op.kind in {"lt", "lte"}
            upper = op.kind in {"lt", "lte"} if left == value else op.kind in {"gt", "gte"}
            if op.kind == "eq" or (lower and other.value.scaled >= 0) or (upper and other.value.scaled <= 0):
                return True
        return False

    def finite_sum_bound(self, source, node_id, name):
        bound = self.finite_bound(source, node_id, name)
        if bound is None:
            return None

        @cache
        def total(value, magnitude):
            upper = source.max_rows * magnitude
            for factor in source.factors:
                amount = self.finite_totals.get((factor, value))
                if amount is not None:
                    # In a product each occurrence can repeat at most once
                    # per tuple of rows from the other factors.
                    copies = prod(self.counts.factor_bounds.get(f, source.max_rows) for f in source.factors if f != factor)
                    if self.before_evaluation and copies > 1 and len(source.factors) > 1 and source.predicates:
                        # Fix the contributing row. Joins to unique keys
                        # still supply at most one copy through each lookup.
                        copies = min(copies, self.counts.joined_row_bound(source, fixed_factor=factor))
                    upper = min(upper, amount * copies)
            if value in self.sum_bound_terms:
                upper = min(upper, sum(total(v, self.finite_bounds[v]) for v in self.sum_bound_terms[value]))
            return upper

        return total(source.columns[name], bound)

    def comparison_pair(self, args):
        # The type checker admits widening only if the entire integer domain
        # and NULL bit survive. Integer comparisons use mathematical values.
        # Keep the cast for arithmetic, routing, grouping and observed values.
        if self.integer_widenings and all(self.conditions.equality_types.get(a) in INTEGER_TYPES for a in args):
            return tuple(self.integer_widenings.get(a, a) for a in args)
        return args

    def call(self, expr, args, input_schema=None):
        if expr.kind == "eq" and self.packed_sources and all(a in self.packed_sources for a in args):
            # StablePickle records presence. Equal bytes recover equal
            # arguments (including two NULLs) within one exact source type.
            (left, x), (right, y) = (self.packed_sources[a] for a in args)
            if left == right:
                expr, args = Expr("eq", null_safe=True), (x, y)
        if self.before_evaluation and expr.kind in {"eq", "lt", "lte", "gt", "gte"}:
            args = self.comparison_pair(args)
        if expr.kind == "not" and args[0] in self.empty_count_tests:
            return self.empty_count_tests[args[0]]
        if self.count_presence and expr.kind in {"eq", "gt", "lt"} and not expr.null_safe:
            value, zero = args if args[0] in self.count_presence else args[::-1]
            literal = self.conditions.literals.get(zero)
            if value in self.count_presence and literal and literal.result_type in INTEGER_TYPES and literal.value == 0:
                present = self.count_presence[value]
                if expr.kind == "eq":
                    empty = self.call(Expr("not"), (present,))
                    self.empty_count_tests[empty] = present
                    return empty
                if expr.kind == ("gt" if value == args[0] else "lt"):
                    return present
        if self.before_evaluation and expr.kind in {"eq", "lt", "lte", "gt", "gte"} and not expr.null_safe:
            left, right = args
            if left in self.conditions.literals and right not in self.conditions.literals:
                reverse = {"eq": "eq", "lt": "gt", "lte": "gte", "gt": "lt", "gte": "lte"}
                if (self.conditions.literals[left].result_type in INTEGER_TYPES
                        and self.conditions.equality_types.get(right) in INTEGER_TYPES):
                    expr, args = replace(expr, kind=reverse[expr.kind]), (right, left)
            field, literal = args
            key_type = self.conditions.equality_types.get(field)
            value = self.conditions.literals.get(literal)
            if (field not in self.conditions.literals and key_type in INTEGER_TYPES and value is not None
                    and value.result_type in INTEGER_TYPES and value.result_type != key_type):
                low, end = integer_bounds(key_type)
                if low <= value.value < end:
                    # Ordinary integer comparisons use mathematical values.
                    # A physical key range may carry the literal at key width.
                    args = field, self.call(replace(value, result_type=key_type), ())
                elif field in self.counts.required_values:
                    # A nullable key can still return UNKNOWN in a scalar
                    # observation. Fold only when it is known present.
                    matches = expr.kind in {"lt", "lte"} if value.value >= end else expr.kind in {"gt", "gte"}
                    return self.call(TRUE if matches else FALSE, ())
        if expr.kind == "eq":
            args = tuple(sorted(args))
        # Utf8 -> String forwards the bytes and the NULL flag. The
        # validator checks the static nullability against the source, but
        # lifting a value to Optional before or after this operation gives
        # the same result. Keep the operation and its actual argument.
        head = replace(expr, args=())
        if expr.kind == "utf8_bytes":
            head = replace(head, nullable=True)
        key = self.intern(("call", head, args))
        if self.before_evaluation and expr.kind == "widen_integral":
            self.integer_widenings[key] = self.integer_widenings.get(args[0], args[0])
        if self.before_evaluation and expr.kind == "stable_pickle" and expr.source_type not in STRING_TYPES:
            # Keep visible bytes and routing unchanged. A padded projection
            # has a fresh term and cannot inherit this inverse.
            self.packed_sources[key] = expr.source_type, args[0]
        self.conditions.record_test(key, expr, args)
        if expr.kind in {"add", "sub", "mul"} and expr.result_type in INTEGER_TYPES:
            left, right = (self.integral_divisors.get(a, 1) for a in args)
            # Wrapping to the result width preserves these factors of two.
            divisor = min(left * right, 1 << 64) if expr.kind == "mul" else min(left, right)
            if divisor > 1:
                self.integral_divisors[key] = divisor
        if expr.kind in {"add", "sub"} and expr.result_type in INTEGER_TYPES:
            for source, constant in (args, args[::-1]):
                if constant in self.conditions.literals and self.conditions.literals[constant].result_type in INTEGER_TYPES:
                    # Including overflow and NULL, a deterministic image of one
                    # column cannot contain more distinct values than its input.
                    self.counts.integer_images[key] = self.counts.integer_images.get(source, source)
        if self.before_evaluation and expr.kind in {"utf8_bytes", "if_present", "text_call", "widen_integral", "add"}:
            self.text.record(key, expr, args, self.conditions.literals)
        if expr.kind == "text_call" and expr.fingerprint == "Size":
            field = self.text.sources.get(args[0], args[0])
            if field in self.text.stored:
                self.integral_magnitudes[key] = self.text.stored[field]
        if expr.kind in {"eq", "lt", "lte", "gt", "gte"}:
            self.conditions.comparisons[key] = (expr, args)
            if all(self.conditions.equality_types.get(a) in INTEGER_TYPES
                   and (a in self.counts.required_values or a in self.conditions.literals) for a in args):
                self.counts.required_values.add(key)
            if self.before_evaluation and expr.kind != "eq":
                for field, literal, reverse in ((*args, False), (*args[::-1], True)):
                    if (field not in self.conditions.literals and self.conditions.equality_types.get(field) in INTEGER_TYPES
                            and literal in self.conditions.literals
                            and self.conditions.literals[literal].result_type in INTEGER_TYPES):
                        low, high = integer_comparison_interval(
                            self.conditions.equality_types[field], expr.kind, self.conditions.literals[literal].value,
                            reverse=reverse)
                        self.conditions.integer_ranges[key] = field, low, high
        if expr.result_type in REFLEXIVE_TYPES:
            self.conditions.equality_types[key] = expr.result_type
        kind = decimal.parse_type(expr.result_type) if expr.result_type is not None else None
        if kind is not None:
            if decimal_excludes_nan(expr):
                self.decimals_without_nan.add(key)
            if expr.kind == "decimal_abs":
                self.absolute_decimals.add(key)
                # Taking the absolute value preserves each finite magnitude
                # and the sum of those magnitudes over the same occurrences.
                if args[0] in self.finite_bounds:
                    self.finite_bounds[key] = self.finite_bounds[args[0]]
                    self.sum_bound_terms[key] = args
                if args[0] in self.finite_decimals:
                    self.finite_decimals.add(key)
            elif expr.kind == "literal":
                self.finite_bounds[key] = abs(expr.value.scaled) if expr.value.kind == decimal.FINITE else 0
                if expr.value.kind == decimal.FINITE:
                    self.finite_decimals.add(key)
            elif expr.kind == "null":
                self.finite_bounds[key] = 0
                self.finite_decimals.add(key)
            elif expr.kind in {"add", "sub"} and all(a in self.finite_bounds for a in args):
                self.sum_bound_terms[key] = args
                left, right = (self.finite_bounds[a] for a in args)
                self.finite_bounds[key] = decimal_additive_finite_abs_bound(left, right, expr.result_type)
                # The clipped bound above applies only to finite results.
                # Use the unclipped sum to exclude overflow to infinity.
                if left + right < 10**kind.precision and all(a in self.finite_decimals for a in args):
                    self.finite_decimals.add(key)
            elif expr.kind == "rem":
                divisor = self.conditions.literals.get(args[1])
                literal = divisor.value if divisor is not None and divisor.result_type in INTEGER_TYPES else None
                self.finite_bounds[key] = decimal.remainder_bound(
                    expr.result_type, self.finite_bounds.get(args[0]), self.finite_bounds.get(args[1]), literal)
                if args[0] in self.finite_bounds:
                    self.sum_bound_terms[key] = (args[0],)
            elif expr.kind in {"mul", "div"}:
                right = expr.args[1]
                right_type = input_schema[right.column].type if input_schema is not None and right.kind == "column" else right.result_type
                if (expr.kind == "mul" and right_type == expr.result_type
                        and all(a in self.finite_decimals and a in self.finite_bounds for a in args)):
                    # DecimalMul rounds to nearest, ties to even. Rounding
                    # the absolute product up is a conservative upper bound.
                    scale = 10**kind.scale
                    product = self.finite_bounds[args[0]] * self.finite_bounds[args[1]]
                    maximum = (product + scale - 1) // scale
                    if maximum < 10**kind.precision:
                        self.finite_bounds[key] = maximum
                        self.finite_decimals.add(key)
                bound = decimal_integral_arithmetic_finite_abs_bound(
                    expr.kind, self.finite_bounds.get(args[0]), right_type, expr.result_type)
                if bound is not None:
                    self.finite_bounds[key] = bound
                    if expr.kind == "div":
                        self.sum_bound_terms[key] = (args[0],)
            elif expr.kind in {"if", "if_present"}:
                present = args[0] if expr.kind == "if_present" and expr.args[1] == Expr("bound", depth=0) else args[1]
                if present in self.finite_bounds and args[2] in self.finite_bounds:
                    self.finite_bounds[key] = max(self.finite_bounds[present], self.finite_bounds[args[2]])
                    # Selecting a finite value or zero cannot increase the
                    # sum of absolute contributions from that value.
                    if self.finite_bounds[args[2]] == 0:
                        self.sum_bound_terms[key] = (present,)
                    elif self.finite_bounds[present] == 0:
                        self.sum_bound_terms[key] = (args[2],)
        if expr.kind == "literal":
            self.conditions.literals[key] = expr
            if expr.result_type in INTEGER_TYPES:
                self.integral_magnitudes[key] = abs(expr.value)
                self.integral_divisors[key] = power_of_two_divisor(expr.value)
                self.converted_constants[key] = rounded_integer(expr.value)
        elif expr.kind == "eq" and expr.null_safe:
            self.counts.null_safe_equalities[key] = args
        elif expr.kind == "eq":
            self.conditions.equalities[key] = args
            if self.before_evaluation:
                for field, literal in (args, args[::-1]):
                    if literal not in self.conditions.literals:
                        continue
                    kind = self.conditions.equality_types.get(field)
                    literal_type = self.conditions.literals[literal].result_type
                    if (kind in INTEGER_TYPES and literal_type in INTEGER_TYPES
                            or kind in REFLEXIVE_TYPES and literal_type == kind):
                        self.counts.finite_key_domains[key] = (field, 1)
                        if kind in INTEGER_TYPES and field not in self.conditions.literals:
                            value = self.conditions.literals[literal].value
                            self.conditions.integer_ranges[key] = field, value, value + 1
                            self.predicate_divisors[key] = field, power_of_two_divisor(value)
        return key

    def scalar(self, expr, columns, project_window=None, input_schema=None, contexts=UNFILTERED_TEXT):
        if project_window is not None and expr.kind in WINDOW_PARTITION_KINDS | {"window_rank"}:
            return project_window(expr)
        if expr.kind == "column":
            return columns[expr.column]
        if self.before_evaluation:
            expr = integer_cut(expr)
        pure_text = expr.kind == "text_call" and expr.fingerprint in TOTAL_TEXT_TERMS
        if expr.kind == "text_call" and expr.fingerprint in UNICODE_CASE:
            # A stored string is at most 2**31-1 bytes. Changing the case of a valid
            # Utf8 input can at most double its byte length.
            arg, = expr.args
            pure_text = not self.before_evaluation or all(self.text.bound(arg, columns, env, limits) <= MAX_STORED_TEXT_BYTES
                                                          for env, limits in contexts)
        if expr.kind == "text_call" and expr.fingerprint == "Concat":
            # Before evaluation, every admitted result must fit the native ui32 length.
            pure_text = not self.before_evaluation or all(self.text.concat_fits(expr, columns, env, limits)
                                                          for env, limits in contexts)
        # Validated opaque calls use one deterministic function per typed
        # fingerprint. The call signature retains all operands and their scope.
        if expr.kind not in STRUCTURAL_TERMS and not pure_text and expr.kind != "opaque":
            raise OutsideAlgebra
        if expr.kind == "if_present":
            optional, present, missing = expr.args
            known = tuple(((self.text.bound(optional, columns, env, limits), *env), limits) for env, limits in contexts)
            args = (self.scalar(optional, columns, project_window, input_schema, contexts),
                    self.scalar(present, columns, project_window, input_schema, known),
                    self.scalar(missing, columns, project_window, input_schema, contexts))
        else:
            args = tuple(self.scalar(arg, columns, project_window, input_schema, contexts) for arg in expr.args)
        if expr.kind == "eq":
            # Only after checking both argument trees for admissible evaluation.
            # A total, required pure call is reflexive on these exact types.
            # Nullable results can be UNKNOWN and NaN need not equal itself.
            left, right = expr.args
            if (left.kind == right.kind == "column" and args[0] == args[1]
                    and args[0] in self.counts.required_values
                    and self.conditions.equality_types.get(args[0]) in REFLEXIVE_TYPES):
                return self.call(TRUE, ())
            if (left.kind == "opaque" and left == right and args[0] == args[1] and left.nullable is False
                    and left.result_type in REFLEXIVE_TYPES):
                return self.call(TRUE, ())
        if expr.kind == "exists" and args[0] in self.markers:
            return self.markers[args[0]]
        if (expr.kind == "if_present" and args[0] in self.markers
                and expr.args[1] == Expr("bound", depth=0) and expr.args[2] == FALSE):
            return self.markers[args[0]]
        if expr.kind == "if_present" and args[0] in self.counts.required_values and expr.args[1] == Expr("bound", depth=0):
            return args[0]
        if expr.kind == "exists" and args[0] in self.counts.required_values:
            return self.call(TRUE, ())
        if (expr.kind in {"add", "sub", "mul", "div", "rem", "widen_integral", "wrap_integral",
                          "cast_integral", "cast_decimal"}
                and (expr.result_type in INTEGER_TYPES or expr.result_type in DATE_TIME_BOUNDS
                     or (expr.result_type is not None and decimal.is_type(expr.result_type)))
                and all(a in self.conditions.literals for a in args)):
            value = self.literal_encoder.evaluate(replace(expr, args=tuple(self.conditions.literals[a] for a in args)), {})
            if value.is_null == smt.FALSE and value.value.operation == "int":
                literal = value.value.atom
                kind = decimal.parse_type(expr.result_type)
                if kind is not None:
                    if abs(literal) >= 10**kind.precision:
                        return self.call(expr, args)
                    literal = decimal.Literal(decimal.FINITE, literal)
                return self.call(Expr("literal", value=literal, result_type=expr.result_type, nullable=False), ())
        if expr.kind == "if" and self.conditions.literals.get(args[0]) == TRUE:
            return args[1]
        return self.call(expr, args, input_schema)

    def presence_test(self, field):
        """Canonical positive IS NOT NULL condition on a column.

        For reflexive slot types, Exists(x) and x = x keep exactly the same
        rows. In a projection or under NOT, FALSE and UNKNOWN can be
        distinguished. A present Decimal NaN does not equal itself.
        """
        if self.conditions.equality_types.get(field) in REFLEXIVE_TYPES:
            return self.call(Expr("eq"), (field, field))
        return self.call(Expr("exists"), (field,))

    def _disjunction(self, terms):
        union = self.intern(("any condition", terms))
        self.conditions.disjunctions[union] = terms
        return union

    def conjuncts(self, expr, columns, positive=True):
        # A filter observes SQL TRUE. In negative positions it needs SQL FALSE,
        # which still excludes UNKNOWN. A Boolean default can be elided only
        # when that default would fail the observation at this position.
        if expr.kind == "not":
            return self.conjuncts(expr.args[0], columns, not positive)
        # A checked cast preserves membership in a list of integers within
        # its target range at positive filter polarity. Missing and
        # out-of-range operands both fail the guarded predicate.
        if positive and expr.kind == "if" and expr.args[0].kind == "exists" and expr.args[2] == FALSE:
            original, = expr.args[0].args
            guarded = expr.args[1]
            if guarded.kind == "if_present" and guarded.args[2] == FALSE:
                optional, test, _ = guarded.args
                if (test.kind == "in" and test.args[0] == Expr("bound", depth=0)
                        and all(x.kind == "literal" for x in test.args[1:])
                        and (optional == original or (
                            optional.kind == "cast_integral" and optional.args == (original,)
                            and all(x.result_type == optional.result_type for x in test.args[1:])))):
                    expr = replace(test, args=(original, *test.args[1:]))
        if expr.kind == "in":
            lookup, *items = expr.args
            folded = [self.conditions.literals.get(self.scalar(item, columns)) for item in items]
            if all(x is not None and x.result_type in INTEGER_TYPES | {"String", "Utf8"} for x in folded):
                expr = Expr("or", args=tuple(Expr("eq", args=(lookup, item)) for item in folded))
        if expr.kind in {"and", "or"}:
            # Factor common terms after collecting all branches of the same
            # connective, independently of the parser's binary grouping.
            operands = _disjuncts(expr) if expr.kind == "or" else _conjuncts(expr)
            parts = [self.conjuncts(arg, columns, positive) for arg in operands]
            if (expr.kind == "and") == positive:
                return frozenset().union(*parts)
            alternatives = set()
            for part in parts:
                if not part:
                    return frozenset()
                nested = self.conditions.disjunctions.get(next(iter(part))) if len(part) == 1 else None
                alternatives.update(nested if nested is not None else (part,))
            if not alternatives:
                return frozenset((self.call(FALSE, ()),))
            common = frozenset.intersection(*alternatives)
            terms = frozenset(part - common for part in alternatives)
            if frozenset() in terms:
                return common
            terms = frozenset(nested for part in terms for nested in (
                self.conditions.disjunctions.get(next(iter(part)), (part,)) if len(part) == 1 else (part,)
            ))
            union = self._disjunction(terms)
            if self.before_evaluation and all(len(part) == 1 for part in terms):
                choices = [self.counts.finite_key_domains[p] for part in terms for p in part if p in self.counts.finite_key_domains]
                if len(choices) == len(terms) and len({field for field, _ in choices}) == 1:
                    self.counts.finite_key_domains[union] = (choices[0][0], sum(size for _, size in choices))
                intervals = [self.conditions.integer_ranges[p] for part in terms for p in part if p in self.conditions.integer_ranges]
                if len(intervals) == len(terms) and len({field for field, _, _ in intervals}) == 1:
                    self.conditions.integer_ranges[union] = (
                        intervals[0][0], min(low for _, low, _ in intervals),
                        max(high for _, _, high in intervals))
                    divisor = min(self.predicate_divisors.get(p, (None, 1))[1] for part in terms for p in part)
                    if divisor > 1:
                        self.predicate_divisors[union] = intervals[0][0], divisor
            return common | {union}
        if expr.kind == "if_present":
            optional, present, missing = expr.args
            if (present == Expr("bound", depth=0) and missing.kind == "literal"
                    and missing.result_type == "Bool" and missing.value is not positive):
                return self.conjuncts(optional, columns, positive)
        if expr.kind == "literal" and expr.result_type == "Bool" and expr.value is positive:
            return frozenset()
        value = self.scalar(expr, columns)
        if positive and value in self.markers:
            return frozenset((self.markers[value],))
        if positive and self.conditions.literals.get(value) == TRUE:
            return frozenset()
        if positive and expr.kind == "exists" and expr.args[0].kind == "column":
            field = columns[expr.args[0].column]
            if field not in self.markers:
                return frozenset((self.presence_test(field),))
        if positive:
            predicate = value
        elif (inverse := self.conditions.integer_complement(value)) is not None:
            predicate = self.call(*inverse)
        else:
            predicate = self.call(Expr("not"), (value,))
        if self.before_evaluation:
            if expr.kind == "column":
                # WHERE b and WHERE NOT b each select one present Boolean.
                self.counts.finite_key_domains.setdefault(predicate, (value, 1))
            elif expr.kind == "exists" and not positive:
                # GROUP BY includes one NULL group. Nullable UNIQUE keys
                # can admit many NULL rows, so keep this out of key_domains.
                self.counts.null_conditions[predicate] = self.scalar(expr.args[0], columns)
        return frozenset((predicate,))

    def normalize_equalities(self, rows):
        normalized = self.conditions.normalize(rows.predicates, self.call, propagate_ranges=self.before_evaluation)
        return replace(rows, predicates=normalized)

    def projected_predicates(self, predicates, aliases):
        def clause(tests):
            choices = frozenset(test.project(aliases, self.conditions.literals, self.call) for test in tests)
            if len(choices) == 1:
                return next(iter(choices))
            return self._disjunction(frozenset(frozenset((key,)) for key in choices))

        return frozenset(map(clause, predicates))

    def membership(self, inner, matches, pairs, nullable):
        """Mark of a correlated input. Zero comparison columns means EXISTS.

        Group equalities are filters. Tuple equalities are evidence for
        TRUE or UNKNOWN. Only two-valued membership can fold them into
        the filter without losing a NULL result on a nonempty group.
        """
        if not nullable:
            keys = frozenset(self.call(Expr("eq"), pair) for pair in pairs)
            value = self.exists(inner, matches | keys)
            self.counts.required_values.add(value)
            return value
        rows = self.normalize_equalities(replace(inner, predicates=inner.predicates | matches))
        return self.intern(("nullable SQL membership", rows.bag(), tuple(self.comparison_pair(p) for p in pairs)))

    def exists(self, inner, matches):
        rows = self.normalize_equalities(replace(inner, predicates=inner.predicates | matches))
        factors, predicates = rows.bag()
        return self.intern(("exists rows", factors, predicates))
