"""Sufficient arithmetic checks for a logical bag signature.

The arithmetic lemmas in aggregate_stability are independent of plan shape.
Here the input bag, key restrictions and use of each output establish their
premises. Unsupported cases leave the structural proof.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from enum import Enum, auto
from functools import cached_property
from typing import Mapping

from . import decimal
from .aggregate_stability import (
    AggregateFacts, aggregate_units, bounded_average_sums, common_rounded_integer, decimal_reduction,
    power_of_two_divisor, stable_aggregate,
)
from .group_cardinality import coefficient_filter_rejects, companion_groups
from .integral_average import group_profile, integral_average_input
from .integral_variance import integral_deviation_input, stable_variance_domain
from .ir import Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, PlanNode, Snapshot
from .logical_premises import GroupPremises
from .logical_terms import LogicalRows, LogicalTerms, OutsideAlgebra
from .types import INTEGER_TYPES, integer_bounds


@dataclass(frozen=True, slots=True)
class MomentSummary:
    """Properties at the producer. This type cannot serve as a result signature."""

    maximum: int
    unstable: frozenset[str]
    stable_with_multiple_groups: bool


def _stable_with_multiple_groups(counts, source, keys, unstable):
    """Only for a comparison that separately proves the single-group case."""
    if not unstable:
        return True
    # At least one row belongs to another group. Use the complete input
    # bound here. Subtracting from a per-key bound would be unsound.
    remaining = max(0, counts.product_bound(source) - 1)
    if all(stable_aggregate(t, remaining, facts) for t, facts in unstable.values()):
        return True
    # A singleton dimension or a filter can fix every key even when
    # the number of copies of that key is otherwise unrestricted.
    _, fixed = counts.joined_row_facts(source, (), infer_constants=True)
    return keys <= fixed


def scheduled_trait(t: AggregateTrait, decimal_only: bool) -> bool:
    if decimal_only:
        return decimal_reduction(t)
    return integral_average_input(t) or integral_deviation_input(t)


@dataclass(slots=True)
class ScheduledReductions:
    """Only these sites may use matched visits instead of order independence."""
    sites: set[str]
    decimal_only: bool
    matches: dict[int, tuple[str, tuple]] = field(default_factory=dict)

    def record(self, group, node_id, lanes):
        if group in self.matches:
            raise OutsideAlgebra
        self.matches[group] = node_id, lanes


class ReductionScope(Enum):
    """What information can justify using an aggregate?"""

    RESULT = auto()    # The complete consumer path may matter.
    INPUT = auto()     # This producer must stand on its own.
    SUMMARY = auto()   # Report unstable outputs without using their values.


class GroupKind(Enum):
    """Only groups with the same interpretation can share a term."""

    ORDINARY = "group"
    REJECTED_BY_HAVING = "filtered group"


class GroupReductions:
    """Check all accumulators of one occurrence of a group.

    Start with inexpensive facts about the whole input, then fix the
    group keys when a tighter bound is necessary. A check for a producer
    cannot use downstream filters to justify its arithmetic.
    """

    def __init__(self, snapshot: Snapshot, nodes: Mapping[str, PlanNode], terms: LogicalTerms,
                 node: Aggregate, source: LogicalRows, keys: frozenset[int]):
        self.snapshot = snapshot
        self.nodes = nodes
        self.terms = terms
        self.counts = terms.counts
        self.node = node
        self.source = source
        self.keys = keys
        self.intervals = {}
        self.divisors = {}
        if any(t.function in {"avg", "stddev_samp"} for t in node.aggregates):
            self.intervals = self.counts.filtered_intervals(source.predicates)
            for predicate in terms.predicate_divisors.keys() & source.predicates:
                field, scale = terms.predicate_divisors[predicate]
                self.divisors[field] = max(self.divisors.get(field, 1), scale)

    def assess(self, scope: ReductionScope, assumptions: GroupPremises,
               schedule: ScheduledReductions | None) -> GroupKind | MomentSummary:
        node, source, keys = self.node, self.source, self.keys
        if not isinstance(scope, ReductionScope):
            raise OutsideAlgebra
        if scope is not ReductionScope.RESULT and (schedule is not None or assumptions != GroupPremises()):
            raise OutsideAlgebra
        assumed_maximum = assumptions.maximum
        group_maximum = None
        group_constants = keys
        rejected = None
        unstable = {} if scope is ReductionScope.SUMMARY else None
        for t in node.aggregates:
            value = source.columns[t.input]
            if schedule is not None and scheduled_trait(t, schedule.decimal_only):
                # Matching visits couples the sums. Decimal AVG still
                # needs a count that cannot wrap at the declared bound.
                if t.function == "avg" and decimal_reduction(t) and source.max_rows >= 1 << 64:
                    if not keys or self.counts.joined_row_bound(source, keys) >= 1 << 64:
                        raise OutsideAlgebra
                continue
            if t.output in assumptions.exact_outputs:
                continue
            facts, divisor, converted = self._argument_facts(t, value, group_constants)
            if stable_aggregate(t, source.max_rows, facts):
                continue
            if keys or assumed_maximum is not None:
                if group_maximum is None:
                    # The legacy integral AVG model has a separate
                    # exact-domain check even for repeated large inputs.
                    group_maximum, group_constants = self.counts.joined_row_facts(
                        source, keys, infer_constants=self.snapshot.semantic_mode is not None)
                    if assumed_maximum is not None:
                        group_maximum = min(group_maximum, assumed_maximum)
                amount = facts.finite_input_bound
                if amount is not None:
                    facts = replace(facts, finite_sum_bound=min(facts.finite_sum_bound, group_maximum * amount))
                # The first trait that needs a tighter bound can
                # discover a constant via a join or dependency.
                if value in group_constants:
                    facts = replace(facts, constant_input=True)
                if stable_aggregate(t, group_maximum, facts):
                    continue
            maximum = source.max_rows if group_maximum is None else group_maximum
            deviation = integral_deviation_input(t, allow_distinct=True)
            if deviation and t.distinct:
                # The Welford kernel sees each surviving raw integer
                # once. Only its arithmetic uses the reduced count.
                # The group identity and signature retain DISTINCT.
                maximum = min(maximum, 1 if value in keys else self.counts.distinct_nonnull_bound(source, keys, value))
                if stable_aggregate(replace(t, distinct=False), maximum, facts):
                    continue
            if (maximum == 3 and deviation and not t.distinct
                    and self.counts.distinct_nonnull_bound(source, keys, value) <= 2):
                facts = replace(facts, at_most_two_values=True)
                if stable_aggregate(t, maximum, facts):
                    continue
            if scope is ReductionScope.INPUT:
                raise OutsideAlgebra
            average = integral_average_input(t, allow_distinct=True)
            if average and facts.units is not None and converted is None:
                if self._stable_average(t, value, maximum, facts.units, divisor):
                    continue
            if unstable is not None:
                # A projection may recheck these outputs. It cannot
                # inherit facts from a particular HAVING or outer join.
                if not (average or deviation or decimal_reduction(t)):
                    raise OutsideAlgebra
                unstable[t.output] = (t, facts)
                continue

            # Only a complete result may use the consumer path.
            if t.state is None or t.state.kind not in {"binary64_variance_v1", "integral_double_v1"}:
                raise OutsideAlgebra
            if not t.unwrap and not t.distinct:
                if rejected is None:
                    rejected = self._rejected_by_having(maximum, group_constants)
                if rejected:
                    continue
            observable = self._observable_bound
            if observable is not None and stable_aggregate(t, observable, facts):
                continue
            if self.snapshot.semantic_mode is not None and deviation:
                if self._stable_deviation(t, value, maximum, divisor, observable):
                    continue
            raise OutsideAlgebra

        if unstable is not None:
            maximum = self.counts.joined_row_bound(source, keys) if keys else source.max_rows
            return MomentSummary(maximum, frozenset(unstable),
                                 _stable_with_multiple_groups(self.counts, source, keys, unstable))
        return GroupKind.REJECTED_BY_HAVING if rejected else GroupKind.ORDINARY

    def _argument_facts(self, t, value, group_constants) -> tuple[AggregateFacts, int, int | None]:
        node, source, keys = self.node, self.source, self.keys
        magnitude = self.terms.integral_magnitudes.get(value)
        divisor = max(self.terms.integral_divisors.get(value, 1), self.divisors.get(value, 1))
        converted = self.terms.converted_constants.get(value)
        # Scan sizes and half-open filter intervals both bound
        # the number of consecutive integer positions spanned.
        domain_size = self.counts.field_domain_sizes.get(value)
        if value in self.intervals:
            low, high = self.intervals[value]
            domain_size = min(domain_size, high - low) if domain_size is not None else high - low
            selected = max(abs(low), abs(high - 1)) if low < high else 0
            magnitude = min(magnitude, selected) if magnitude is not None else selected
            if high == low + 1:
                divisor = max(divisor, power_of_two_divisor(low))
            if converted is None:
                converted = common_rounded_integer(low, high - 1)
        units = aggregate_units(t, magnitude, divisor, converted)
        constant = value in group_constants or value in self.terms.conditions.literals or converted is not None
        three_point_span = domain_size is not None and domain_size - 1 <= 2 * divisor
        facts = AggregateFacts(
            finite_sum_bound=self.terms.finite_sum_bound(source, node.input, t.input), units=units,
            finite_input_bound=self.terms.finite_bound(source, node.input, t.input),
            constant_input=constant, three_point_span=three_point_span,
            finite_inputs=value in self.terms.finite_decimals,
            one_sided=(t.function in {"sum", "avg"} and decimal.is_type(t.output_type)
                       and self.terms.one_sided_sum(value, source.predicates, keys)),
        )
        return facts, divisor, converted

    def redundant_average_distinct(self, trait: AggregateTrait, scope: ReductionScope, predicates) -> bool:
        """With two contributors a duplicate forces both values to agree.

        For a binary64 integer mean the converted value is finite. Doubling
        it and dividing by two are exact. The legacy abstract carrier can
        distinguish one input from two. Decimal sums must avoid saturation,
        a separate requirement from stability under reordering.
        """
        if (not trait.distinct or trait.function != "avg" or trait.unwrap or self.node.phase != "undefined"
                or trait.state is None):
            return False
        binary_mean = (self.snapshot.semantic_mode == BINARY64_SEMANTIC_MODE
                       and integral_average_input(trait, allow_distinct=True))
        if predicates != self.source.predicates:
            # A grouping predicate has moved to the consumer. Recheck
            # the entire relaxed input without that predicate. Do not
            # reuse a filtered finite sum or a downstream group reserve.
            if not binary_mean:
                return False
            maximum = self.counts.relaxed_product_bound(self.source, predicates)
            return maximum is not None and maximum <= 2
        value = self.source.columns[trait.input]
        maximum = self.counts.joined_row_bound(self.source, self.keys, nonnull=(value,))
        if binary_mean:
            if maximum <= 2:
                return True
            # A producer may be observed by a different path. Only an
            # entire result can rely on another group's mandatory rows.
            return (scope is ReductionScope.RESULT and self._observable_bound is not None
                    and self._observable_bound <= 2)
        if trait.state.kind != "decimal":
            return False
        if maximum <= 1:
            return True
        if maximum >= 1 << 64 or maximum > 2 and value not in self.keys:
            return False
        amount = self.terms.finite_bound(self.source, self.node.input, trait.input)
        return amount is not None and maximum * amount < decimal.INF

    def _copies_per_value(self, t: AggregateTrait, value: int) -> int:
        # DISTINCT keeps one occurrence of each source integer
        # before conversion. Different integers can still round
        # to the same Double and must contribute separately.
        if t.distinct:
            return 1
        return self.counts.joined_row_bound(self.source, self.keys | {value}, nonnull=(value,))

    def _stable_average(self, t, value, maximum, units, divisor) -> bool:
        per_value = self._copies_per_value(t, value)
        choices = self.terms.integer_choices(value, self.source.predicates)
        if choices is not None and self.snapshot.semantic_mode is not None:
            lo, end = integer_bounds(t.state.source_type)
            allowed = ((x, min(per_value, maximum)) for x in choices if lo <= x < end)
            if group_profile(t.state.source_type, allowed, subbag_row_limit=maximum)["admitted"]:
                return True
        if per_value < maximum:
            lo, hi = self.terms.stored_integer_intervals.get(value, (-units * divisor, units * divisor))
            start, stop = self.intervals.get(value, (lo, hi + 1))
            low = max(-units, (max(lo, start) + divisor - 1) // divisor)
            high = min(units, min(hi, stop - 1) // divisor)
            return bounded_average_sums(low, high, maximum, per_value)
        return False

    def _integer_range(self, t: AggregateTrait, value: int) -> tuple[int, int]:
        """Intersect the stored range (inclusive) with the filter interval (half-open)."""
        lo, end = integer_bounds(t.state.source_type)
        start, stop = self.intervals.get(value, (lo, end))
        low, high = self.terms.stored_integer_intervals.get(value, (lo, end - 1))
        return max(low, start), min(high, stop - 1)

    def _stable_deviation(self, t, value, maximum, divisor, observable) -> bool:
        low, high = self._integer_range(t, value)
        choices = self.terms.integer_choices(value, self.source.predicates)
        if choices is None and high - low < 8:
            choices = range(low, high + 1)
        if choices is not None and len(choices) <= 8:
            allowed = tuple(sorted(x for x in choices if low <= x <= high and x % divisor == 0))
            if observable is not None:
                maximum = min(maximum, observable)
            return stable_variance_domain(allowed, self._copies_per_value(t, value), maximum)
        return False

    def _rejected_by_having(self, count, group_constants) -> bool:
        group, source = self.node, self.source
        ranges = {}
        for trait in group.aggregates:
            if (not trait.state or trait.state.kind != "binary64_variance_v1"
                    or trait.state.source_type not in INTEGER_TYPES):
                continue
            ranges[trait.input] = self._integer_range(trait, source.columns[trait.input])
        constants = {name for name in ranges if source.columns[name] in group_constants}
        return bool(ranges) and coefficient_filter_rejects(
            self.snapshot.plan, self.nodes, group, ranges, count, constants,
        )

    @cached_property
    def _observable_bound(self) -> int | None:
        # Keep the capacity local to this occurrence, including in
        # self-joins where one group node can be visited repeatedly.
        companion = companion_groups(self.snapshot.plan, self.nodes, self.terms.schemas)
        if companion is None or companion.group != self.node:
            return None
        # Both groups lie in one slice of the same input bag. The
        # partner consumes its reserve in that slice.
        fixed = {self.source.columns[name] for name in companion.shared_keys}
        return max(0, self.counts.joined_row_bound(self.source, fixed) - min(companion.minimum_rows))
