"""Sufficient arithmetic conditions for comparing logical group results.

Both the logical plan signature and the shared-subtree proof use these
checks. Their callers establish row bounds, input facts and group identity.
"""

from dataclasses import dataclass

from . import decimal
from .group_cardinality import exact_constant_variance
from .integral_average import rounded_integer
from .types import FLOAT_TYPES, INTEGER_TYPES, integer_bounds


def power_of_two_divisor(value):
    # The low bit is the greatest power of two dividing a nonzero integer.
    # Zero is divisible by the modulus of every supported integer type.
    return (value & -value) or (1 << 64)


def common_rounded_integer(low, high):
    # Conversion is monotone. All present values in the inclusive interval
    # convert alike if the endpoints round to the same binary64 number.
    first = rounded_integer(low)
    if low <= high and first == rounded_integer(high):
        return first
    return None


def aggregate_units(trait, magnitude, divisor, converted):
    if trait.state is None or trait.state.kind not in {"binary64_variance_v1", "integral_double_v1"}:
        return None
    limits = integer_bounds(trait.state.source_type)
    if limits is None:
        return None
    if converted is not None:
        return abs(converted) // power_of_two_divisor(converted)
    maximum = max(-limits[0], limits[1] - 1)
    if magnitude is not None:
        maximum = min(maximum, magnitude)
    return maximum // divisor


def stable_integer_average(max_rows, units, constant_input):
    """Bound each converted input in units of a common power of two."""
    if constant_input and max_rows <= 4:
        # Each present group member converts to the same binary64 x. For
        # three members the only sum is (2*x)+x. For four, 2*x and 4*x
        # are exact. Rounding 3*x can move the last addition by at most
        # half an ulp of 4*x. At a tie x has an even significand (an odd
        # one times three cannot be two modulo four), so 4*x wins. A
        # power-of-two x makes all these sums exact. NULL groups stay NULL.
        return True
    if constant_input and max_rows == 5 and units <= (1 << 54) // 5 + 2:
        # Scale the common integer x by its known power of two. The
        # only five-input sums are RN(4x+x) and RN(RN(3x)+2x).
        # They agree when 3x is exact. Otherwise, through 5|x| <=
        # 2^54 both sums differ from 5x by at most one. Dividing by
        # five rounds both to x (its ulp is 1/2 here). At the next
        # integer, 5|x|=2^54+1, the sums round to 2^54. The following
        # integer is even, so 3x is exact. The next odd integer fails.
        return True
    # Every proper subtree is a sum of at most n-1 non-NULL inputs.
    # If those sums are exact, the last addition in any reduction tree
    # rounds the same total once. Both plans divide by the same count.
    exact_children = (max_rows - 1) * units <= 1 << 53 and max_rows < 1 << 64
    return max_rows <= 2 or exact_children


def bounded_average_sums(low, high, rows, per_value):
    """Check all proper partial sums of integer coefficients with bounded multiplicity."""
    members = min(rows, max(0, high - low + 1) * per_value)
    if members >= 1 << 64:
        return False
    if members <= 2:
        return True

    def largest_sum(first, last):
        # Fill the largest coefficients first. Ignore opposite-sign values:
        # they can never increase this one-sided extremum.
        slots = min(members - 1, max(0, last - max(1, first) + 1) * per_value)
        full, extra = divmod(slots, per_value)
        return per_value * full * (2 * last - full + 1) // 2 + extra * (last - full)

    # If all proper subtrees are exact, the root rounds the same integer sum
    # in every reduction order. A common power-of-two scale preserves this.
    return max(largest_sum(low, high), largest_sum(-high, -low)) <= 1 << 53


def stable_decimal_sum(max_rows, finite_sum_bound, finite_input_bound, *, finite_inputs=False):
    """Order independence of a maximum-precision Decimal accumulator."""
    if finite_sum_bound is None:
        return False
    if finite_sum_bound < decimal.INF:
        return True
    # Each proper subtree omits at least one leaf. If only the last
    # addition can saturate, it saturates the same exact total in every
    # tree. With a special input even the entire finite subset fits.
    if finite_input_bound is not None and max(0, max_rows - 1) * finite_input_bound < decimal.INF:
        return True
    # At exactly the limit, a subtree reaching signed infinity used every
    # nonzero finite input. All remaining additions are zeros or absent.
    # An explicit opposite infinity would invalidate that reasoning.
    return finite_inputs and finite_sum_bound == decimal.INF


@dataclass(frozen=True, slots=True, kw_only=True)
class AggregateFacts:
    """Bounds and properties established for the arguments in each group.

    The finite sum bound covers the total absolute contribution of all
    finite Decimal inputs. The input bound covers one such contribution.
    Units bound a converted integer after removing its common power of two.
    None denotes an unavailable bound. Each Boolean needs positive evidence.
    """

    finite_sum_bound: int | None
    units: int | None
    finite_input_bound: int | None = None
    constant_input: bool = False
    three_point_span: bool = False
    at_most_two_values: bool = False
    finite_inputs: bool = False
    one_sided: bool = False


def decimal_reduction(trait):
    """A plain Decimal reduction whose saturated sum may depend on order."""
    return (not trait.unwrap and not trait.distinct and decimal.is_type(trait.output_type)
            and (trait.function == "sum" and trait.state is None
                 or trait.function == "avg" and trait.state is not None and trait.state.kind == "decimal"))


def stable_aggregate(trait, max_rows: int | None, facts: AggregateFacts):
    """Check that matching bags suffice even with independent reduction orders."""
    finite_sum_bound, units = facts.finite_sum_bound, facts.units
    constant_input = facts.constant_input
    if trait.unwrap:
        return False
    if trait.function == "some":
        # A shared visit order cannot select a different occurrence when
        # the entire group has at most one row, even across several lanes.
        return max_rows is not None and max_rows <= 1 and trait.state is None and not trait.distinct
    if trait.function in {"min", "max", "distinct"} and trait.state is None:
        return trait.output_type not in FLOAT_TYPES and (not trait.distinct or trait.output_type in INTEGER_TYPES)
    if trait.function == "count":
        # MiniKQL accumulates non-NULL indicators and combines partial counts
        # with Uint64 addition. Both compute the same residue modulo 2**64.
        return trait.state is None and trait.output_type == "Uint64"
    if trait.function == "sum" and trait.state is None and trait.output_type in INTEGER_TYPES:
        return True  # Fixed-width addition is associative modulo 2**64.
    if max_rows is None:
        return False  # Only the preceding arguments work for arbitrary cardinalities.
    if trait.state is not None and trait.state.kind in {"binary64_variance_v1", "integral_double_v1"}:
        if units is None:
            return False
        # With zero as the sole present value even a rounded positive count
        # yields +0 on division. Keep integral AVG's Uint64 count in range.
        zero_only = units == 0 and max_rows < 1 << 64
    if trait.function == "stddev_samp" and trait.state is not None and trait.state.kind == "binary64_variance_v1":
        # With two present integers both sequential Welford and merging two
        # singletons compute M2 = RN(RN(delta * delta) / 2), count = 2.
        # Reversing the inputs negates the rounded difference. Its square is
        # unchanged, including equal inputs. No integral source can overflow
        # binary64 here. The updated mean is unused by sample finalization.
        # Three integers on adjacent points of a power-of-two grid have
        # exact two-row means when their grid coordinates fit in +/-2**52.
        # Translate and scale to {0, 1, 2}. For {0, 1, 2}, every first
        # pair gives M2=2 after the third row. For {0, 0, 1}, the two
        # possibilities RN(2/3) and RN(1/2 + RN(1/6)) agree. Reflection
        # and power-of-two scaling cover the other nonconstant triples.
        # Only the two-row mean is consumed by the final update or merge.
        # Even distant grid points work if one value repeats. Write s
        # for the rounded square of their difference. The two possible
        # M2 values are RN(2s/3) and RN(s/2 + RN(s/6)). In units of
        # ulp(2s/3), s is integral, so 2s/3 lies at least 1/6 from a
        # rounding midpoint. Rounding s/6 perturbs it by at most 1/8.
        # An exact power of two also scales exactly. The coordinate
        # limit still matters for the two-row mean and the differences.
        stable_triple = max_rows <= 3 and (facts.three_point_span or facts.at_most_two_values) and units <= 1 << 52
        return not trait.distinct and (max_rows <= 2 or stable_triple or zero_only
                                       or constant_input and exact_constant_variance(max_rows, units))
    if trait.integral_average:
        return stable_integer_average(max_rows, units, constant_input)
    if trait.function == "avg" and trait.state is not None and trait.state.kind == "decimal" and max_rows < 1 << 64:
        # The count cannot wrap, so a common sum gives a common quotient
        # even when the last addition produces a Decimal infinity.
        accumulator = trait.state.sum_type
    elif trait.function == "sum" and trait.state is None:
        accumulator = trait.output_type
    else:
        return False
    target = decimal.parse_type(accumulator)
    if target is None or target.precision != decimal.MAX_PRECISION:
        return False
    return facts.one_sided or stable_decimal_sum(
        max_rows, finite_sum_bound, facts.finite_input_bound, finite_inputs=facts.finite_inputs,
    )
