"""Small-group certificates for the native binary64 sample standard deviation."""

from collections import Counter
from functools import cache, lru_cache
from itertools import combinations_with_replacement, product
from math import isqrt, ldexp

from .group_cardinality import exact_constant_variance
from .integral_average import rounded_integer
from .types import INTEGER_TYPES, integer_bounds


DEVIATION_INPUT_CONDITION = "integral_sample_deviation_v1"


def integral_deviation_input(trait):
    return (trait.function == "stddev_samp" and not trait.unwrap and not trait.distinct
            and trait.state is not None and trait.state.kind == "binary64_variance_v1"
            and trait.state.source_type in INTEGER_TYPES)


def _rounded_sqrt(value):
    """Correctly round the square root of a nonnegative normal binary64 variance."""
    if value == 0:
        return 0.0
    n, d = value.as_integer_ratio()
    # d is a power of two. In this binade an ulp of the root is 2**shift.
    shift = (n.bit_length() - d.bit_length()) // 2 - 52
    if shift < 0:
        n <<= -2 * shift
    else:
        d <<= 2 * shift
    lower = isqrt(n // d)
    midpoint = d * (2 * lower + 1)**2
    if 4 * n > midpoint or (4 * n == midpoint and lower % 2):
        lower += 1
    return ldexp(float(lower), shift)


class _StateBudgetExceeded(Exception):
    pass


def _deviation_range_checker():
    # Keep one cache and one operation budget for all subbags of a SQL domain.
    remaining = 8192

    @cache
    def states(bag):
        nonlocal remaining
        if len(bag) == 1:
            return {(float(bag[0]), 0.0)}
        result = set()
        size = len(bag)
        for i, value in enumerate(bag):
            if i and value == bag[i - 1]:
                continue
            for mean, m2 in states(bag[:i] + bag[i + 1:]):
                remaining -= 1
                if remaining < 0:
                    raise _StateBudgetExceeded
                delta = float(value) - mean
                result.add((mean + delta / size, m2 + delta * delta * (size - 1) / size))
        # A merge sums the counts' weighted means. Its M2 correction multiplies
        # by the first count and then the second, so retain both orientations.
        counts = tuple(Counter(bag).items())
        for split in product(*(range(n + 1) for _, n in counts)):
            a = sum(split)
            if a == 0 or a == size:
                continue
            b = size - a
            left = tuple(x for (x, _), k in zip(counts, split) for _ in range(k))
            right = tuple(x for (x, n), k in zip(counts, split) for _ in range(n - k))
            a_states, b_states = states(left), states(right)
            remaining -= len(a_states) * len(b_states)
            if remaining < 0:
                raise _StateBudgetExceeded
            for x, u in a_states:
                for y, v in b_states:
                    delta = x - y
                    result.add(((x * a + y * b) / size, (u + v) + delta * delta * a * b / size))
        return result

    def deviation_range(bag):
        # The final mean is unobserved by STDDEV_SAMPLE. Division and square
        # root are monotone, so only the extreme final M2 values need finishing.
        moments = [m2 for _, m2 in states(bag)]
        return tuple(_rounded_sqrt(x / (len(bag) - 1)) for x in (min(moments), max(moments)))
    return deviation_range


@lru_cache(maxsize=256)
def stable_variance_domain(values, per_value, rows):
    """Check all allowed non-NULL multisets, including truncated and empty groups."""
    rows = min(rows, len(values) * per_value)
    if rows <= 2:
        return True
    if rows > 8 or len(values) > 8:
        return False
    check = _deviation_range_checker()
    try:
        for size in range(3, rows + 1):
            for bag in combinations_with_replacement(values, size):
                if size > per_value and max(Counter(bag).values()) > per_value:
                    continue
                low, high = check(bag)
                if low != high:
                    return False
    except _StateBudgetExceeded:
        return False
    return True


def deviation_profile(source_type, runs):
    """Check one actual histogram of stored integers entering STDDEV_SAMPLE."""
    domain = integer_bounds(source_type)
    if domain is None:
        raise ValueError("the sample deviation source must be an integer type")
    total = 0
    observed = []
    first = None
    constant = True
    for value, copies in runs:
        if type(copies) is not int or copies < 0:
            raise ValueError("multiplicities must be nonnegative integers")
        if value is None:
            continue
        if type(value) is not int or not domain[0] <= value < domain[1]:
            raise ValueError(f"value is outside {source_type}")
        if copies:
            converted = rounded_integer(value)
            if first is None:
                first = converted
            constant = constant and first == converted
            total += copies
            if total <= 8:
                observed.extend([converted] * copies)
    report = {"input_condition": DEVIATION_INPUT_CONDITION, "source_type": source_type,
              "nonnull_count": total, "admitted": False, "method": None}
    if total <= 2:
        return {**report, "admitted": True, "method": "at_most_two_inputs"}
    if constant:
        magnitude = abs(first)
        units = magnitude // (magnitude & -magnitude) if magnitude else 0
        if exact_constant_variance(total, units):
            return {**report, "admitted": True, "method": "constant_partial_means"}
    if total <= 8:
        try:
            low, high = _deviation_range_checker()(tuple(sorted(observed)))
        except _StateBudgetExceeded:
            return report
        return {**report, "admitted": low == high, "method": "all_reductions",
                "min_stddev_hex": low.hex(), "max_stddev_hex": high.hex()}
    return report
