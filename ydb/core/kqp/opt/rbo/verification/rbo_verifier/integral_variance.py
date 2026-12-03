"""Small-group certificates for the native binary64 sample standard deviation."""

from collections import Counter
from functools import cache, lru_cache
from itertools import combinations_with_replacement, product
from math import isqrt, ldexp
from operator import itemgetter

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


@lru_cache(maxsize=128)
def _merge_splits(multiplicities):
    """Choose one orientation of each partition with at least two rows per side."""
    # Cache the index selections by multiplicity so groups with different
    # quantities can reuse them. Both selections contain at least two items.
    splits = []
    for left in product(*(range(n + 1) for n in multiplicities)):
        right = tuple(n - k for n, k in zip(multiplicities, left))
        a, b = sum(left), sum(right)
        if a < 2 or b < 2 or left > right:
            continue
        take_left = itemgetter(*(i for i, k in enumerate(left) for _ in range(k)))
        take_right = itemgetter(*(i for i, k in enumerate(right) for _ in range(k)))
        splits.append((a, b, take_left, take_right))
    return tuple(splits)


def _deviation_range_checker():
    # Keep one cache and one operation budget for all subbags of a SQL domain.
    remaining = 8192

    @cache
    def states(bag):
        nonlocal remaining
        size = len(bag)
        if size == 2:
            x, y = map(float, bag)
            delta = y - x
            m2 = delta * delta / 2
            # Keep both row orders and the count-weighted merge mean.
            remaining -= 3
            if remaining < 0:
                raise _StateBudgetExceeded
            return {(x + delta / 2, m2), (y - delta / 2, m2), ((x + y) / 2, m2)}
        result = set()
        for i, value in enumerate(bag):
            if i and value == bag[i - 1]:
                continue
            singleton = float(value)
            for mean, m2 in states(bag[:i] + bag[i + 1:]):
                remaining -= 2
                if remaining < 0:
                    raise _StateBudgetExceeded
                delta = singleton - mean
                next_m2 = m2 + delta * delta * (size - 1) / size
                # Merging a singleton uses exactly the row update's M2
                # correction in either orientation, but has its own mean.
                result.add((mean + delta / size, next_m2))
                result.add(((mean * (size - 1) + singleton) / size, next_m2))
        if size == 3:
            return result
        counts = Counter(bag)
        values = tuple(counts)
        for a, b, take_left, take_right in _merge_splits(tuple(counts.values())):
            left, right = states(take_left(values)), states(take_right(values))
            remaining -= len(left) * len(right) * (1 if a == b else 2)
            if remaining < 0:
                raise _StateBudgetExceeded
            for x, u in left:
                for y, v in right:
                    mean = (x * a + y * b) / size
                    delta = x - y
                    squared_delta = delta * delta
                    partial_m2 = u + v
                    result.add((mean, partial_m2 + squared_delta * a * b / size))
                    if a != b:
                        # Reversing the children changes the order of the two multiplications.
                        result.add((mean, partial_m2 + squared_delta * b * a / size))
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


class DeviationGroup:
    """Bounded state for checking one integral sample-deviation histogram."""

    def __init__(self, source_type):
        self.domain = integer_bounds(source_type)
        if self.domain is None:
            raise ValueError("the sample deviation source must be an integer type")
        self.source_type = source_type
        self.total = 0
        self.observed = []
        self.first = None
        self.constant = True

    def add(self, value, copies):
        if type(copies) is not int or copies < 0:
            raise ValueError("multiplicities must be nonnegative integers")
        if value is None:
            return
        if type(value) is not int or not self.domain[0] <= value < self.domain[1]:
            raise ValueError(f"value is outside {self.source_type}")
        if copies:
            converted = rounded_integer(value)
            if self.first is None:
                self.first = converted
            self.constant = self.constant and self.first == converted
            self.total += copies
            if self.total <= 8:
                self.observed.extend([converted] * copies)

    def profile(self):
        report = {"input_condition": DEVIATION_INPUT_CONDITION, "source_type": self.source_type,
                  "nonnull_count": self.total, "admitted": False, "method": None}
        if self.total <= 2:
            return {**report, "admitted": True, "method": "at_most_two_inputs"}
        if self.constant:
            magnitude = abs(self.first)
            units = magnitude // (magnitude & -magnitude) if magnitude else 0
            if exact_constant_variance(self.total, units):
                return {**report, "admitted": True, "method": "constant_partial_means"}
        if self.total <= 8:
            try:
                low, high = _deviation_range_checker()(tuple(sorted(self.observed)))
            except _StateBudgetExceeded:
                return report
            return {**report, "admitted": low == high, "method": "all_reductions",
                    "min_stddev_hex": low.hex(), "max_stddev_hex": high.hex()}
        return report


def deviation_profile(source_type, runs):
    """Check one actual histogram of stored integers entering STDDEV_SAMPLE."""
    group = DeviationGroup(source_type)
    for value, copies in runs:
        group.add(value, copies)
    return group.profile()
