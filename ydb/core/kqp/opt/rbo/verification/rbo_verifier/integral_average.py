"""Sufficient input bounds for order-independent native integral AVG."""

from collections import Counter
from itertools import product

from .types import INTEGER_TYPES, integer_bounds


AVG_INPUT_CONDITION = "integral_avg_final_mean_v2"


def integral_average_input(trait, *, allow_distinct=False):
    return (trait.function == "avg" and not trait.unwrap and (allow_distinct or not trait.distinct)
            and trait.state is not None and trait.state.kind == "integral_double_v1"
            and trait.state.source_type in INTEGER_TYPES)


def rounded_integer(value):
    """Round an integral input to binary64, keeping its exact integer value."""
    unit = 1 << max(0, abs(value).bit_length() - 53)
    if unit == 1:
        return value
    lower, remainder = divmod(value, unit)
    if 2 * remainder > unit or (2 * remainder == unit and lower % 2):
        lower += 1
    return lower * unit


def _rounded_mean_units(total, count):
    """Return the rounded binary64 mean in units of 2**-116, using integer arithmetic."""
    # The smallest nonzero magnitude is at least 1/2**64. Its binary64
    # spacing is 2**-116. Every possible mean is on this fixed-point grid.
    denominator = rounded_integer(count)
    scaled = total << 116
    unit = 1 << max(0, (abs(scaled) // denominator).bit_length() - 53)
    divisor = unit * denominator
    lower, remainder = divmod(scaled, divisor)
    if 2 * remainder > divisor or (2 * remainder == divisor and lower % 2):
        lower += 1
    return lower * unit


def _stable_reductions(counts, zeros, subbag_row_limit):
    """Compute attainable extrema over ordered additions, compressed by equal leaves."""
    # Across all subbags, a value with m copies has (m+1)(m+2)/2
    # assignments to a left child, a right child and the unused copies.
    work = 1
    for copies in counts.values():
        work *= (copies + 1) * (copies + 2) // 2
        if work > 8192:
            return None, None

    values = tuple(counts)
    full = tuple(counts.values())
    empty = (0,) * len(full)
    bounds = {}
    unique_sums = True
    for bag in product(*(range(n + 1) for n in full)):
        size = sum(bag)
        if size == 0 or (subbag_row_limit is not None and size > subbag_row_limit):
            continue
        if size == 1:
            value = values[bag.index(1)]
            bounds[bag] = (value, value)
            continue

        low = high = None
        for left in product(*(range(n + 1) for n in bag)):
            if left == empty or left == bag:
                continue
            right = tuple(n - k for n, k in zip(bag, left))
            if left > right:
                continue
            left_low, left_high = bounds[left]
            right_low, right_high = bounds[right]
            lo, hi = left_low + right_low, left_high + right_high
            low = lo if low is None else min(low, lo)
            high = hi if high is None else max(high, hi)
        # Rounded addition is monotone. Each extremum is attainable by
        # composing the corresponding child trees at this split.
        low, high = rounded_integer(low), rounded_integer(high)
        bounds[bag] = low, high
        if low == high:
            continue
        unique_sums = False
        if subbag_row_limit is not None:
            # Zeros change the denominator alone. A power-of-two count
            # preserves distinct sums exactly and rules out the certificate.
            last_count = min(size + zeros, subbag_row_limit)
            if (1 << (size - 1).bit_length()) <= last_count:
                return None, None
            denominators = range(size, last_count + 1)
        elif bag == full:
            denominators = (size + zeros,)
        else:
            continue
        if any(_rounded_mean_units(low, n) != _rounded_mean_units(high, n) for n in denominators):
            return None, bounds[bag] if bag == full else None
    extrema = bounds.get(full)
    if unique_sums:
        return "stable_subbag_sums", extrema
    method = "stable_subbag_means" if subbag_row_limit is not None else "stable_group_mean"
    return method, extrema


def group_profile(source_type, runs, *, compare_reductions=False, subbag_row_limit=None, check_subbags=False):
    """Check one actual AVG group or every subbag allowed by SQL multiplicity bounds."""
    domain = integer_bounds(source_type)
    if domain is None:
        raise ValueError("the AVG source must be an integer type")
    count = nonzero = positive = negative = combined_bits = 0
    least_positive = least_negative = None
    counts = Counter()
    for value, copies in runs:
        if type(copies) is not int or copies < 0:
            raise ValueError("multiplicities must be nonnegative integers")
        if value is None:
            continue
        if type(value) is not int or not domain[0] <= value < domain[1]:
            raise ValueError(f"value is outside {source_type}")
        count += copies
        if not value or not copies:
            continue
        converted = rounded_integer(value)
        if counts is not None:
            counts[converted] += copies
            # Either condition alone exceeds the reduction search budget.
            # Diagnostics still need the complete histogram for their examples.
            if not compare_reductions and (len(counts) > 8 or counts[converted] > 126):
                counts = None
        amount = abs(converted)
        combined_bits |= amount
        nonzero += copies
        if value > 0:
            positive += amount * copies
            least_positive = amount if least_positive is None else min(least_positive, amount)
        else:
            negative += amount * copies
            least_negative = amount if least_negative is None else min(least_negative, amount)

    scale = (combined_bits & -combined_bits) or 1
    # Erase zero leaves from the sum tree (their presence still counts for
    # division). For a single sign, every proper subtree omits at least the
    # least magnitude. With both signs, the whole positive or negative side
    # can be a proper subtree. The root may round once in either plan.
    upper = (positive - (least_positive or 0) if not negative else positive) // scale
    lower = (negative - (least_negative or 0) if not positive else negative) // scale
    method = extrema = None
    members = count if subbag_row_limit is None else min(count, subbag_row_limit)
    if members < 1 << 64:
        if nonzero <= 2:
            method = "at_most_two_nonzero"
        elif max(upper, lower) <= 1 << 53:
            method = "proper_subtotal_bound"
        elif counts is not None:
            method, extrema = _stable_reductions(counts, count - nonzero, subbag_row_limit)
    result = {"input_condition": AVG_INPUT_CONDITION, "source_type": source_type, "nonnull_count": count, "nonzero_count": nonzero,
              "scale": scale, "max_proper_positive_units": upper, "max_proper_negative_units": lower,
              "admitted": method is not None, "method": method}
    if check_subbags:
        # All other certificates already cover deletions up to the requested
        # ceiling. Rounding just the full group's mean needs a separate check
        # for every subbag, including its possible zero-valued inputs.
        if method == "stable_group_mean":
            subbag_method, _ = _stable_reductions(counts, count - nonzero, count)
            result["subbags_stable"] = subbag_method is not None
        else:
            result["subbags_stable"] = method is not None
    if compare_reductions and 0 < count < 1 << 64:
        result["reductions"] = _compare_reductions(counts, count)
        if extrema is not None and subbag_row_limit is None:
            low, high = extrema
            result["attainable_extrema"] = {
                "min_sum": low, "max_sum": high,
                "min_mean_hex": (float(low) / float(count)).hex(), "max_mean_hex": (float(high) / float(count)).hex(),
            }
    return result


def _compare_reductions(counts, count):
    # A balanced tree of 2**k copies of the same converted integer doubles
    # exactly at each level. Keep the two-leaf block split to also exercise
    # absorption of each individual addend near a precision boundary.
    blocks = []
    for value, copies in counts.items():
        for bit in range(copies.bit_length()):
            if copies & (1 << bit):
                blocks.extend((value, value) if bit == 1 else (value << bit,))
    blocks.sort(key=lambda x: (abs(x), x))
    orders = (("ascending_magnitude", blocks), ("descending_magnitude", reversed(blocks)))
    if count == 5 and len(counts) == 1 and next(iter(counts.values())) == count:
        # Five equal leaves have only two final splits. Four copies
        # double exactly twice, but three can round before the merge.
        value = next(iter(counts))
        orders = (("four_plus_one", (4 * value, value)),
                  ("three_plus_two", (rounded_integer(3 * value), 2 * value)))
    examples = []
    for order, terms in orders:
        total = 0
        for term in terms:
            total = rounded_integer(total + term)
        mean = float(total) / float(count)
        examples.append({"order": order, "rounded_sum": total, "mean_hex": mean.hex(), "mean": mean})
    return {"different_means": examples[0]["mean_hex"] != examples[1]["mean_hex"], "examples": examples}
