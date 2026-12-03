"""Sufficient input bounds for order-independent native integral AVG."""

from collections import Counter

from .types import INTEGER_TYPES, integer_bounds


def integral_average_input(trait):
    return (trait.function == "avg" and not trait.unwrap and not trait.distinct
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


def _stable_subbag_sums(values):
    """Every subbag must have a single possible binary64 sum."""
    sums = [0] * (1 << len(values))
    for mask in range(1, len(sums)):
        first = mask & -mask
        if mask == first:
            sums[mask] = values[first.bit_length() - 1]
            continue
        # Every binary tree splits at the root. Put the first leaf on
        # the right to visit each unordered bipartition precisely once.
        rest = mask ^ first
        sums[mask] = rounded_integer(sums[first] + sums[rest])
        left = (rest - 1) & rest
        while left:
            if rounded_integer(sums[left] + sums[mask ^ left]) != sums[mask]:
                return False
            left = (left - 1) & rest
    return True


def group_profile(source_type, runs, *, compare_reductions=False):
    """Check a group's (integer or NULL, multiplicity) pairs in one pass."""
    domain = integer_bounds(source_type)
    if domain is None:
        raise ValueError("the AVG source must be an integer type")
    count = nonzero = positive = negative = combined_bits = 0
    least_positive = least_negative = None
    small_values = []
    counts = Counter() if compare_reductions else None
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
        amount = abs(converted)
        combined_bits |= amount
        nonzero += copies
        if small_values is not None:
            if nonzero <= 8:
                small_values.extend([converted] * copies)
            else:
                small_values = None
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
    method = None
    if count < 1 << 64:
        if nonzero <= 2:
            method = "at_most_two_nonzero"
        elif max(upper, lower) <= 1 << 53:
            method = "proper_subtotal_bound"
        elif small_values is not None and _stable_subbag_sums(small_values):
            method = "stable_subbag_sums"
    result = {"source_type": source_type, "nonnull_count": count, "nonzero_count": nonzero,
              "scale": scale, "max_proper_positive_units": upper, "max_proper_negative_units": lower,
              "admitted": method is not None, "method": method}
    if counts is not None and 0 < count < 1 << 64:
        result["reductions"] = _compare_reductions(counts, count)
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
    examples = []
    for order, terms in (("ascending_magnitude", blocks), ("descending_magnitude", reversed(blocks))):
        total = 0
        for term in terms:
            total = rounded_integer(total + term)
        mean = float(total) / float(count)
        examples.append({"order": order, "rounded_sum": total, "mean_hex": mean.hex(), "mean": mean})
    return {"different_means": examples[0]["mean_hex"] != examples[1]["mean_hex"], "examples": examples}
