"""Ground binary64 operations used only to confirm a proposed witness.

The encoder supplies the primitive identities. Discovery may request this
fixed set of equations but cannot supply arbitrary facts. No equivalence
proof uses this module to restrict the primitive functions.
"""

from itertools import permutations
from operator import add, mul, sub, truediv

from . import smt
from .floating import Binary64, INTEGER_PRECISION_LIMIT, Primitives, ZERO, exact_bits, is_nan
from .integral_variance import rounded_sqrt
from .types import integer_bounds


DEVIATION_PAIR = (-1, 3)
REPEATED_MEASURES = (-2, -2, 4)
REPEATED_MEAN_INPUT = (INTEGER_PRECISION_LIMIT + 1) // 3
UNIT_COEFFICIENT_PAIR = (38_613_965, 225_058_681)
INTEGERS = (0, 1, 2, 4)
OPERANDS = (*INTEGERS, 0.5)
FRACTIONS = (-1.5, -0.5, 0.5, 1.5)
ROUNDING_RESULTS = {"floor": (-2, -1, 0, 1), "ceil": (-1, -0.0, 1, 2), "trunc": (-1, -0.0, 0, 1)}


def _deviation_operations():
    """Ground calls for every two-row prefix of the integer samples.

    The second pair has p = 131836323, q = 93222358, p² - 2q² = 1.
    Its mean p and correctly rounded sqrt(2q²) coincide. The repeated
    triple has ordinary mean zero and distinct mean one. Its last
    update takes M2 from 0 or 18 to 24.
    """
    for sample in (DEVIATION_PAIR, UNIT_COEFFICIENT_PAIR, REPEATED_MEASURES):
        for a, b, *tail in permutations(sample):
            delta = b - a
            square = delta**2
            mean = (a + b) // 2
            m2 = square // 2
            yield "sub", b, a
            yield "div", delta, 2
            yield "add", a, delta // 2
            yield "mul", delta, delta
            yield "mul", a, 1
            yield "add", a, b
            yield "div", a + b, 2
            yield "mul", square, 1
            yield "div", square, 2
            yield "add", 0, m2
            if tail:
                # Cover either direction of a merge with the last row,
                # as well as a sequential update. No later mean is used.
                last, = tail
                square = (last - mean)**2
                yield "sub", last, mean
                yield "sub", mean, last
                for d in (last - mean, mean - last):
                    yield "mul", d, d
                yield "mul", square, 1
                yield "mul", square, 2
                yield "mul", 2 * square, 1
                yield "div", 2 * square, 3
                yield "add", m2, 0
                yield "add", m2, 2 * square // 3
                m2 += 2 * square // 3
            variance = m2 // (len(sample) - 1)
            yield "div", m2, len(sample) - 1
            yield "sqrt", variance
            distinct = set(sample)
            yield "div", rounded_sqrt(float(variance)), sum(distinct) // len(distinct)
    yield "add", 1, 2
    yield "add", 2, 1
    yield "sub", 3, 1
    yield "div", 0, 3


def _deviation_facts(functions: dict[str, smt.Function]) -> smt.Term:
    """Only exact binary operations on finite inputs and checked square roots."""
    arithmetic = {"add": add, "sub": sub, "mul": mul, "div": truediv, "sqrt": rounded_sqrt}
    if not arithmetic.keys() <= functions.keys():
        return smt.TRUE
    facts = []
    inputs = (*DEVIATION_PAIR, *UNIT_COEFFICIENT_PAIR, *REPEATED_MEASURES, sum(UNIT_COEFFICIENT_PAIR))
    for name, function in functions.items():
        if name.startswith("from_Int"):
            low, high = integer_bounds(name.removeprefix("from_"))
            for value in inputs:
                if low <= value < high:
                    facts.append(smt.eq(function(smt.int_value(value)), exact_bits(value)))
    for op, *args in dict.fromkeys(_deviation_operations()):
        result = arithmetic[op](*map(float, args))
        call = functions[op](*(exact_bits(v) for v in args))
        facts.append(smt.eq(call, exact_bits(result)))
    return smt.and_(*facts)


def replay_facts(primitives: Primitives) -> smt.Term:
    """Only for disjointness replay. Never assume these facts in a proof.

    The integer conversion boundary uses ties to even. Arithmetic samples
    use exact finite results or a checked square root, with positive zero for
    cancellation and fmod. Floor, ceil and trunc retain signed zero. The one
    composed call preserves the NaN classification without fixing its bits.
    """
    facts = []
    for name, function in primitives:
        if name.startswith("from_"):
            for x in INTEGERS:
                facts.append(smt.eq(function(smt.int_value(x)), exact_bits(x)))
            if name in {"from_Int64", "from_Uint64"}:
                # The first binade with spacing two. Consecutive integers
                # can join to the same Double without being equal to each
                # other. Both halfway cases round to the even significand.
                base = INTEGER_PRECISION_LIMIT
                x = REPEATED_MEAN_INPUT
                facts.append(smt.eq(function(smt.int_value(x)), exact_bits(x)))
                for sign in ((1, -1) if name == "from_Int64" else (1,)):
                    for delta, rounded in enumerate((0, 0, 2, 4, 4)):
                        argument = smt.int_value(sign * (base + delta))
                        facts.append(smt.eq(function(argument), exact_bits(sign * (base + rounded))))
        elif name == "sqrt":
            for x in (0, 1, 2):
                facts.append(smt.eq(function(exact_bits(x * x)), exact_bits(x)))
        elif name == "round":
            # Math::Round uses floor(x / 10^p + 0.5) * 10^p, so ties go
            # toward positive infinity and -0 becomes +0.
            for x, result in zip(FRACTIONS, (-1, 0, 1, 2), strict=True):
                facts.append(smt.eq(function(exact_bits(x), smt.ZERO), exact_bits(result)))
            for x in (-0.0, *INTEGERS):
                facts.append(smt.eq(function(exact_bits(x), smt.ZERO), exact_bits(abs(x))))
            # These inputs are half-integers in [-1.5, 4]. Rounding to
            # hundredths recovers the input (with positive zero). Rounding
            # with any positive shift in the sample gives positive zero.
            for x in (*FRACTIONS, -0.0, *INTEGERS):
                bits = exact_bits(x)
                facts.append(smt.eq(function(bits, smt.int_value(-2)), exact_bits(x or 0)))
                for precision in (1, 2, 4):
                    facts.append(smt.eq(function(bits, smt.int_value(precision)), ZERO.bits))
        elif name in ROUNDING_RESULTS:
            for x, result in zip(FRACTIONS, ROUNDING_RESULTS[name]):
                facts.append(smt.eq(function(exact_bits(x)), exact_bits(result)))
            for x in (-0.0, *INTEGERS):
                facts.append(smt.eq(function(exact_bits(x)), exact_bits(x)))
        elif name in {"add", "sub", "mul", "div", "fmod"}:
            for x in OPERANDS:
                for y in OPERANDS:
                    result = function(exact_bits(x), exact_bits(y))
                    if y == 0 and name in {"div", "fmod"}:
                        if name == "div" and x != 0:
                            facts.append(smt.eq(result, smt.int_value(Binary64.infinity)))
                        else:
                            facts.append(is_nan(Binary64(result)))
                        continue
                    if name == "div":
                        value = x / y
                    elif name == "fmod":
                        value = x % y
                    else:
                        value = {"add": x + y, "sub": x - y, "mul": x * y}[name]
                    facts.append(smt.eq(result, exact_bits(value)))
    functions = dict(primitives)
    if {"add", "div", "from_Uint64"} <= functions.keys():
        # All trees on (1, 1, 4) and on its distinct set have exact
        # intermediates. Complete just the missing calls for 6/3 and
        # 5/2, without assigning values to unrelated divisions by 3.
        facts.append(smt.eq(functions["from_Uint64"](smt.int_value(3)), exact_bits(3)))
        # With three copies of x every proper sum is exact. The conversion
        # above rounds 3*x = 2^53+1 to 2^53. The quotient x-1/3 is closer
        # to x-1/2 than to x on this binade's half-integer grid.
        facts.append(smt.eq(functions["div"](exact_bits(INTEGER_PRECISION_LIMIT), exact_bits(3)),
                            exact_bits(REPEATED_MEAN_INPUT - 0.5)))
        for x, y in ((1, 5), (5, 1)):
            facts.append(smt.eq(functions["add"](exact_bits(x), exact_bits(y)), exact_bits(6)))
        for x, y in ((5, 2), (6, 3)):
            facts.append(smt.eq(functions["div"](exact_bits(x), exact_bits(y)), exact_bits(x / y)))
        # An integer AVG with exact proper subtotals converts the sum
        # once. The probes (1,1,1), (1,1,4) and (1,2,3) use sums 3 or 6.
        if "from_Int64" in functions:
            for total in (3, 6):
                facts.append(smt.eq(functions["from_Int64"](smt.int_value(total)), exact_bits(total)))
            facts.append(smt.eq(functions["div"](exact_bits(3), exact_bits(3)), exact_bits(1)))
    if "sqrt" in functions and "div" in functions:
        # A singleton Welford state finishes with sqrt(+0 / +0).
        # Two copies of the same small integer instead give sqrt(+0).
        quotient = functions["div"](ZERO.bits, ZERO.bits)
        facts.append(is_nan(Binary64(functions["sqrt"](quotient))))
        facts.append(_deviation_facts(functions))
    return smt.and_(*facts)
