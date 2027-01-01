"""IEEE comparisons, binary64 arithmetic and literal variance state transitions.

Arithmetic primitives are shared deterministic UFs over unsigned IEEE bit
patterns, not real arithmetic and not aggregate-sized black boxes. Bounded
proofs constrain only the payload range. A separate witness replay can
instantiate a few exact calls. Classification and comparisons use bits.

This kernel is for an explicit all-bits floating problem mode, never passive
Double identity tokens. Its arithmetic overapproximation must use a sufficient
all-schedules equality obligation; satisfiability is abstraction ambiguity, not
a runtime counterexample. Callers own NULL skipping, empty states, visitation
and flush/merge schedules. State methods below consume non-NULL values/states.
"""

from __future__ import annotations

from dataclasses import dataclass
import struct

from . import floating_casts, smt
from .types import DOUBLE, FLOAT, integer_bounds


_SIGN = 1 << 63
_LIMIT = 1 << 64
_INFINITY = 0x7FF0000000000000
SEMANTIC_MODE = "binary64_uf_universal_v1"
REPLAY_INTEGERS = (0, 1, 2, 4)
INTEGER_PRECISION_LIMIT = 1 << 53
REPLAY_OPERANDS = (*REPLAY_INTEGERS, 0.5)
REPLAY_FRACTIONS = (-1.5, -0.5, 0.5, 1.5)
ROUNDING_RESULTS = {"floor": (-2, -1, 0, 1), "ceil": (-1, -0.0, 1, 2), "trunc": (-1, -0.0, 0, 1)}
Primitives = tuple[tuple[str, smt.Function], ...]


@dataclass(frozen=True, slots=True)
class Binary64:
    bits: smt.Term
    sign = _SIGN
    infinity = _INFINITY

    def __post_init__(self) -> None:
        if not isinstance(self.bits, smt.Term) or self.bits.sort != smt.INT:
            raise smt.SmtError("binary64 payload must have integer sort")
        if self.bits.operation == "int" and not 0 <= self.bits.atom < _LIMIT:
            raise smt.SmtError("binary64 payload must be an unsigned 64-bit pattern")


@dataclass(frozen=True, slots=True)
class Binary32:
    """Keep the original payload for results, including the sign of zero and NaN bits."""

    bits: smt.Term
    sign = 1 << 31
    infinity = 0x7F800000

    def __post_init__(self) -> None:
        if not isinstance(self.bits, smt.Term) or self.bits.sort != smt.INT:
            raise smt.SmtError("binary32 payload must have integer sort")
        if self.bits.operation == "int" and not 0 <= self.bits.atom < 1 << 32:
            raise smt.SmtError("binary32 payload must be an unsigned 32-bit pattern")


Operand = Binary32 | Binary64


def operand(dtype: str, bits: smt.Term) -> Operand:
    if dtype == FLOAT:
        return Binary32(bits)
    if dtype == DOUBLE:
        return Binary64(bits)
    raise smt.SmtError(f"{dtype} is not a floating operand")


def literal_bits(bits: int) -> Binary64:
    if type(bits) is not int or not 0 <= bits < _LIMIT:
        raise smt.SmtError("binary64 literal must be an unsigned 64-bit pattern")
    return Binary64(smt.int_value(bits))


ZERO = literal_bits(0)
ONE = literal_bits(0x3FF0000000000000)


def domain(value: Operand) -> smt.Term:
    return smt.and_(smt.not_(smt.lt(value.bits, smt.ZERO)), smt.lt(value.bits, smt.int_value(2 * value.sign)))


def is_nan(value: Operand) -> smt.Term:
    # Within either sign half, precisely the payloads above that
    # sign's infinity have a nonzero fraction and an all-ones exponent.
    return smt.ite(smt.lt(value.bits, smt.int_value(value.sign)),
                   smt.lt(smt.int_value(value.infinity), value.bits),
                   smt.lt(smt.int_value(value.sign + value.infinity), value.bits))


def absolute(value: Binary64) -> Binary64:
    """Clear just the sign bit, preserving all NaN payload bits."""
    sign = smt.int_value(_SIGN)
    return Binary64(smt.ite(smt.lt(value.bits, sign), value.bits, smt.sub(value.bits, sign)))


def negate(value: Binary64) -> Binary64:
    """Toggle the sign bit even for zero, infinity and NaN."""
    sign = smt.int_value(_SIGN)
    return Binary64(smt.ite(smt.lt(value.bits, sign), smt.add(value.bits, sign), smt.sub(value.bits, sign)))


def is_infinite(value: Binary64) -> smt.Term:
    return smt.eq(absolute(value).bits, smt.int_value(_INFINITY))


def is_finite(value: Binary64) -> smt.Term:
    return smt.lt(absolute(value).bits, smt.int_value(_INFINITY))


def exact_bits(value: int | float, dtype: str = DOUBLE) -> smt.Term:
    """Encode an exactly representable replay constant as unsigned bits."""
    layout = {DOUBLE: ">d", FLOAT: ">f"}[dtype]
    return smt.int_value(int.from_bytes(struct.pack(layout, value), "big"))


def to_integer(value: Binary64, target: str) -> tuple[smt.Term, smt.Term]:
    """Return MiniKQL TFloatToIntegralImpl's success flag and truncated integer."""
    bounds = integer_bounds(target)
    if bounds is None:
        raise smt.SmtError("binary64 narrowing requires an integer target")
    low, end = bounds
    negative = smt.not_(smt.lt(value.bits, smt.int_value(_SIGN)))
    magnitude = absolute(value).bits
    fraction_unit = 1 << 52
    # Finite positive payloads are ordered by magnitude. Check the original
    # number against the inclusive endpoints *before* truncation. For 64-bit
    # targets the largest allowed Double is one ULP below the power of two.
    maximum = end - max(1, end >> 53)
    positive_ok = smt.not_(smt.lt(exact_bits(maximum), magnitude))
    # Zero and subnormals convert to zero even with an unsigned destination.
    negative_ok = (smt.not_(smt.lt(exact_bits(-low), magnitude)) if low < 0
                   else smt.lt(magnitude, smt.int_value(fraction_unit)))
    valid = smt.ite(negative, negative_ok, positive_ok)

    # A normal has magnitude (2^52 + fraction) * 2^(exponent - 1023 - 52).
    # Put the leading one at bit 63. For magnitudes >= 1 in range,
    # truncation now needs a right shift of 0..63. Compose its six bits
    # with division by constants to stay in linear integer arithmetic.
    exponent = smt.div(magnitude, fraction_unit)
    whole = smt.add(smt.int_value(1 << 63), smt.mul(smt.mod(magnitude, fraction_unit), smt.int_value(1 << 11)))
    shift = smt.sub(smt.int_value(1023 + 63), exponent)
    for step in (32, 16, 8, 4, 2, 1):
        skip = smt.lt(shift, smt.int_value(step))
        whole = smt.ite(skip, whole, smt.div(whole, 1 << step))
        shift = smt.ite(skip, shift, smt.sub(shift, smt.int_value(step)))
    whole = smt.ite(smt.lt(magnitude, ONE.bits), smt.ZERO, whole)
    return valid, smt.ite(negative, smt.sub(smt.ZERO, whole), whole)


def replay_facts(primitives: Primitives) -> smt.Term:
    """Only for disjointness replay. Never assume these facts in a proof.

    The integer conversion boundary uses ties to even. Arithmetic samples
    have exactly representable finite results, with positive zero for
    cancellation and fmod. Floor, ceil and trunc retain signed zero. The one
    composed call preserves the NaN classification without fixing its bits.
    """
    facts = []
    for name, function in primitives:
        if name.startswith("from_"):
            for x in REPLAY_INTEGERS:
                facts.append(smt.eq(function(smt.int_value(x)), exact_bits(x)))
            if name in {"from_Int64", "from_Uint64"}:
                # The first binade with spacing two. Consecutive integers
                # can join to the same Double without being equal to each
                # other. Both halfway cases round to the even significand.
                base = INTEGER_PRECISION_LIMIT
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
            for x, result in zip(REPLAY_FRACTIONS, (-1, 0, 1, 2), strict=True):
                facts.append(smt.eq(function(exact_bits(x), smt.ZERO), exact_bits(result)))
            for x in (-0.0, *REPLAY_INTEGERS):
                facts.append(smt.eq(function(exact_bits(x), smt.ZERO), exact_bits(abs(x))))
            # These inputs are half-integers in [-1.5, 4]. Rounding to
            # hundredths recovers the input (with positive zero). Rounding
            # with any positive shift in the sample gives positive zero.
            for x in (*REPLAY_FRACTIONS, -0.0, *REPLAY_INTEGERS):
                bits = exact_bits(x)
                facts.append(smt.eq(function(bits, smt.int_value(-2)), exact_bits(x or 0)))
                for precision in (1, 2, 4):
                    facts.append(smt.eq(function(bits, smt.int_value(precision)), ZERO.bits))
        elif name in ROUNDING_RESULTS:
            for x, result in zip(REPLAY_FRACTIONS, ROUNDING_RESULTS[name]):
                facts.append(smt.eq(function(exact_bits(x)), exact_bits(result)))
            for x in (-0.0, *REPLAY_INTEGERS):
                facts.append(smt.eq(function(exact_bits(x)), exact_bits(x)))
        elif name in {"add", "sub", "mul", "div", "fmod"}:
            for x in REPLAY_OPERANDS:
                for y in REPLAY_OPERANDS:
                    result = function(exact_bits(x), exact_bits(y))
                    if y == 0 and name in {"div", "fmod"}:
                        if name == "div" and x != 0:
                            facts.append(smt.eq(result, smt.int_value(_INFINITY)))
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
    return smt.and_(*facts)


def _order_key(value: Operand) -> smt.Term:
    # An admitted negative payload is sign + magnitude. Subtraction
    # reverses the magnitude order and maps both signed zeros to zero.
    sign = smt.int_value(value.sign)
    return smt.ite(smt.lt(value.bits, sign), value.bits, smt.sub(sign, value.bits))


def hash_key(value: Operand) -> smt.Term:
    """Identity of a HashV2 input class, preserving the original row's bits."""
    # Row and block DQ both use NUdf::GetFloatHash. NaNs share a
    # sentinel, and std::hash<T> agrees on the two signs of zero.
    # A symbolic router can still collide on any two different keys.
    return smt.ite(is_nan(value), smt.int_value(2 * value.sign), _order_key(value))


def _widen_for_comparison(value: Binary32) -> Binary64:
    """Map all Float values to their exact Double comparison class.

    The result is private to comparison. The conversion of a signaling
    NaN can change its payload, so do not project or hash these bits.
    """
    negative = smt.not_(smt.lt(value.bits, smt.int_value(value.sign)))
    raw = smt.ite(negative, smt.sub(value.bits, smt.int_value(value.sign)), value.bits)
    # Normal numbers need the bias adjustment and 29 extra fraction bits.
    normal = smt.mul(smt.add(raw, smt.int_value((1023 - 127) << 23)), smt.int_value(1 << 29))
    special = smt.add(smt.int_value(_INFINITY), smt.sub(raw, smt.int_value(value.infinity)))
    # A subnormal m * 2^-149 with leading bit j is normal in Double.
    # Its biased exponent is 1023 + j - 149. Remove the implicit one.
    small = smt.ZERO
    for j in range(23):
        magnitude = smt.add(smt.int_value((1023 + j - 149 - 1) << 52), smt.mul(raw, smt.int_value(1 << (52 - j))))
        small = smt.ite(smt.lt(raw, smt.int_value(1 << j)), small, magnitude)
    large = smt.ite(smt.lt(raw, smt.int_value(value.infinity)), normal, special)
    magnitude = smt.ite(smt.lt(raw, smt.int_value(1 << 23)), small, large)
    return Binary64(smt.ite(negative, smt.add(magnitude, smt.int_value(_SIGN)), magnitude))


def comparison_pair(left: Operand, right: Operand) -> tuple[Operand, Operand]:
    if type(left) is type(right):
        return left, right
    if isinstance(left, Binary32):
        return _widen_for_comparison(left), right
    return left, _widen_for_comparison(right)


def _order_keys(left: Operand, right: Operand) -> tuple[smt.Term, smt.Term]:
    # Only the ordering needs aligned magnitudes. Classify NaNs directly
    # on the source payloads so the solver need not invert the widening.
    a, b = comparison_pair(left, right)
    return _order_key(a), _order_key(b)


def equal(left: Operand, right: Operand) -> smt.Term:
    """Ordinary SQL equality: NaNs differ, signed zeros compare equal."""
    return smt.and_(smt.not_(is_nan(left)), smt.not_(is_nan(right)), smt.eq(*_order_keys(left, right)))


def _narrow_non_nan(value: Binary64) -> Binary32:
    magnitude = floating_casts.narrow_magnitude(absolute(value).bits)
    sign = smt.ite(smt.lt(value.bits, smt.int_value(value.sign)), smt.ZERO, smt.int_value(Binary32.sign))
    return Binary32(smt.add(magnitude, sign))


def equal_via_float(left: Operand, right: Operand) -> smt.Term:
    """Share the exact narrowing and round-trip test with a StrictCast.

    A Double equal to a Float is representable in binary32. Its rounded
    value must equal both operands. Conversely those two equalities imply
    the original comparison, including infinities and both signs of zero.
    The Double comparison rejects NaN regardless of the narrowed bits.
    """
    if type(left) is type(right):
        return equal(left, right)
    small, large = (left, right) if isinstance(left, Binary32) else (right, left)
    candidate = _narrow_non_nan(large)
    return smt.and_(equal(small, candidate), equal(large, candidate))


def aggregate_equal(left: Operand, right: Operand) -> smt.Term:
    """MiniKQL AggrEquals groups both signs of zero and all NaN payloads."""
    if type(left) is type(right) and left.bits == right.bits:
        return smt.TRUE
    return smt.or_(smt.eq(*_order_keys(left, right)), smt.and_(is_nan(left), is_nan(right)))


def less(left: Operand, right: Operand) -> smt.Term:
    return smt.and_(smt.not_(is_nan(left)), smt.not_(is_nan(right)), smt.lt(*_order_keys(left, right)))


def aggregate_less(left: Operand, right: Operand) -> smt.Term:
    """MiniKQL AggrLess: every NaN is a peer, after every non-NaN."""
    return smt.and_(smt.not_(is_nan(left)), smt.or_(is_nan(right), less(left, right)))


@dataclass(frozen=True, slots=True)
class VarianceState:
    mean: Binary64
    count: Binary64
    m2: Binary64

    def __post_init__(self) -> None:
        if not all(isinstance(value, Binary64) for value in (self.mean, self.count, self.m2)):
            raise smt.SmtError("binary64 variance state requires three bit payloads")


@dataclass(frozen=True, slots=True)
class AverageState:
    """Unfinalized binary64 sum and exact number of contributing inputs."""
    total: Binary64
    count: smt.Term

    def __post_init__(self) -> None:
        if not isinstance(self.total, Binary64) or not isinstance(self.count, smt.Term) or self.count.sort != smt.INT:
            raise smt.SmtError("binary64 average state requires a bit payload and an integer count")


State = VarianceState | AverageState


def state_terms(state: State) -> tuple[smt.Term, ...]:
    if isinstance(state, VarianceState):
        return state.mean.bits, state.count.bits, state.m2.bits
    if isinstance(state, AverageState):
        return state.total.bits, state.count
    raise smt.SmtError("unknown binary64 physical state layout")


def unpack_state(kind: type[State], fields: tuple[smt.Term, ...]) -> State:
    if kind is VarianceState and len(fields) == 3:
        return VarianceState(*(Binary64(bits) for bits in fields))
    if kind is AverageState and len(fields) == 2:
        return AverageState(Binary64(fields[0]), fields[1])
    raise smt.SmtError("invalid binary64 physical state layout")


class Kernel:
    """One primitive identity registry shared by every root and side."""

    def __init__(self, script: smt.Script) -> None:
        self.script = script
        self._functions: dict[str, smt.Function] = {}
        self._bounded: set[smt.Term] = set()
        self.integer_destinations: set[tuple[str, str]] = set()

    @property
    def primitives(self) -> Primitives:
        return tuple(self._functions.items())

    def from_bits(self, bits: smt.Term) -> Binary64:
        """Admit a payload supplied by an explicit floating-mode boundary."""
        value = Binary64(bits)
        if bits not in self._bounded:
            self.script.assert_choice_invariant(domain(value))
            self._bounded.add(bits)
        return value

    def _apply(self, operation: str, *arguments: smt.Term) -> Binary64:
        function = self._functions.get(operation)
        if function is None:
            # An arbitrary Int UF modulo 2^64 represents exactly every
            # bit-producing function. Define the normalization once, avoiding
            # a fresh quantified range assertion over each growing state DAG.
            sorts = (smt.INT,) * len(arguments)
            raw = self.script.fresh_function(f"raw_binary64:{operation}", sorts, smt.INT)
            function = self.script.fresh_defined_function(
                f"binary64:{operation}", sorts, smt.INT,
                lambda parameters: smt.mod(raw(*parameters), _LIMIT),
            )
            self._functions[operation] = function
        bits = function(*arguments)
        self._bounded.add(bits)
        return Binary64(bits)

    def from_integer(self, value: smt.Term, scalar_type: str) -> Binary64:
        """Shared abstraction for arithmetic inside reduction trees."""
        if integer_bounds(scalar_type) is None:
            raise smt.SmtError("binary64 conversion requires an admitted integer type")
        return self._apply(f"from_{scalar_type}", value)

    def narrow_integer(self, value: Operand, target: str) -> tuple[smt.Term, smt.Term]:
        """TFloatToIntegralImpl classifies at the *source* width before truncation."""
        self.integer_destinations.add((FLOAT if isinstance(value, Binary32) else DOUBLE, target))
        if isinstance(value, Binary64):
            return to_integer(value, target)
        valid, whole = to_integer(_widen_for_comparison(value), target)
        low, end = integer_bounds(target)
        if low == 0:
            # A negative Float subnormal becomes a normal Double. The
            # original classification returns zero even for an unsigned slot.
            magnitude = smt.mod(value.bits, value.sign)
            valid = smt.or_(valid, smt.lt(magnitude, smt.int_value(1 << 23)))
        if end > 1 << 24:
            # MiniKQL tests against Float(max), rounded UP to the first
            # out-of-range integer for wide targets. No portable integer
            # result exists there. Preserve every nullable typed result,
            # so discovery cannot supply a convenient overflow convention.
            boundary = smt.eq(value.bits, exact_bits(end, FLOAT))
            if boundary != smt.FALSE:
                ok = self._apply(f"float_edge_ok_{target}", value.bits).bits
                bits = self._apply(f"float_edge_value_{target}", value.bits).bits
                any_value = smt.add(smt.int_value(low), smt.mod(bits, end - low))
                valid = smt.ite(boundary, smt.eq(ok, smt.ZERO), valid)
                whole = smt.ite(boundary, any_value, whole)
        return valid, whole

    def convert_width(self, value: Operand) -> Operand:
        """Convert stored bits, leaving only the new NaN payload unspecified."""
        if isinstance(value, Binary32):
            target = Binary64
            converted = _widen_for_comparison(value)
        else:
            target = Binary32
            converted = _narrow_non_nan(value)
        nan = is_nan(value)
        if nan == smt.FALSE:
            return converted
        # A signaling NaN may be quieted. Range over both signs and all
        # nonzero fractions without choosing a target-specific convention.
        choice = self._apply(f"nan_payload_{target.__name__}", value.bits).bits
        count = target.sign - target.infinity - 1
        payload = smt.add(smt.int_value(target.infinity + 1), smt.mod(choice, count),
                          smt.ite(smt.lt(choice, smt.int_value(count)), smt.ZERO, smt.int_value(target.sign)))
        return target(smt.ite(nan, payload, converted.bits))

    def add(self, left: Binary64, right: Binary64) -> Binary64:
        return self._apply("add", left.bits, right.bits)

    def sub(self, left: Binary64, right: Binary64) -> Binary64:
        return self._apply("sub", left.bits, right.bits)

    def mul(self, left: Binary64, right: Binary64) -> Binary64:
        return self._apply("mul", left.bits, right.bits)

    def div(self, left: Binary64, right: Binary64) -> Binary64:
        return self._apply("div", left.bits, right.bits)

    def rem(self, left: Binary64, right: Binary64) -> Binary64:
        # MiniKQL uses fmod. IEEE remainder and integer mod are different functions.
        return self._apply("fmod", left.bits, right.bits)

    def sqrt(self, value: Binary64) -> Binary64:
        return self._apply("sqrt", value.bits)

    def scalar_extremum(self, left: Binary64, right: Binary64, *, maximum: bool) -> Binary64:
        """C fmin/fmax and LLVM minnum/maxnum can differ on exceptional payloads."""
        x, y = _order_key(left), _order_key(right)
        tied_zero_signs = smt.and_(smt.eq(x, y), smt.not_(smt.eq(left.bits, right.bits)))
        ambiguous = smt.or_(is_nan(left), is_nan(right), tied_zero_signs)
        choose_left = smt.lt(y, x) if maximum else smt.lt(x, y)
        exact = smt.ite(choose_left, left.bits, right.bits)
        if ambiguous == smt.FALSE:
            return Binary64(exact)
        other = self._apply("fmax" if maximum else "fmin", left.bits, right.bits)
        return Binary64(smt.ite(ambiguous, other.bits, exact))

    def round_decimal(self, value: Binary64, precision: smt.Term) -> Binary64:
        """One shared deterministic operation over the input bits and effective precision."""
        return self._apply("round", value.bits, precision)

    def round_to_integer(self, operation: str, value: Binary64) -> Binary64:
        """Keep each total rounding function distinct, including on exceptional inputs."""
        if operation not in ROUNDING_RESULTS:
            raise smt.SmtError("unknown binary64 rounding operation")
        return self._apply(operation, value.bits)

    @staticmethod
    def variance_init(value: Binary64) -> VarianceState:
        return VarianceState(value, ONE, ZERO)

    def variance_update(self, state: VarianceState, value: Binary64) -> VarianceState:
        # aggregate.yqls variance_traits_factory_raw; preserve every rounding.
        delta = self.sub(value, state.mean)
        count = self.add(state.count, ONE)
        return VarianceState(
            self.add(state.mean, self.div(delta, count)),
            count,
            self.add(state.m2, self.div(self.mul(self.mul(delta, delta), state.count), count)),
        )

    def variance_merge(self, incoming: VarianceState, state: VarianceState) -> VarianceState:
        # BuildVarianceUpdateComputeFinal: incoming field is operand one.
        delta = self.sub(incoming.mean, state.mean)
        count = self.add(incoming.count, state.count)
        return VarianceState(
            self.div(self.add(self.mul(incoming.mean, incoming.count), self.mul(state.mean, state.count)), count),
            count,
            self.add(self.add(incoming.m2, state.m2), self.div(
                self.mul(self.mul(self.mul(delta, delta), incoming.count), state.count), count,
            )),
        )

    def stddev_sample_finish(self, state: VarianceState) -> Binary64:
        # In particular, the one-row runtime result is non-NULL NaN, not NULL.
        return self.sqrt(self.div(state.m2, self.sub(state.count, ONE)))
