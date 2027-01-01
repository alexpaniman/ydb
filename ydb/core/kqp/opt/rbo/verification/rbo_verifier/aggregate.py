"""Typed aggregate reductions over an already selected bag of values.

Parallel input tuples are slot-aligned; guards denote membership, including
SQL non-NULL/DISTINCT selection. This module does not select group representatives,
admit plan lineages, allocate choices, or transport row provenance. Partial states and their
headroom/exactness checks are explicit in the SUM/AVG helpers below.
"""

from __future__ import annotations

from dataclasses import replace
from typing import Callable

from . import decimal, floating, smt
from .errors import DecimalAccumulatorLimit, RelationError
from .ir import AggregateTrait
from .types import BOOL, MAX_TIMESTAMP, STRING_TYPES, integer_bounds
from .scalar import (
    DecimalAverageState,
    DecimalSumState,
    IntegralAverageCertificate,
    IntegralAverageState,
    Value,
    date_domain,
    max_selected_text_bytes,
)


GuardedValues = tuple[tuple[smt.Term, Value], ...]
ValueEquality = Callable[[Value, Value], smt.Term]
IntegralAverage = Callable[[smt.Term, smt.Term, smt.Term, str, smt.Term | None], smt.Term]


def variance_value(
    trait: AggregateTrait,
    phase: str,
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
    kernel: floating.Kernel,
) -> Value:
    """Literal Welford fold in the caller's shared visitation/flush segment.

    Empty/all-NULL groups are NULL; a singleton is finalized by the runtime
    divide-and-sqrt operations (a non-NULL NaN, not an invented NULL result).
    A physical final fold consumes the complete incoming three-field state.
    """
    def select(
        guard: smt.Term,
        left: floating.VarianceState,
        right: floating.VarianceState,
    ) -> floating.VarianceState:
        return floating.VarianceState(*(
            floating.Binary64(smt.ite(guard, a, b))
            for a, b in zip(floating.state_terms(left), floating.state_terms(right))
        ))

    state = floating.VarianceState(floating.ZERO, floating.ZERO, floating.ZERO)
    seen = smt.FALSE
    for guard, value in zip(guards, values):
        if guard == smt.FALSE:
            continue
        if phase == "final":
            incoming = value.binary64_state
            if not isinstance(incoming, floating.VarianceState):
                raise RelationError("final stddev_samp requires its complete Welford state")
            updated = incoming if seen == smt.FALSE else kernel.variance_merge(incoming, state)
        else:
            if value.binary64_state is not None or value.average_metadata is not None:
                raise RelationError("stddev_samp raw input cannot contain physical aggregate state")
            # Raw payloads already have their domain at the input boundary.
            # Selecting them by visit order cannot introduce a new bit pattern.
            item = floating.Binary64(value.value) if value.type == "Double" else kernel.from_integer(value.value, value.type)
            incoming = kernel.variance_init(item)
            updated = incoming if seen == smt.FALSE else kernel.variance_update(state, item)
        state = select(guard, select(seen, updated, incoming), state)
        seen = smt.or_(seen, guard)
    return Value(
        trait.output_type,
        smt.not_(seen) if trait.output_nullable else smt.FALSE,
        smt.ZERO if phase == "intermediate" else kernel.stddev_sample_finish(state).bits,
        binary64_state=state if phase == "intermediate" else None,
    )


def non_null_membership(
    values: tuple[Value, ...],
    matches: tuple[smt.Term, ...],
    *,
    distinct: bool,
    equal: ValueEquality,
) -> tuple[smt.Term, ...]:
    """Select non-NULL inputs, retaining the first equal value for DISTINCT.

    The caller admits the DISTINCT pair-construction budget before calling.
    Equality is aggregate equality (not SQL predicate equality).
    """

    non_null = tuple(
        smt.and_(matches[index], smt.not_(value.is_null))
        for index, value in enumerate(values)
    )
    if not distinct:
        return non_null
    return tuple(
        smt.and_(
            guard,
            smt.not_(smt.or_(*(
                smt.and_(non_null[earlier], equal(value, values[earlier]))
                for earlier in range(index)
            ))),
        )
        for index, (guard, value) in enumerate(zip(non_null, values))
    )


def count(guards: tuple[smt.Term, ...]) -> Value:
    # Each explicit slot adds at most one. Even the largest admitted row
    # list fits in Uint64, so this sum already equals the modular count.
    return Value("Uint64", smt.FALSE, smt.add(*(smt.ite(guard, smt.ONE, smt.ZERO) for guard in guards)))


def some(
    trait: AggregateTrait,
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
    ordinals: tuple[smt.Term, ...] | None,
) -> Value:
    """First present non-NULL input in the order shared by all SOME lanes.

    The physical updater and YQL some_traits_factory_raw both keep a present
    state. With an enumerated visit order, row position is already the rank.
    """
    payload = smt.FALSE if trait.output_type == BOOL else smt.ZERO
    best, seen = smt.ZERO, smt.FALSE
    for i, (value, member) in enumerate(zip(values, guards, strict=True)):
        earlier = smt.lt(ordinals[i], best) if ordinals is not None else smt.FALSE
        choose = smt.and_(member, smt.or_(smt.not_(seen), earlier))
        payload = smt.ite(choose, value.value, payload)
        if ordinals is not None:
            best = smt.ite(choose, ordinals[i], best)
        seen = smt.or_(seen, member)
    missing = smt.not_(seen) if trait.output_nullable else smt.FALSE
    # Copy the payload only. No intermediate SUM/AVG state survives selection.
    candidates = [v for v, g in zip(values, guards) if g != smt.FALSE]
    bound = (max((decimal_finite_abs_bound(v) for v in candidates), default=0)
             if decimal.is_type(trait.output_type) else None)
    length = max_selected_text_bytes(candidates) if trait.output_type in STRING_TYPES else None
    return Value(trait.output_type, missing, payload, decimal_finite_abs_bound=bound, max_text_bytes=length)


def floating_extremum(
    trait: AggregateTrait,
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
    preferred: smt.Term,
) -> Value:
    """Keep any payload in the extreme peer class, including signed zeros and NaNs.

    Compute a default representative and prefer the chosen slot when tied.
    A later strict improvement always wins. The selector may point at a
    missing, NULL or non-extreme slot without changing the result class.
    """
    seen, best = smt.FALSE, smt.ZERO
    for index, (guard, value) in enumerate(zip(guards, values, strict=True)):
        if guard == smt.FALSE:
            continue
        x, y = floating.operand(value.type, value.value), floating.operand(trait.output_type, best)
        smaller, larger = floating.aggregate_less(x, y), floating.aggregate_less(y, x)
        better, worse = (smaller, larger) if trait.function == "min" else (larger, smaller)
        chosen = smt.and_(smt.eq(preferred, smt.int_value(index)), smt.not_(worse))
        take = smt.and_(guard, smt.or_(smt.not_(seen), better, chosen))
        best = smt.ite(take, value.value, best)
        seen = smt.or_(seen, guard)
    return Value(trait.output_type, smt.not_(seen) if trait.output_nullable else smt.FALSE, best)


def binary64_total(
    trait: AggregateTrait,
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
    kernel: floating.Kernel,
    merges: tuple[smt.Term, ...],
    reverse: tuple[smt.Term, ...] = (),
    *,
    phase: str = "undefined",
) -> Value:
    """Reduce adjacent partial sums in the chosen order, skipping absent leaves.

    Every ordered binary tree can be reduced by repeatedly picking two adjacent
    siblings. The last merge has no choice. A missing subtree is an identity,
    so a first contribution retains its bits, including negative zero.
    """
    if len(merges) != max(0, len(values) - 2) or len(values) != len(guards):
        raise AssertionError("Double total requires one complete merge schedule")
    if len(reverse) != (max(0, len(values) - 1) if trait.function == "sum" else 0):
        raise AssertionError("Double SUM needs an operand order at every merge")
    if not values:
        empty = floating.AverageState(floating.ZERO, smt.ZERO) if trait.binary64_average and phase == "intermediate" else None
        return Value("Double", smt.TRUE, smt.ZERO, binary64_state=empty)

    def select(condition, left, right):
        return tuple(smt.ite(condition, a, b) for a, b in zip(left, right))

    def combine(left, right, step):
        a, x = left
        b, y = right
        # YQL simple_traits_factory_map updates SUM with (input, state).
        # The RBO sum builder uses (state, input). Allow both orientations
        # without assuming that addition commutes for every NaN payload.
        lhs, rhs = select(reverse[step], (y, x), (x, y)) if reverse else (x, y)
        total = kernel.add(floating.Binary64(lhs), floating.Binary64(rhs)).bits
        return smt.or_(a, b), smt.ite(a, smt.ite(b, total, x), y)

    # As in the Welford fold, no quantified domain assertion is needed for
    # the output of a permutation of already admitted Double payloads.
    if phase == "final" and trait.binary64_average:
        # A partial carries its sum, never its rounded mean. Each input
        # belongs to at most one partial and the count fits in Uint64 at
        # the explicit row bounds. Ignore a padded or all-NULL partial.
        states, counts = [], []
        for value, guard in zip(values, guards):
            part = value.binary64_state
            if not isinstance(part, floating.AverageState):
                raise RelationError("final Double AVG requires a matching sum/count state")
            states.append((guard, part.total.bits))
            counts.append(smt.ite(guard, part.count, smt.ZERO))
        members = smt.add(*counts)
    else:
        if any(value.binary64_state is not None for value in values):
            raise RelationError("Double reduction requires raw inputs")
        states = [(guard, value.value) for guard, value in zip(guards, values)]
        members = count(guards).value if trait.binary64_average else None
    for step, choice in enumerate(merges):
        # Before the pair keep the left slot. After it shift the right
        # slot down by one. Only the chosen index combines both slots.
        reduced = []
        for i, (left, right) in enumerate(zip(states, states[1:])):
            index = smt.int_value(i)
            other = select(smt.lt(index, choice), left, right)
            reduced.append(select(smt.eq(choice, index), combine(left, right, step), other))
        states = reduced
    seen, bits = states[0] if len(states) == 1 else combine(*states, len(merges))
    missing = smt.not_(seen) if trait.output_nullable else smt.FALSE
    if trait.function == "sum":
        return Value("Double", missing, bits)
    if phase == "intermediate":
        state = floating.AverageState(floating.Binary64(bits), members)
        return Value("Double", missing, bits, binary64_state=state)
    denominator = kernel.from_integer(members, "Uint64")
    mean = kernel.div(floating.Binary64(bits), denominator)
    return Value("Double", missing, mean.bits)


def interval_partial(values, guards, source_bound, increment):
    """A physical SUM adds Optional<Interval> at every tree node.

    AggrAdd(NULL,x) returns x. With two inputs there is no intermediate
    overflow followed by another addition. The same holds for a constant
    whose every proper subset fits, independent of task assignment.
    """
    if source_bound <= 2 or (increment is not None and (source_bound - 1) * abs(increment) < MAX_TIMESTAMP):
        return _interval_total(values, guards)
    # When even a pair overflows, the only possible states are NULL
    # (identity) and the literal. Their operation is parity, for every
    # visit order, merge tree and partial flush boundary.
    if increment is not None and 2 * abs(increment) >= MAX_TIMESTAMP:
        even = smt.eq(smt.mod(count(guards).value, 2), smt.ZERO)
        return Value("Interval", even, smt.int_value(increment))
    raise RelationError("Interval SUM can overflow inside an order-dependent partial reduction")


def _interval_total(values, guards):
    # YQL widens to Decimal(35,0) before addition and casts only the
    # final value. A validated physical final consumes at most two
    # non-NULL states per key after local reductions are combined.
    _require_sum_headroom(len(values) * (MAX_TIMESTAMP - 1), "Decimal(35,0)", "Interval sum")
    total = smt.add(*(smt.ite(g, v.value, smt.ZERO) for g, v in zip(guards, values)))
    valid = smt.and_(smt.or_(*guards), date_domain(total, "Interval"))
    return Value("Interval", smt.not_(valid), total)


def reduce(
    trait: AggregateTrait,
    phase: str,
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
    *,
    integral_average: IntegralAverage,
    carry_sum_state: bool = False,
) -> Value:
    """Reduce one selected group; phase describes physical AVG state lanes."""

    if trait.floating_reduction:
        raise RelationError("Double reduction requires its floating schedule")
    if trait.function == "count":
        return count(guards)
    if trait.function in {"max", "min"}:
        return extremum(
            values,
            guards,
            trait.output_type,
            trait.output_nullable,
            maximum=trait.function == "max",
        )
    if trait.function == "sum":
        if trait.output_type == "Interval":
            if phase == "intermediate":
                raise RelationError("partial Interval SUM requires a checked source bound")
            return _interval_total(values, guards)
        if decimal.is_type(trait.output_type):
            return decimal_sum(
                tuple(
                    (guard, value)
                    for guard, value in zip(guards, values)
                    if guard != smt.FALSE
                ),
                trait.output_type,
                trait.output_nullable,
                "Decimal sum",
                carry_state=carry_sum_state,
            )
        total = smt.add(*(
            smt.ite(guard, unwrap_sum(value), smt.ZERO)
            for guard, value in zip(guards, values)
        ))
        return Value(
            trait.output_type,
            smt.not_(smt.or_(*guards))
            if trait.output_nullable and not trait.unwrap else smt.FALSE,
            wrap_sum(total, trait.output_type),
        )
    if trait.function == "avg":
        assert trait.state is not None
        if trait.integral_average:
            return integral_average_value(trait, phase, values, guards, integral_average)
        return decimal_average_value(trait, phase, values, guards)
    raise AssertionError(f"unsupported aggregate function {trait.function!r}")


def extremum(
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
    output_type: str,
    output_nullable: bool,
    *,
    maximum: bool,
) -> Value:
    guarded = tuple(
        (guard, value)
        for guard, value in zip(guards, values)
        if guard != smt.FALSE
    )
    terms = tuple((guard, value.value) for guard, value in guarded)
    is_null = smt.not_(smt.or_(*guards)) if output_nullable else smt.FALSE
    if output_type == "Bool":
        # FALSE < TRUE. NULLs and nonmembers have a false guard.
        payload = (smt.or_(*(smt.and_(guard, bits) for guard, bits in terms)) if maximum else
                   smt.not_(smt.or_(*(smt.and_(guard, smt.not_(bits)) for guard, bits in terms))))
        return Value(output_type, is_null, payload)
    if not decimal.is_type(output_type):
        return Value(output_type, is_null, integral_extremum(terms, maximum=maximum))
    reducer = decimal.aggregate_max if maximum else decimal.aggregate_min
    return Value(
        output_type,
        is_null,
        reducer(terms),
        decimal_finite_abs_bound=max(
            (decimal_finite_abs_bound(value) for _, value in guarded),
            default=0,
        ),
    )


def _literal_sum_interval(value: smt.Term) -> tuple[int, int] | None:
    """Bound a literal/CASE sum without assuming any condition or symbol value.

    ITE takes the union of both value ranges; addition sums their endpoints.
    Unknown leaves fail closed. The local postorder memo handles deep/shared
    payload DAGs without walking Boolean conditions or carrying plan metadata.
    """

    intervals: dict[int, tuple[int, int] | None] = {}
    pending = [value]
    while pending:
        term = pending[-1]
        identity = id(term)
        if identity in intervals:
            pending.pop()
            continue
        if term.sort != smt.INT:
            intervals[identity] = None
        elif term.operation == "int" and type(term.atom) is int:
            intervals[identity] = (term.atom, term.atom)
        elif term.operation in {"ite", "+"}:
            children = term.arguments[1:] if term.operation == "ite" else term.arguments
            missing = [child for child in children if id(child) not in intervals]
            if missing:
                pending.extend(missing)
                continue
            ranges = [intervals[id(child)] for child in children]
            if any(interval is None for interval in ranges):
                intervals[identity] = None
            else:
                known = [interval for interval in ranges if interval is not None]
                intervals[identity] = (
                    (min(low for low, _ in known), max(high for _, high in known))
                    if term.operation == "ite"
                    else (sum(low for low, _ in known), sum(high for _, high in known))
                )
        else:
            intervals[identity] = None
    return intervals[id(value)]


def wrap_sum(value: smt.Term, scalar_type: str) -> smt.Term:
    # Modular wrapping is the identity when the whole raw sum is in range.
    # This is only an encoding simplification: unknown/overflowing intervals
    # retain the original wrap, independently of SQL NULL and row guards.
    if scalar_type in {"Int64", "Uint64"}:
        interval = _literal_sum_interval(value)
        lower = -(1 << 63) if scalar_type == "Int64" else 0
        upper = (1 << (63 if scalar_type == "Int64" else 64)) - 1
        if interval is not None and lower <= interval[0] <= interval[1] <= upper:
            return value
    modulus = 1 << 64
    if scalar_type == "Uint64":
        return smt.mod(value, modulus)
    if scalar_type == "Int64":
        sign = 1 << 63
        return smt.add(
            smt.mod(smt.add(value, smt.int_value(sign)), modulus),
            smt.int_value(-sign),
        )
    raise RelationError(f"sum output type {scalar_type!r} is not modeled")


def integral_extremum(
    guarded_values: tuple[tuple[smt.Term, smt.Term], ...],
    *,
    maximum: bool,
) -> smt.Term:
    """Balanced min/max fold; ties retain the left operand."""

    level = list(guarded_values)
    if not level:
        return smt.ZERO
    while len(level) > 1:
        next_level = []
        for index in range(0, len(level), 2):
            if index + 1 == len(level):
                next_level.append(level[index])
                continue
            left_present, left = level[index]
            right_present, right = level[index + 1]
            right_better = smt.lt(left, right) if maximum else smt.lt(right, left)
            choose_right = smt.and_(
                right_present,
                smt.or_(smt.not_(left_present), right_better),
            )
            next_level.append((
                smt.or_(left_present, right_present),
                smt.ite(choose_right, right, left),
            ))
        level = next_level
    return level[0][1]


def unwrap_sum(value: Value) -> smt.Term:
    """Return a congruent addend for a sum that will wrap modulo 2**64.

    Gathering exclusive task copies selects one partial sum with ITE.
    Either payload can be replaced by its raw sum, since that changes
    the selected integer by a multiple of the modulus. The selector and
    the outer membership guard must still inspect the original values.
    """
    root = value.value
    if value.type not in {"Int64", "Uint64"} or root.operation != "ite":
        return _unwrap_sum_leaf(root, value.type)

    # Visit a shared selection DAG once without recursing down long chains.
    lifted: dict[int, smt.Term] = {}
    pending = [root]
    while pending:
        term = pending[-1]
        if id(term) in lifted:
            pending.pop()
            continue
        if term.operation != "ite":
            lifted[id(term)] = _unwrap_sum_leaf(term, value.type)
            continue
        condition, yes, no = term.arguments
        if id(yes) not in lifted or id(no) not in lifted:
            pending.extend(child for child in (yes, no) if id(child) not in lifted)
            continue
        left, right = lifted[id(yes)], lifted[id(no)]
        lifted[id(term)] = term if left is yes and right is no else smt.ite(condition, left, right)
    return lifted[id(root)]


def _unwrap_sum_leaf(term: smt.Term, scalar_type: str) -> smt.Term:
    """Recognize only the exact modular encoding emitted by wrap_sum."""
    modulus = smt.int_value(1 << 64)
    if (
        scalar_type == "Uint64"
        and term.operation == "mod"
        and term.arguments[1] == modulus
    ):
        return term.arguments[0]
    if scalar_type != "Int64" or term.operation != "+" or len(term.arguments) != 2:
        return term
    sign = smt.int_value(1 << 63)
    wrapped, offset = term.arguments
    if (
        offset != smt.int_value(-(1 << 63))
        or wrapped.operation != "mod"
        or wrapped.arguments[1] != modulus
    ):
        return term
    shifted = wrapped.arguments[0]
    if shifted.operation != "+" or len(shifted.arguments) != 2:
        return term
    raw, shift = shifted.arguments
    return raw if shift == sign else term


def decimal_finite_abs_bound(value: Value) -> int:
    if value.decimal_finite_abs_bound is not None:
        return value.decimal_finite_abs_bound
    decimal_type = decimal.parse_type(value.type)
    if decimal_type is None:
        raise RelationError(f"Decimal sum input type {value.type!r} is not modeled")
    return 10**decimal_type.precision - 1


def _require_sum_headroom(bound: int, output_type: str, operation: str) -> None:
    result_type = decimal.parse_type(output_type)
    assert result_type is not None
    if bound >= 10**result_type.precision:
        raise DecimalAccumulatorLimit(
            f"{operation} may overflow its {output_type} accumulator "
            "within the current bound; non-associative overflow is not modeled"
        )


def decimal_sum(
    guarded_values: GuardedValues,
    output_type: str,
    output_nullable: bool,
    operation: str,
    *,
    carry_state: bool = False,
) -> Value:
    """Reduce a Decimal SUM when no proper subtree can overflow."""

    finite_abs_bound = sum(
        decimal_finite_abs_bound(value) for _guard, value in guarded_values
    )
    last = None
    if finite_abs_bound >= decimal.INF and len(guarded_values) >= 2:
        # The largest bound on any proper subset omits the smallest
        # contribution. Require that subset to fit, then pick this leaf
        # for the only addition that can saturate.
        index = min(range(len(guarded_values)), key=lambda i: decimal_finite_abs_bound(guarded_values[i][1]))
        last = guarded_values[index]
        finite_abs_bound -= decimal_finite_abs_bound(last[1])
        guarded_values = guarded_values[:index] + guarded_values[index + 1:]
    _require_sum_headroom(finite_abs_bound, output_type, operation)
    state = decimal.summarize_sum_with_headroom(
        tuple((guard, value.value) for guard, value in guarded_values),
        output_type,
        finite_abs_bound,
    )
    if last is None:
        return finish_decimal_sum(state, output_nullable, carry_state=carry_state)
    guard, value = last
    # A saturated partial must reach its consumer as a scalar. Never
    # attach an exact-state hint for this branch, even for a split SUM.
    # An empty subtotal has payload zero. A missing last leaf also adds
    # zero. Presence is tracked separately to preserve an all-NULL SUM.
    return Value(
        output_type,
        smt.not_(smt.or_(state.any_non_null, guard)) if output_nullable else smt.FALSE,
        decimal.add(decimal.finish_sum_state(state), smt.ite(guard, value.value, smt.ZERO), output_type),
        decimal_finite_abs_bound=decimal.INF - 1,
    )


def try_combine_decimal_sum(
    guarded_states: tuple[tuple[smt.Term, DecimalSumState], ...],
    output_type: str,
    output_nullable: bool,
) -> Value | None:
    """Combine exact partial states only when their full total fits."""

    finite_abs_bound = sum(state.finite_abs_bound for _guard, state in guarded_states)
    if finite_abs_bound >= decimal.INF:
        # Let the ordinary SUM check the materialized partial values.
        return None
    state = decimal.combine_sum_states_with_headroom(guarded_states, output_type)
    return finish_decimal_sum(state, output_nullable, carry_state=False)


def finish_decimal_sum(
    state: DecimalSumState,
    output_nullable: bool,
    *,
    carry_state: bool,
) -> Value:
    return Value(
        state.sum_type,
        smt.not_(state.any_non_null) if output_nullable else smt.FALSE,
        decimal.finish_sum_state(state),
        decimal_finite_abs_bound=state.finite_abs_bound,
        decimal_sum_state=state if carry_state else None,
    )


def decimal_average_value(
    trait: AggregateTrait,
    phase: str,
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
) -> Value:
    """Translate scalar inputs or final-phase physical sum/count lanes."""

    assert trait.state is not None and trait.state.kind == "decimal"
    partial = None
    contributions: list[tuple[smt.Term, Value]] = []
    count_terms: list[smt.Term] = []
    finite_abs_bound = 0
    count_bound = 0
    for guard, value in zip(guards, values):
        if guard == smt.FALSE:
            continue
        if phase == "final":
            state = value.average_metadata
            if (
                not isinstance(state, DecimalAverageState)
                or state.sum_type != trait.state.sum_type
            ):
                raise RelationError(
                    "final avg input does not carry its validated "
                    "intermediate Decimal state"
                )
            partial = state
            contributions.append((guard, Value(
                state.sum_type, smt.FALSE, state.sum, decimal_finite_abs_bound=state.finite_abs_bound,
            )))
            finite_abs_bound += state.finite_abs_bound
            count_bound += state.count_bound
            count_terms.append(smt.ite(guard, state.count, smt.ZERO))
        else:
            contributions.append((guard, value))
            finite_abs_bound += decimal_finite_abs_bound(value)
            count_bound += 1
            count_terms.append(smt.ite(guard, smt.ONE, smt.ZERO))
    if partial is not None and len(contributions) == 1 and trait.state.count_type == "Uint64":
        return _finish_single_decimal_partial(trait, contributions[0][0], partial)
    if finite_abs_bound >= decimal.INF:
        # SUM proves every proper subtotal fits and materializes the last
        # addition, including saturation. A following phase receives the
        # actual sum (possibly infinite) and count, never a recipe that
        # recomputes an unsaturated total from these inputs.
        total = decimal_sum(tuple(contributions), trait.state.sum_type, False, "Decimal avg sum")
        bound = decimal_finite_abs_bound(total)
        _check_decimal_average_bounds(bound, trait.state.sum_type, count_bound, "Decimal avg")
        state = DecimalAverageState(trait.state.sum_type, total.value, smt.add(*count_terms), bound, count_bound)
        return _decimal_average_result(
            state, count_type=trait.state.count_type, output_type=trait.output_type,
            output_nullable=trait.output_nullable, carry_state=phase == "intermediate", guard=smt.TRUE,
        )
    return finish_decimal_average(
        tuple((guard, value.value) for guard, value in contributions),
        tuple(count_terms),
        sum_type=trait.state.sum_type,
        count_type=trait.state.count_type,
        output_type=trait.output_type,
        output_nullable=trait.output_nullable,
        finite_abs_bound=finite_abs_bound,
        count_bound=count_bound,
        carry_state=phase == "intermediate",
        operation="Decimal avg",
    )


def _divide_decimal_average(
    total: smt.Term,
    count: smt.Term,
    sum_type: str,
    count_type: str,
    count_bound: int,
) -> smt.Term:
    """Use constant divisors inside the independently derived count bound.

    Counts are sums of guarded ones or certified partial counts, so every
    reachable count is an integer in [0, count_bound]. Enumerating a small
    range avoids nonlinear symbolic division without changing Decimal's
    rounding or special values. Larger groups retain the general encoder.
    """
    if not 0 <= count_bound <= 8:
        return decimal.divide(total, count, sum_type, count_type)
    result = decimal.divide(total, smt.ZERO, sum_type, count_type)
    for divisor in range(1, count_bound + 1):
        result = smt.ite(
            smt.eq(count, smt.int_value(divisor)),
            decimal.divide(total, smt.int_value(divisor), sum_type, count_type),
            result,
        )
    return result


def _decimal_average_by_membership(
    guarded_sums: tuple[tuple[smt.Term, smt.Term], ...],
    sum_type: str,
    output_type: str,
    finite_abs_bound: int,
) -> smt.Term:
    """Share the same rounded value across different lookups of a small group.

    Every selected slot contributes exactly one to the count. Branching on
    membership before arithmetic lets equal selections reuse the entire
    calculation, including the final cast, even when their guards differ.
    The caller limits the tree to eight leaves and checks sum headroom.
    """
    def select(index: int, members: tuple[tuple[smt.Term, smt.Term], ...]) -> smt.Term:
        if index < len(guarded_sums):
            guard, value = guarded_sums[index]
            return smt.ite(
                guard,
                select(index + 1, (*members, (smt.TRUE, value))),
                select(index + 1, members),
            )
        total = decimal.sum_with_headroom(members, sum_type, finite_abs_bound)
        # A singleton sum is in range or a Decimal special, all fixed by
        # division by one. The empty selection still uses the normal 0/0.
        quotient = total if len(members) == 1 else decimal.divide(
            total, smt.int_value(len(members)), sum_type, "Uint64",
        )
        return decimal.narrow_same_scale(quotient, sum_type, output_type)

    return select(0, ())


def _check_decimal_average_bounds(
    finite_abs_bound: int, sum_type: str, count_bound: int, operation: str,
) -> None:
    _require_sum_headroom(finite_abs_bound, sum_type, f"{operation} sum")
    if count_bound >= 1 << 64:
        raise RelationError(
            f"{operation} count may wrap its Uint64 accumulator "
            "within the current bound"
        )


def _finish_single_decimal_partial(
    trait: AggregateTrait, guard: smt.Term, state: DecimalAverageState,
) -> Value:
    """Finalize the only possible partial, including a NULL-padded UNION.

    With the guard set the validated sum/count are unchanged, including
    Decimal specials. Otherwise the state is (0, 0). Keep the guard outside
    the division so a direct AVG can share the same arithmetic.
    """
    _check_decimal_average_bounds(state.finite_abs_bound, state.sum_type, state.count_bound, "Decimal avg")
    decimal.validate_sum_headroom(state.sum_type, state.finite_abs_bound)
    inputs = state.unit_inputs
    if inputs and not (
        2 <= len(inputs) <= 3
        and len(inputs) <= state.count_bound
        and smt.add(*(smt.ite(g, smt.ONE, smt.ZERO) for g, _ in inputs)) == state.count
        and decimal.sum_with_headroom(inputs, state.sum_type, state.finite_abs_bound) == state.sum
    ):
        state = replace(state, unit_inputs=())
    return _decimal_average_result(
        state, count_type="Uint64", output_type=trait.output_type,
        output_nullable=trait.output_nullable, carry_state=False, guard=guard,
    )


def finish_decimal_average(
    guarded_sums: tuple[tuple[smt.Term, smt.Term], ...],
    count_terms: tuple[smt.Term, ...],
    *,
    sum_type: str,
    count_type: str,
    output_type: str,
    output_nullable: bool,
    finite_abs_bound: int,
    count_bound: int,
    carry_state: bool,
    operation: str,
) -> Value:
    """Finish exact Decimal AVG after checking both accumulator bounds."""

    if len(guarded_sums) != len(count_terms):
        raise AssertionError("Decimal average sum/count contributions disagree")
    _check_decimal_average_bounds(finite_abs_bound, sum_type, count_bound, operation)
    total = decimal.sum_with_headroom(guarded_sums, sum_type, finite_abs_bound)
    count = smt.add(*count_terms)
    # A final-phase partial can contribute several rows. Require the exact
    # guarded unit count for each sum before using membership as a divisor.
    by_membership = (
        2 <= len(guarded_sums) <= 3
        and count_type == "Uint64"
        and all(
            term == smt.ite(guard, smt.ONE, smt.ZERO)
            for (guard, _), term in zip(guarded_sums, count_terms)
        )
    )
    state = DecimalAverageState(
        sum_type, total, count, finite_abs_bound, count_bound,
        unit_inputs=guarded_sums if by_membership else (),
    )
    return _decimal_average_result(
        state, count_type=count_type, output_type=output_type,
        output_nullable=output_nullable, carry_state=carry_state, guard=smt.TRUE,
    )


def _decimal_average_result(
    state: DecimalAverageState,
    *,
    count_type: str,
    output_type: str,
    output_nullable: bool,
    carry_state: bool,
    guard: smt.Term,
) -> Value:
    """Round a validated accumulator. An excluded partial contributes 0/0."""
    assert not carry_state or guard == smt.TRUE
    result = decimal.parse_type(output_type)
    assert result is not None
    if state.unit_inputs:
        average = _decimal_average_by_membership(
            state.unit_inputs, state.sum_type, output_type, state.finite_abs_bound,
        )
        empty = smt.not_(smt.or_(*(g for g, _ in state.unit_inputs)))
    else:
        average = decimal.narrow_same_scale(
            _divide_decimal_average(state.sum, state.count, state.sum_type, count_type, state.count_bound),
            state.sum_type, output_type,
        )
        empty = smt.eq(state.count, smt.ZERO)
    return Value(
        output_type,
        smt.or_(smt.not_(guard), empty) if output_nullable else smt.FALSE,
        smt.ite(guard, average, smt.int_value(decimal.NAN)),
        decimal_finite_abs_bound=min(state.finite_abs_bound, 10**result.precision - 1),
        average_metadata=state if carry_state else None,
    )


def _positive_part(value: smt.Term) -> smt.Term:
    return smt.ite(smt.lt(smt.ZERO, value), value, smt.ZERO)


def _exact_proper_sums(
    total: smt.Term, positive_total: smt.Term, minimum: smt.Term, maximum: smt.Term,
) -> smt.Term:
    """Bound both signs of every proper subtotal of the selected integers."""
    # All positive members together maximize a subtotal. If they exhaust
    # the group, omit the smallest one to make the subset proper. Reflect
    # the same argument for the negative members.
    negative_magnitude = smt.sub(positive_total, total)
    upper = smt.sub(positive_total, _positive_part(minimum))
    lower_magnitude = smt.sub(negative_magnitude, _positive_part(smt.sub(smt.ZERO, maximum)))
    limit = smt.int_value(1 << 53)
    return smt.and_(smt.not_(smt.lt(limit, upper)), smt.not_(smt.lt(limit, lower_magnitude)))


def integral_average_value(
    trait: AggregateTrait,
    phase: str,
    values: tuple[Value, ...],
    guards: tuple[smt.Term, ...],
    encode: IntegralAverage,
) -> Value:
    """Retain physical state for partial AVG, proof certificate otherwise."""

    assert trait.state is not None
    assert trait.integral_average
    assert trait.state.exact_when_count_at_most == 2
    count_terms: list[smt.Term] = []
    sum_terms: list[smt.Term] = []
    partial_positives: list[smt.Term] = []
    count_bound = 0
    assert trait.state.source_type is not None
    bounds = integer_bounds(trait.state.source_type)
    assert bounds is not None
    minimum = smt.int_value(bounds[1] - 1)
    maximum = smt.int_value(bounds[0])
    for guard, value in zip(guards, values):
        if guard == smt.FALSE:
            continue
        if phase == "final":
            state = value.average_metadata
            if not isinstance(state, IntegralAverageState):
                raise RelationError(
                    "final integral avg input does not carry its validated "
                    "intermediate state"
                )
            member_count = state.count
            contribution = state.total
            # A partial can already contain cancellation. Retain the
            # positives from the original rows, even for a negative total.
            partial_positives.append(smt.ite(guard, state.positive_total, smt.ZERO))
            member_minimum = state.minimum
            member_maximum = state.maximum
            count_bound += state.count_bound
        else:
            member_count = smt.ONE
            contribution = value.value
            member_minimum = value.value
            member_maximum = value.value
            count_bound += 1
        sum_terms.append(smt.ite(guard, contribution, smt.ZERO))
        count_terms.append(smt.ite(guard, member_count, smt.ZERO))
        minimum = smt.ite(
            guard,
            smt.ite(smt.lt(member_minimum, minimum), member_minimum, minimum),
            minimum,
        )
        maximum = smt.ite(
            guard,
            smt.ite(smt.lt(maximum, member_maximum), member_maximum, maximum),
            maximum,
        )
    if count_bound >= 1 << 64:
        raise RelationError(
            "integral avg count may wrap its Uint64 accumulator "
            "within the current bound"
        )
    count = smt.add(*count_terms)
    total = smt.add(*sum_terms)
    if phase == "intermediate":
        metadata = IntegralAverageState(
            count=count, minimum=minimum, maximum=maximum, count_bound=count_bound,
            total=total, positive_total=smt.add(*map(_positive_part, sum_terms)),
        )
    else:
        # If all proper subtrees are exact, the root rounds the same
        # integer once. Its two children also bound |total| by 2**54,
        # so the encoder can use a signed Int64 conversion even for Uint64.
        if max(0, count_bound - 1) * max(-bounds[0], bounds[1] - 1) <= 1 << 53:
            exact = smt.TRUE
        else:
            positives = partial_positives if phase == "final" else map(_positive_part, sum_terms)
            exact = _exact_proper_sums(total, smt.add(*positives), minimum, maximum)
        metadata = IntegralAverageCertificate(count, exact)
    return Value(
        trait.output_type,
        # A required intermediate carrier is present even for an empty input;
        # final AVG nullness depends on its member count, not carrier presence.
        smt.eq(count, smt.ZERO) if trait.output_nullable else smt.FALSE,
        encode(count, minimum, maximum, trait.state.source_type, total if count_bound > 2 else None),
        average_metadata=metadata,
    )
