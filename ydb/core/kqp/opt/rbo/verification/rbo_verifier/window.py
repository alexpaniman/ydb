"""Task-local window values for admitted partitions and unstable sort choices.

Callers validate the window shape, admit construction bounds, and allocate
constrained ordinals for ROWS frames and ROW_NUMBER. Rank, dense rank and
RANGE membership are independent of peer order. These kernels consume aligned
values, row presence and positions. They neither choose task routing nor
publish an observable output sequence.
"""

from __future__ import annotations

from dataclasses import replace
from typing import Callable, TypeVar

from . import aggregate, decimal, floating, smt
from .ir import AggregateTrait, AverageStateType, INTEGRAL_DOUBLE_AVERAGE_STATE, WindowFrame
from .scalar import Value
from .types import DOUBLE, INTEGER_TYPES


ValueComparison = Callable[[Value, Value], smt.Term]
RankKey = TypeVar("RankKey")


def rank_values(
    present: tuple[smt.Term, ...],
    keys: tuple[RankKey, ...],
    partitions: tuple[tuple[Value, ...], ...],
    less: Callable[[RankKey, RankKey], smt.Term],
    not_distinct: ValueComparison,
) -> tuple[Value, ...]:
    """ANSI Rank is one plus strictly preceding rows in the same partition.

    Runtime AggrEquals makes NULLs and Decimal NaNs peers. Equal keys share a
    rank and leave gaps; their unstable physical ordering cannot change Rank.
    """

    result: list[Value] = []
    for candidate_key, candidate_partition in zip(keys, partitions):
        preceding = tuple(
            smt.ite(
                smt.and_(
                    other_present,
                    *(not_distinct(left, right) for left, right in zip(candidate_partition, partition)),
                    less(other_key, candidate_key),
                ),
                smt.ONE,
                smt.ZERO,
            )
            for other_present, other_key, partition in zip(present, keys, partitions)
        )
        result.append(Value("Uint64", smt.FALSE, smt.add(smt.ONE, *preceding)))
    return tuple(result)


def first_peers(
    present: tuple[smt.Term, ...],
    keys: tuple[tuple[Value, ...], ...],
    partitions: tuple[tuple[Value, ...], ...],
    not_distinct: ValueComparison,
) -> tuple[smt.Term, ...]:
    """Choose one live slot per partition and peer key for DENSE_RANK."""
    groups = tuple(partition + key for partition, key in zip(partitions, keys))
    return tuple(
        smt.and_(active, smt.not_(smt.or_(*(
            smt.and_(present[j], *(not_distinct(a, b) for a, b in zip(group, groups[j])))
            for j in range(i)
        ))))
        for i, (active, group) in enumerate(zip(present, groups))
    )


def frame_members(
    frame: WindowFrame,
    present: tuple[smt.Term, ...],
    partitions: tuple[tuple[Value, ...], ...],
    positions: tuple[Value, ...],
    not_distinct: ValueComparison,
    *,
    ascending: bool = True,
    nulls_first: bool = True,
    binary64: floating.Kernel | None = None,
) -> tuple[tuple[smt.Term, ...], ...]:
    """Select all frames once, before inspecting any aggregate argument.

    ROWS uses consecutive positions. RANGE with offsets uses the numeric
    order key. Without offsets, peer ranks preserve every needed comparison.
    """
    def peer_block(center, other, first, ordinary):
        # MiniKQL treats two NULLs (or two NaNs) as peers even if
        # the numeric interval skips zero. A mixed pair needs an unbounded end.
        before, after = (other, center) if first else (center, other)
        return smt.or_(
            smt.and_(other, center),
            before if frame.start is None else smt.FALSE,
            after if frame.end is None else smt.FALSE,
            smt.and_(smt.not_(other), smt.not_(center), ordinary),
        )

    def select(center: Value, partition: tuple[Value, ...]) -> tuple[smt.Term, ...]:
        if center.type == DOUBLE:
            # Compare to the rounded boundary, never to a rounded difference.
            assert binary64 is not None
            x = floating.Binary64(center.value)

            def bound(offset: int | None) -> floating.Binary64 | None:
                if offset is None:
                    return None
                if offset == 0:
                    return x
                step = binary64.from_integer(smt.int_value(abs(offset)), "Int32")
                shift = binary64.add if (offset > 0) == ascending else binary64.sub
                return shift(x, step)

            # One conversion and addition per nonzero endpoint per center.
            low, high = (bound(frame.start), bound(frame.end)) if ascending else (bound(frame.end), bound(frame.start))

            def inside(other):
                y = floating.Binary64(other.value)
                ordinary = smt.and_(
                    smt.TRUE if low is None else smt.not_(floating.less(y, low)),
                    smt.TRUE if high is None else smt.not_(floating.less(high, y)),
                )
                return peer_block(floating.is_nan(x), floating.is_nan(y), not ascending, ordinary)
        else:
            # MiniKQL widens integers before applying offsets. Mathematical
            # integers preserve the difference even at opposite type limits.
            def inside(other):
                delta = smt.sub(other.value, center.value) if ascending else smt.sub(center.value, other.value)
                lower = smt.TRUE if frame.start is None else smt.not_(smt.lt(delta, smt.int_value(frame.start)))
                upper = smt.TRUE if frame.end is None else smt.not_(smt.lt(smt.int_value(frame.end), delta))
                return smt.and_(lower, upper)

        return tuple(
            smt.and_(active, peer_block(center.is_null, position.is_null, nulls_first, inside(position)),
                     *(not_distinct(a, b) for a, b in zip(partition, keys)))
            for active, position, keys in zip(present, positions, partitions)
        )

    return tuple(select(center, partition) for center, partition in zip(positions, partitions))


def whole_partition(
    kind: str,
    output_type: str,
    output_nullable: bool,
    values: tuple[Value, ...],
    present: tuple[smt.Term, ...],
    partitions: tuple[tuple[Value, ...], ...],
    candidate_partition: tuple[Value, ...],
    not_distinct: ValueComparison,
    integral_average: aggregate.IntegralAverage,
) -> Value:
    """Reduce present, non-NULL inputs in the candidate's complete partition."""

    members = tuple(
        smt.and_(active, *(not_distinct(a, b) for a, b in zip(candidate_partition, partition)))
        for active, partition in zip(present, partitions)
    )
    return reduce_frame(kind.removeprefix("window_"), output_type, output_nullable,
                        values, members, integral_average)


def reduce_frame(
    function: str,
    output_type: str,
    output_nullable: bool,
    values: tuple[Value, ...],
    members: tuple[smt.Term, ...],
    integral_average: aggregate.IntegralAverage,
) -> Value:
    """Apply the GROUP BY reduction to one selected frame, including an empty one."""
    guards = tuple(smt.and_(selected, smt.not_(v.is_null)) for selected, v in zip(members, values))
    state = None
    if function == "avg":
        if values[0].type in INTEGER_TYPES:
            state = replace(INTEGRAL_DOUBLE_AVERAGE_STATE, source_type=values[0].type, nullable=output_nullable)
        else:
            accumulator = decimal.sum_type(output_type)
            assert accumulator is not None
            state = AverageStateType(accumulator, "Uint64", output_nullable)
    trait = AggregateTrait("argument", function, "result", output_type, output_nullable,
                           distinct=False, unwrap=False, state=state)
    return aggregate.reduce(trait, "undefined", values, guards, integral_average=integral_average)


def rows_prefix_values(
    kind: str,
    output_type: str,
    values: tuple[Value, ...],
    present: tuple[smt.Term, ...],
    partitions: tuple[Value, ...],
    ordinals: tuple[smt.Term, ...],
    not_distinct: ValueComparison,
) -> tuple[Value, ...]:
    """SUM/MAX over ROWS UNBOUNDED PRECEDING .. CURRENT ROW.

    The current row is included by ordinal <=, not by comparing sort-key values:
    equal-key peers can have different frames in an unstable sort.
    """

    result: list[Value] = []
    for candidate_index, candidate_partition in enumerate(partitions):
        guarded_values = tuple(
            (
                smt.and_(
                    row_present,
                    not_distinct(candidate_partition, partition),
                    smt.not_(smt.lt(ordinals[candidate_index], ordinals[row_index])),
                    smt.not_(value.is_null),
                ),
                value,
            )
            for row_index, (row_present, partition, value) in enumerate(
                zip(present, partitions, values)
            )
        )
        if kind == "window_rows_sum":
            value = aggregate.decimal_sum(
                guarded_values, output_type, True, "q51 running Decimal SUM",
            )
        else:
            guards = tuple(guard for guard, _value in guarded_values)
            value = Value(
                output_type,
                smt.not_(smt.or_(*guards)),
                decimal.aggregate_max(
                    tuple((guard, item.value) for guard, item in guarded_values)
                ),
                decimal_finite_abs_bound=max(
                    (
                        aggregate.decimal_finite_abs_bound(item)
                        for _guard, item in guarded_values
                    ),
                    default=0,
                ),
            )
        result.append(value)
    return tuple(result)
