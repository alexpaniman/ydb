"""Apply LIMIT, OFFSET and scalar cardinality checks to execution families.

Keep the ordered and unordered cases distinct. A singleton encoding must
preserve every possible selected value and the observable errors."""

from __future__ import annotations

from dataclasses import replace
from itertools import combinations
from typing import Callable

from . import construction, ordering, smt
from .errors import RelationError
from .ir import Column, Expr, SortOrder
from .observation import compressed_rank, live_row_indices
from .rows import (
    BoundedChoice, Outcome, Relation, RelationFamily, Row, common_partition_facts, live_row_count, map_family,
    merge_choices,
)
from .scalar import Value, default_payload
from .types import is_decimal_type
from .value_transport import ValueTransportError, select_scalar


def limit_family(
    source: RelationFamily,
    count_expression: Expr,
    offset_expression: Expr | None,
    script: smt.Script,
    decision: str,
    *,
    ensure_at_most_one: bool = False,
) -> RelationFamily:
    count = _uint64_literal(count_expression, "limit count")
    offset = (
        0
        if offset_expression is None
        else _uint64_literal(offset_expression, "limit offset")
    )
    if ensure_at_most_one and count > 1 and offset == 0:
        # A successful checked prefix contains at most one input row, so Take
        # cannot change it.  Every other prefix is the same observable error.
        # Retaining the source family also retains all upstream correlations.
        return _ensure_at_most_one(source)
    at_most_one = all(
        live_row_count(outcome.relation) <= 1
        for outcome in source.outcomes
    )
    within_limit = all(
        live_row_count(outcome.relation) <= count
        for outcome in source.outcomes
    )
    compact_ordered_singleton = (
        source.sequence
        and count == 1
        and offset == 0
        and any(
            _can_compact_ordered_singleton(
                outcome.relation,
                count,
                offset,
            )
            for outcome in source.outcomes
        )
    )
    if compact_ordered_singleton:
        result = _ordered_limit_family(
            source,
            count_expression,
            offset_expression,
        )
    elif offset == 0 and within_limit:
        result = source
    elif count == 0 or (
        offset > 0
        and at_most_one
    ):
        result = map_family(
            source,
            lambda relation: Relation(
                relation.columns,
                (),
                sequence=relation.sequence,
                # Even an empty local TopSort feeds a Merge with this order.
                order=relation.order,
                null_safe_unique_key=relation.null_safe_unique_key,
                task_partition_key=relation.task_partition_key,
            ),
        )
    elif (
        offset == 0
        and at_most_one
    ):
        result = source
    elif source.sequence:
        result = _ordered_limit_family(source, count_expression, offset_expression)
    else:
        result = _unordered_limit_family(
            source,
            count_expression,
            offset_expression,
            script,
            decision,
            ensure_at_most_one=ensure_at_most_one,
        )
    return _ensure_at_most_one(result) if ensure_at_most_one else result


def _ensure_at_most_one(source: RelationFamily) -> RelationFamily:
    """Observe the exact post-Skip/post-Take scalar-cardinality failure."""

    return RelationFamily(
        tuple(
            Outcome(
                outcome.enabled,
                outcome.relation,
                smt.or_(
                    outcome.error,
                    smt.lt(
                        smt.ONE,
                        smt.add(
                            *(
                                smt.ite(row.present, smt.ONE, smt.ZERO)
                                for row in outcome.relation.rows
                            )
                        ),
                    ),
                ),
                outcome.decisions,
                outcome.choices,
            )
            for outcome in source.outcomes
        )
    )


def slice_can_avoid(relation: Relation, order: tuple[SortOrder, ...], start: int, count: int,
                    marked: Callable[[Row], smt.Term]) -> smt.Term:
    """Could a page omit every marked row, allowing all permutations within ties?

    An equal-key group occupies [lo, hi). All its marked rows have to fit
    before the page or after it. Groups can be permuted independently.
    Ignoring an unknown or expensive order merges all rows into one group
    and only enlarges the set of possible escapes.
    """
    rows = [r for r in relation.rows if r.present != smt.FALSE]
    if start >= len(rows) or not count:
        return smt.TRUE

    def size(flags):
        return smt.add(*(smt.ite(flag, smt.ONE, smt.ZERO) for flag in flags))

    failures = [smt.and_(r.present, marked(r)) for r in rows]
    skip, stop = smt.int_value(start), smt.int_value(start + count)
    if not order or len(rows) ** 2 > construction.MAX_RELATION_ROW_PAIRS:
        # Either all marked rows can be skipped, or the page can be
        # filled with other rows while keeping marked rows outside it.
        safe = size(smt.and_(r.present, smt.not_(f)) for r, f in zip(rows, failures))
        return smt.or_(smt.not_(smt.lt(skip, size(failures))), smt.not_(smt.lt(safe, smt.int_value(count))))

    def excess(a, b):
        return smt.ite(smt.lt(b, a), smt.sub(a, b), smt.ZERO)

    forced = []
    for row, fails in zip(rows, failures):
        if fails == smt.FALSE:
            continue
        earlier = [ordering.row_less(other, row, order) for other in rows]
        later = [ordering.row_less(row, other, order) for other in rows]
        lo = size(smt.and_(r.present, p) for r, p in zip(rows, earlier))
        hi = size(smt.and_(r.present, smt.not_(p)) for r, p in zip(rows, later))
        bad = size(smt.and_(f, smt.not_(a), smt.not_(b)) for f, a, b in zip(failures, earlier, later))
        outside = smt.add(excess(skip, lo), excess(hi, stop))
        forced.append(smt.and_(fails, smt.lt(outside, bad)))
    return smt.not_(smt.or_(*forced))


def ordered_slice_bag(source: RelationFamily, order: tuple[SortOrder, ...],
                      start: int, stop: int | None) -> RelationFamily:
    """Select by predecessor count when tied rows are observationally identical.

    For each pair, the later slot precedes the earlier slot only on strict
    inequality. A tie goes to the earlier slot. Missing slots contribute zero.
    This avoids allocating any sort choices or quantifying over permutations.
    """
    if {key.column for key in order} != {c.name for c in source.columns}:
        raise RelationError("ordered slice needs every output column in the sort key")
    ordering.require_order_columns(source.columns, order, "ordered slice")
    construction.require_row_pairs(sum(construction.unordered_pairs(live_row_count(o.relation))
                                    for o in source.outcomes), "ordered slice")

    def select(relation):
        rows = [r for r in relation.rows if r.present != smt.FALSE]
        if start >= len(rows) or start == stop:
            return Relation(relation.columns, ())
        if start == 0 and (stop is None or stop >= len(rows)):
            return Relation(relation.columns, tuple(rows))
        earlier = [[] for _ in rows]
        for i, j in combinations(range(len(rows)), 2):
            reverse = ordering.row_less(rows[j], rows[i], order)
            earlier[i].append(smt.and_(rows[j].present, reverse))
            earlier[j].append(smt.and_(rows[i].present, smt.not_(reverse)))
        result = []
        for row, predecessors in zip(rows, earlier, strict=True):
            rank = smt.add(*(smt.ite(p, smt.ONE, smt.ZERO) for p in predecessors))
            low = smt.not_(smt.lt(rank, smt.int_value(start))) if start else smt.TRUE
            high = smt.lt(rank, smt.int_value(stop)) if stop is not None and stop < len(rows) else smt.TRUE
            result.append(replace(row, present=smt.and_(row.present, low, high)))
        return Relation(relation.columns, tuple(result))

    return map_family(source, select)


def _ordered_limit_family(
    source: RelationFamily,
    count_expression: Expr,
    offset_expression: Expr | None,
) -> RelationFamily:
    """Take an exact prefix slice while ignoring false-guarded row slots."""

    count = _uint64_literal(count_expression, "limit count")
    offset = (
        0
        if offset_expression is None
        else _uint64_literal(offset_expression, "limit offset")
    )

    def take(relation: Relation) -> Relation:
        if relation.present_prefix:
            return Relation(
                relation.columns,
                relation.rows[offset : offset + count],
                sequence=True,
                order=relation.order,
                present_prefix=True,
                null_safe_unique_key=relation.null_safe_unique_key,
                task_partition_key=relation.task_partition_key,
            )

        if _can_compact_ordered_singleton(relation, count, offset):
            return _compact_ordered_singleton(relation)

        rows: list[Row] = []
        for index, row in enumerate(relation.rows):
            if count == 0 or offset >= len(relation.rows):
                selected = smt.FALSE
            else:
                prefix = compressed_rank(relation, index)
                lower = smt.TRUE if offset == 0 else smt.not_(
                    smt.lt(prefix, smt.int_value(offset))
                )
                upper_bound = offset + count
                upper = (
                    smt.TRUE
                    if upper_bound >= len(relation.rows)
                    else smt.lt(prefix, smt.int_value(upper_bound))
                )
                selected = smt.and_(row.present, lower, upper)
            rows.append(
                Row(
                    selected,
                    row.values,
                    row.occurrence,
                    row.partition_facts,
                )
            )
        return Relation(
            relation.columns,
            tuple(rows),
            sequence=True,
            order=relation.order,
            ordinals=relation.ordinals,
            null_safe_unique_key=relation.null_safe_unique_key,
            task_partition_key=relation.task_partition_key,
        )

    return map_family(source, take)


def _can_compact_ordered_singleton(
    relation: Relation,
    count: int,
    offset: int,
) -> bool:
    """Recognize the small exact ordered Take(1) representation."""

    if count != 1 or offset != 0 or not relation.sequence:
        return False
    if relation.ordinals is not None:
        return False
    live_rows = tuple(
        relation.rows[index]
        for index in live_row_indices(relation.rows)
    )
    return (
        len(relation.rows) > 1
        and 0 < len(live_rows) <= construction.MAX_ENUMERATED_SEQUENCE_ROWS
        and all(
            value.average_metadata is None and value.binary64_state is None
            for row in live_rows
            for value in row.values.values()
        )
    )


def _compact_ordered_singleton(relation: Relation) -> Relation:
    """Select the first present fixed-sequence row into one conditional slot."""

    live_rows = tuple(
        relation.rows[index]
        for index in live_row_indices(relation.rows)
    )
    values = {
        column.name: _select_ordered_singleton_value(
            tuple(
                (row.present, row.values[column.name])
                for row in live_rows
            ),
            _ordered_singleton_fallback(column),
        )
        for column in relation.columns
    }
    return Relation(
        relation.columns,
        (
            Row(
                smt.or_(*(row.present for row in live_rows)),
                values,
                None,
                common_partition_facts(live_rows),
            ),
        ),
        sequence=True,
        order=relation.order,
        present_prefix=True,
        null_safe_unique_key=relation.null_safe_unique_key,
        task_partition_key=relation.task_partition_key,
    )


def _select_ordered_singleton_value(
    candidates: tuple[tuple[smt.Term, Value], ...],
    fallback: Value,
) -> Value:
    """Left-biased ITE-select over a canonical absent-slot payload."""

    if not candidates:
        raise RelationError("ordered singleton selection has no candidates")
    alternatives = tuple(value for _, value in candidates)
    first = alternatives[0]
    if any(value.type != first.type for value in alternatives[1:]):
        raise RelationError(
            "ordered singleton value alternatives have different types"
        )
    if fallback.type != first.type:
        raise RelationError(
            "ordered singleton fallback has a different type"
        )
    if any(value.average_metadata is not None for value in alternatives):
        raise RelationError(
            "ordered singleton cannot select hidden AVG metadata"
        )

    try:
        return select_scalar(candidates, fallback)
    except ValueTransportError as error:
        raise RelationError(str(error)) from error


def _ordered_singleton_fallback(column: Column) -> Value:
    """Build a task-stable typed payload for an absent compact slot."""

    return Value(
        column.type,
        smt.TRUE if column.nullable else smt.FALSE,
        default_payload(column.type),
        0 if is_decimal_type(column.type) else None,
    )


def _unordered_limit_family(
    source: RelationFamily,
    count_expression: Expr,
    offset_expression: Expr | None,
    script: smt.Script,
    decision: str,
    *,
    ensure_at_most_one: bool = False,
) -> RelationFamily:
    """Enumerate every legal unordered Take(Skip(input)) output bag.

    Take(1) uses one bounded selector and one conditional output row.  Larger
    outputs use a mask enabled exactly when all selected live slots are present
    and its size equals ``min(count, max(input_size - offset, 0))``.  Keeping
    false-guarded unselected slots preserves a stable relation shape for
    downstream nodes.
    When cardinality is checked, all outputs larger than one are the same
    observable error.  They therefore share one canonical error decision while
    zero- and one-row successes retain their exact masks.
    """

    count = _uint64_literal(count_expression, "limit count")
    offset = (
        0
        if offset_expression is None
        else _uint64_literal(offset_expression, "limit offset")
    )
    if count == 1:
        return _symbolic_singleton_limit_family(
            source,
            offset,
            script,
            decision,
        )

    alternatives = 0
    outcomes: list[Outcome] = []
    for source_outcome in source.outcomes:
        rows = source_outcome.relation.rows
        live_indices = live_row_indices(rows)
        live_count = len(live_indices)
        if decision in dict(source_outcome.decisions):
            raise RelationError(f"duplicate unordered-limit decision {decision!r}")

        totals_by_size: dict[int, list[int]] = {}
        for total in range(live_count + 1):
            size = min(count, max(total - offset, 0))
            totals_by_size.setdefault(size, []).append(total)
        present_count = smt.add(
            *(
                smt.ite(rows[index].present, smt.ONE, smt.ZERO)
                for index in live_indices
            )
        )

        error_totals = tuple(
            total
            for size, totals in totals_by_size.items()
            if ensure_at_most_one and size > 1
            for total in totals
        )
        if error_totals:
            alternatives += 1
            if alternatives > construction.MAX_OUTCOME_ALTERNATIVES:
                raise RelationError(
                    "unordered limit exceeds "
                    f"the {construction.MAX_OUTCOME_ALTERNATIVES} alternative audit bound "
                    f"(decision={decision!r}, count={count}, offset={offset}, "
                    f"checked={ensure_at_most_one}, "
                    f"source_outcomes={len(source.outcomes)}, "
                    f"live_rows={live_count}, shaped_rows={len(rows)})"
                )
            outcomes.append(
                Outcome(
                    smt.and_(
                        source_outcome.enabled,
                        smt.or_(
                            *(
                                smt.eq(present_count, smt.int_value(total))
                                for total in error_totals
                            )
                        ),
                    ),
                    Relation(
                        source_outcome.relation.columns,
                        tuple(
                            Row(
                                smt.FALSE,
                                row.values,
                                row.occurrence,
                                row.partition_facts,
                            )
                            for row in rows
                        ),
                        null_safe_unique_key=(
                            source_outcome.relation.null_safe_unique_key
                        ),
                        task_partition_key=(
                            source_outcome.relation.task_partition_key
                        ),
                    ),
                    smt.TRUE,
                    tuple(
                        sorted(source_outcome.decisions + ((decision, 0),))
                    ),
                    source_outcome.choices,
                )
            )

        for size, valid_totals in totals_by_size.items():
            if ensure_at_most_one and size > 1:
                continue
            for indices in combinations(live_indices, size):
                alternatives += 1
                if alternatives > construction.MAX_OUTCOME_ALTERNATIVES:
                    raise RelationError(
                        "unordered limit exceeds "
                        f"the {construction.MAX_OUTCOME_ALTERNATIVES} alternative audit bound "
                        f"(decision={decision!r}, count={count}, offset={offset}, "
                        f"checked={ensure_at_most_one}, "
                        f"source_outcomes={len(source.outcomes)}, "
                        f"live_rows={live_count}, shaped_rows={len(rows)})"
                    )
                mask = sum(1 << index for index in indices)
                selected = tuple(rows[index].present for index in indices)
                enabled = smt.and_(
                    source_outcome.enabled,
                    *selected,
                    smt.or_(
                        *(
                            smt.eq(present_count, smt.int_value(total))
                            for total in valid_totals
                        )
                    ),
                )
                output_rows = tuple(
                    Row(
                        row.present if mask & (1 << index) else smt.FALSE,
                        row.values,
                        row.occurrence,
                        row.partition_facts,
                    )
                    for index, row in enumerate(rows)
                )
                decisions = tuple(
                    sorted(source_outcome.decisions + ((decision, mask),))
                )
                outcomes.append(
                    Outcome(
                        enabled,
                        Relation(
                            source_outcome.relation.columns,
                            output_rows,
                            null_safe_unique_key=(
                                source_outcome.relation.null_safe_unique_key
                            ),
                            task_partition_key=(
                                source_outcome.relation.task_partition_key
                            ),
                        ),
                        source_outcome.error,
                        decisions,
                        source_outcome.choices,
                    )
                )
    if not outcomes:
        raise RelationError("unordered limit produced no outcomes")
    return RelationFamily(tuple(outcomes))


def _symbolic_singleton_limit_family(
    source: RelationFamily,
    offset: int,
    script: smt.Script,
    decision: str,
) -> RelationFamily:
    """Represent every unordered singleton with one bounded row selector.

    When more rows are present than ``offset``, any present row can be retained:
    an unordered Skip may discard other rows first.  Otherwise the output is
    empty.  One conditional row therefore denotes the exact Take(1) bag family
    without enumerating one outcome per candidate slot.
    """

    outcomes: list[Outcome] = []
    for outcome_index, source_outcome in enumerate(source.outcomes):
        relation = source_outcome.relation
        rows = relation.rows
        live_rows = tuple(rows[index] for index in live_row_indices(rows))
        if decision in dict(source_outcome.decisions):
            raise RelationError(f"duplicate unordered-limit decision {decision!r}")

        if not live_rows or offset >= len(live_rows):
            outcomes.append(
                Outcome(
                    source_outcome.enabled,
                    Relation(
                        relation.columns,
                        (_absent_limit_row(relation),),
                        null_safe_unique_key=relation.null_safe_unique_key,
                        task_partition_key=relation.task_partition_key,
                    ),
                    source_outcome.error,
                    source_outcome.decisions,
                    source_outcome.choices,
                )
            )
            continue

        if len(live_rows) == 1:
            row = live_rows[0]
            outcomes.append(
                Outcome(
                    source_outcome.enabled,
                    Relation(
                        relation.columns,
                        (
                            Row(
                                row.present,
                                row.values,
                                row.occurrence,
                                row.partition_facts,
                            ),
                        ),
                        null_safe_unique_key=relation.null_safe_unique_key,
                        task_partition_key=relation.task_partition_key,
                    ),
                    source_outcome.error,
                    source_outcome.decisions,
                    source_outcome.choices,
                )
            )
            continue

        choice = script.fresh_constant(
            f"{decision}:selection:{outcome_index}",
            smt.INT,
        )
        script.register_quantified_choice(choice, len(live_rows))
        retained = (
            smt.or_(*(row.present for row in live_rows))
            if offset == 0
            else smt.lt(
                smt.int_value(offset),
                smt.add(
                    *(
                        smt.ite(row.present, smt.ONE, smt.ZERO)
                        for row in live_rows
                    )
                ),
            )
        )
        selected_present = smt.or_(
            *(
                smt.and_(
                    smt.eq(choice, smt.int_value(index)),
                    row.present,
                )
                for index, row in enumerate(live_rows)
            )
        )
        enabled = smt.and_(
            source_outcome.enabled,
            smt.not_(smt.lt(choice, smt.ZERO)),
            smt.lt(choice, smt.int_value(len(live_rows))),
            smt.or_(smt.not_(retained), selected_present),
        )
        values = {
            column.name: _select_limit_value(
                choice,
                tuple(row.values[column.name] for row in live_rows),
            )
            for column in relation.columns
        }
        outcomes.append(
            Outcome(
                enabled,
                Relation(
                    relation.columns,
                    (
                        Row(
                            retained,
                            values,
                            None,
                            common_partition_facts(live_rows),
                        ),
                    ),
                    null_safe_unique_key=relation.null_safe_unique_key,
                    task_partition_key=relation.task_partition_key,
                ),
                source_outcome.error,
                source_outcome.decisions,
                merge_choices(
                    source_outcome.choices,
                    (BoundedChoice(choice, len(live_rows)),),
                ),
            )
        )
    if not outcomes:
        raise RelationError("unordered singleton limit produced no outcomes")
    return RelationFamily(tuple(outcomes))


def _absent_limit_row(relation: Relation) -> Row:
    """Return one typed padding row for an always-empty singleton outcome."""

    if relation.rows:
        return Row(smt.FALSE, relation.rows[0].values)
    return Row(
        smt.FALSE,
        {
            column.name: Value(
                column.type,
                smt.TRUE if column.nullable else smt.FALSE,
                default_payload(column.type),
                0 if is_decimal_type(column.type) else None,
            )
            for column in relation.columns
        },
    )


def _select_limit_value(
    choice: smt.Term,
    alternatives: tuple[Value, ...],
) -> Value:
    """Conditionally select one typed scalar value."""

    if not alternatives:
        raise RelationError("singleton limit has no value alternatives")
    first = alternatives[0]
    if any(value.type != first.type for value in alternatives[1:]):
        raise RelationError("singleton limit value alternatives have different types")

    if any(value.average_metadata is not None for value in alternatives):
        raise RelationError("singleton limit cannot select hidden AVG metadata")
    # Match the existing right-biased selector order exactly; slot zero is the
    # fallback, while larger matching indices take precedence.
    candidates = tuple(
        (smt.eq(choice, smt.int_value(index)), value)
        for index, value in enumerate(alternatives[1:], start=1)
    )
    return select_scalar(tuple(reversed(candidates)), first)


def _uint64_literal(expression: Expr, description: str) -> int:
    if (
        expression.kind != "literal"
        or expression.result_type != "Uint64"
        or type(expression.value) is not int
        or not 0 <= expression.value < 1 << 64
    ):
        raise RelationError(f"{description} is not a non-null Uint64 literal")
    return expression.value
