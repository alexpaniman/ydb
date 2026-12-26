"""Shared order semantics and bounded ordinal choices.

Every sort, window, slice and result comparison uses the same lexicographic
comparison. Turning a bag into a sequence preserves all legal visit orders."""

from __future__ import annotations

from itertools import permutations
from math import factorial

from . import construction, decimal, floating, smt
from .errors import RelationError
from .ir import BINARY64_ORDER_COMPARISON, Column, INTEGRAL_AVG_RANK_COMPARISON, SortOrder
from .observation import live_row_indices
from .rows import BoundedChoice, Outcome, Relation, RelationFamily, Row, live_row_count, merge_choices
from .scalar import Encoder as ScalarEncoder, Value
from .types import DOUBLE, is_decimal_type, is_ordered_type


def require_order_columns(
    columns: tuple[Column, ...],
    order: tuple[SortOrder, ...],
    operation: str,
) -> None:
    """Check the narrow provenance contract at the semantic-use boundary."""

    by_name = {column.name: column for column in columns}
    for item in order:
        column = by_name.get(item.column)
        if column is None:
            raise RelationError(
                f"{operation} column {item.column!r} is absent"
            )
        if column.type == DOUBLE:
            if item.comparison == BINARY64_ORDER_COMPARISON:
                continue
            if (
                item.comparison != INTEGRAL_AVG_RANK_COMPARISON
                or not column.integral_avg_rank
            ):
                raise RelationError(
                    f"{operation} Double ordering requires comparison "
                    f"{INTEGRAL_AVG_RANK_COMPARISON!r} on a completed "
                    "integral AVG output"
                )
            continue
        if item.comparison is not None:
            raise RelationError(
                f"{operation} comparison tags may only be used with Double"
            )
        if not is_ordered_type(column.type):
            raise RelationError(
                f"{operation} comparison type {column.type!r} is unsupported"
            )


def use_enumerated_sequences(family: RelationFamily) -> bool:
    """Keep only tiny sequence languages quantifier-free."""

    if any(
        len(outcome.relation.rows) > construction.MAX_ENUMERATED_SEQUENCE_ROWS
        for outcome in family.outcomes
    ):
        return False
    return sum(
        factorial(len(outcome.relation.rows))
        for outcome in family.outcomes
    ) <= construction.MAX_OUTCOME_ALTERNATIVES


def fresh_ordinals(
    script: smt.Script,
    hint: str,
    rows: tuple[Row, ...],
) -> tuple[tuple[smt.Term, ...], tuple[BoundedChoice, ...]]:
    live_indices = live_row_indices(rows)
    live_count = len(live_indices)
    ordinals = [smt.ZERO] * len(rows)
    choices: list[BoundedChoice] = []
    for index in live_indices:
        ordinal = script.fresh_constant(f"{hint}:{index}", smt.INT)
        script.register_quantified_choice(ordinal, live_count)
        ordinals[index] = ordinal
        choices.append(BoundedChoice(ordinal, live_count))
    return tuple(ordinals), tuple(choices)


def ordinal_constraints(
    rows: tuple[Row, ...],
    ordinals: tuple[smt.Term, ...],
    order: tuple[SortOrder, ...] | None,
) -> smt.Term:
    """Constrain a bounded permutation without enumerating its sequences."""

    if len(rows) != len(ordinals):
        raise RelationError("sequence ordinals do not align with rows")
    live_indices = live_row_indices(rows)
    bound = smt.int_value(len(live_indices))
    constraints: list[smt.Term] = []
    for row, ordinal in zip(rows, ordinals):
        in_range = smt.and_(
            smt.not_(smt.lt(ordinal, smt.ZERO)),
            smt.lt(ordinal, bound),
        )
        constraints.append(
            smt.ite(row.present, in_range, smt.eq(ordinal, smt.ZERO))
        )
    for position, left_index in enumerate(live_indices):
        left = rows[left_index]
        for right_index in live_indices[position + 1 :]:
            right = rows[right_index]
            both = smt.and_(left.present, right.present)
            constraints.append(
                smt.or_(
                    smt.not_(both),
                    smt.not_(smt.eq(ordinals[left_index], ordinals[right_index])),
                )
            )
            if order is None:
                continue
            constraints.extend((
                smt.or_(
                    smt.not_(smt.and_(both, row_less(left, right, order))),
                    smt.lt(ordinals[left_index], ordinals[right_index]),
                ),
                smt.or_(
                    smt.not_(smt.and_(both, row_less(right, left, order))),
                    smt.lt(ordinals[right_index], ordinals[left_index]),
                ),
            ))
    return smt.and_(*constraints)


def window_rows_ordinal_constraints(
    scalar: ScalarEncoder,
    rows: tuple[Row, ...],
    ordinals: tuple[smt.Term, ...],
    partition: str,
    order: tuple[SortOrder, ...],
) -> smt.Term:
    """Constrain one unstable sort independently inside each q51 partition."""

    if len(rows) != len(ordinals):
        raise RelationError("q51 ROWS window ordinals do not align with rows")
    live_indices = live_row_indices(rows)
    bound = smt.int_value(len(live_indices))
    constraints: list[smt.Term] = []
    for row, ordinal in zip(rows, ordinals):
        in_range = smt.and_(
            smt.not_(smt.lt(ordinal, smt.ZERO)),
            smt.lt(ordinal, bound),
        )
        constraints.append(
            smt.ite(row.present, in_range, smt.eq(ordinal, smt.ZERO))
        )
    for position, left_index in enumerate(live_indices):
        left = rows[left_index]
        for right_index in live_indices[position + 1 :]:
            right = rows[right_index]
            same_partition = scalar.not_distinct(
                left.values[partition],
                right.values[partition],
            )
            comparable = smt.and_(
                left.present,
                right.present,
                same_partition,
            )
            constraints.extend((
                smt.or_(
                    smt.not_(comparable),
                    smt.not_(smt.eq(ordinals[left_index], ordinals[right_index])),
                ),
                smt.or_(
                    smt.not_(smt.and_(comparable, row_less(left, right, order))),
                    smt.lt(ordinals[left_index], ordinals[right_index]),
                ),
                smt.or_(
                    smt.not_(smt.and_(comparable, row_less(right, left, order))),
                    smt.lt(ordinals[right_index], ordinals[left_index]),
                ),
            ))
    return smt.and_(*constraints)


def rows_sorted(rows: tuple[Row, ...], order: tuple[SortOrder, ...]) -> smt.Term:
    live_rows = tuple(row for row in rows if row.present != smt.FALSE)
    return smt.and_(
        *(
            smt.or_(
                smt.not_(smt.and_(left.present, right.present)),
                smt.not_(row_less(right, left, order)),
            )
            for index, left in enumerate(live_rows)
            for right in live_rows[index + 1 :]
        )
    )


def row_less(left: Row, right: Row, order: tuple[SortOrder, ...]) -> smt.Term:
    return key_less(
        tuple(left.values[item.column] for item in order),
        tuple(right.values[item.column] for item in order),
        order,
    )


def key_less(
    left: tuple[Value, ...], right: tuple[Value, ...], order: tuple[SortOrder, ...]
) -> smt.Term:
    prefix_equal = smt.TRUE
    less = smt.FALSE
    for left_value, right_value, item in zip(left, right, order):
        less = smt.or_(
            less,
            smt.and_(
                prefix_equal,
                _ordered_value_less(left_value, right_value, item),
            ),
        )
        prefix_equal = smt.and_(
            prefix_equal,
            ordered_value_equal(left_value, right_value, item),
        )
    return less


def ordered_value_equal(left: Value, right: Value, order: SortOrder) -> smt.Term:
    if order.comparison != BINARY64_ORDER_COMPARISON:
        return ScalarEncoder.not_distinct(left, right)
    a, b = floating.Binary64(left.value), floating.Binary64(right.value)
    return smt.or_(
        smt.and_(left.is_null, right.is_null),
        smt.and_(smt.not_(left.is_null), smt.not_(right.is_null),
                 smt.not_(floating.aggregate_less(a, b)), smt.not_(floating.aggregate_less(b, a))),
    )


def _ordered_value_less(left: Value, right: Value, order: SortOrder) -> smt.Term:
    if left.type != right.type:
        raise RelationError("sort comparison type mismatch")
    if left.type == DOUBLE:
        if order.comparison not in {INTEGRAL_AVG_RANK_COMPARISON, BINARY64_ORDER_COMPARISON}:
            raise RelationError(
                "Double sort comparison requires the integral AVG rank tag"
            )
    elif order.comparison is not None:
        raise RelationError("sort comparison tags may only be used with Double")
    elif not is_ordered_type(left.type):
        raise RelationError(
            "sort comparison requires integer, String/Utf8, Date, Decimal, "
            "or certified completed integral AVG Double values"
        )
    null_before = (
        smt.and_(left.is_null, smt.not_(right.is_null))
        if order.nulls_first
        else smt.and_(smt.not_(left.is_null), right.is_null)
    )
    if order.comparison == BINARY64_ORDER_COMPARISON:
        ascending = floating.aggregate_less(floating.Binary64(left.value), floating.Binary64(right.value))
        descending = floating.aggregate_less(floating.Binary64(right.value), floating.Binary64(left.value))
    elif left.value.sort == smt.BOOL:
        ascending = smt.and_(smt.not_(left.value), right.value)
        descending = smt.and_(left.value, smt.not_(right.value))
    elif is_decimal_type(left.type):
        ascending = decimal.sort_less(left.value, right.value)
        descending = decimal.sort_less(right.value, left.value)
    else:
        ascending = smt.lt(left.value, right.value)
        descending = smt.lt(right.value, left.value)
    value_before = ascending if order.ascending else descending
    return smt.or_(
        null_before,
        smt.and_(
            smt.not_(left.is_null),
            smt.not_(right.is_null),
            value_before,
        ),
    )


def as_sequence_family(
    family: RelationFamily,
    script: smt.Script,
    scope: str,
) -> RelationFamily:
    """Give an unordered bag every possible compressed sequence order."""

    construction.require_row_pairs(
        sum(
            construction.unordered_pairs(live_row_count(outcome.relation))
            for outcome in family.outcomes
        ),
        "latent sequence construction",
    )
    if use_enumerated_sequences(family):
        return _enumerated_as_sequence_family(
            family,
            f"{scope}:latent_sequence",
        )
    outcomes: list[Outcome] = []
    for index, source_outcome in enumerate(family.outcomes):
        relation = source_outcome.relation
        ordinals, choices = fresh_ordinals(
            script,
            f"{scope}:latent_sequence:{index}:ordinal",
            relation.rows,
        )
        outcomes.append(
            Outcome(
                smt.and_(
                    source_outcome.enabled,
                    ordinal_constraints(relation.rows, ordinals, None),
                ),
                Relation(
                    relation.columns,
                    relation.rows,
                    sequence=True,
                    ordinals=ordinals,
                ),
                source_outcome.error,
                source_outcome.decisions,
                merge_choices(source_outcome.choices, choices),
            )
        )
    if not outcomes:
        raise RelationError("latent unordered sequence family has no outcomes")
    return RelationFamily(tuple(outcomes))


def _enumerated_as_sequence_family(
    family: RelationFamily,
    decision: str,
) -> RelationFamily:
    outcomes: list[Outcome] = []
    alternative = 0
    for source_outcome in family.outcomes:
        relation = source_outcome.relation
        if decision in dict(source_outcome.decisions):
            raise RelationError(f"duplicate latent-sequence decision {decision!r}")
        for permutation in permutations(range(len(relation.rows))):
            outcomes.append(
                Outcome(
                    source_outcome.enabled,
                    Relation(
                        relation.columns,
                        tuple(relation.rows[index] for index in permutation),
                        sequence=True,
                    ),
                    source_outcome.error,
                    tuple(sorted(
                        source_outcome.decisions + ((decision, alternative),)
                    )),
                    source_outcome.choices,
                )
            )
            alternative += 1
    if not outcomes:
        raise RelationError("latent unordered sequence family has no outcomes")
    return RelationFamily(tuple(outcomes))
