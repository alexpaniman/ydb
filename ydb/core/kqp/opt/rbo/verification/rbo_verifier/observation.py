"""Equality for two fixed executions of a query.

The caller supplies the observation order and validates each execution.
Here we compare values by column position, count every present occurrence,
and collapse failures to a single observable error. This module introduces
no solver symbols, choice quantifiers or sufficient proof conditions.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from . import smt
from .scalar import memoized_comparison

if TYPE_CHECKING:
    from .rows import Outcome, Relation, RelationFamily, Row
    from .scalar import Encoder as ScalarEncoder


def relations_equal(
    left: Relation,
    right: Relation,
    scalar: ScalarEncoder,
    ordered: bool,
) -> smt.Term:
    return (
        sequence_equal(left, right, scalar)
        if ordered
        else bag_equal(left, right, scalar)
    )


def same_observation(left: Outcome, right: Outcome, same_rows: smt.Term) -> smt.Term:
    """Compare the one observable status and, on success, the result relation."""

    return smt.or_(
        smt.and_(left.error, right.error),
        smt.and_(
            smt.not_(left.error),
            smt.not_(right.error),
            same_rows,
        ),
    )


def _outcomes_equal(
    left: Outcome,
    right: Outcome,
    scalar: ScalarEncoder,
    ordered: bool,
) -> smt.Term:
    return same_observation(left, right, relations_equal(left.relation, right.relation, scalar, ordered))


def outcome_equal_matrix(
    left: RelationFamily,
    right: RelationFamily,
    scalar: ScalarEncoder,
    ordered: bool,
) -> tuple[tuple[smt.Term, ...], ...]:
    return tuple(
        tuple(
            _outcomes_equal(left_outcome, right_outcome, scalar, ordered)
            for right_outcome in right.outcomes
        )
        for left_outcome in left.outcomes
    )


def live_row_indices(rows: tuple[Row, ...]) -> tuple[int, ...]:
    """Return slots whose guards are not syntactically false."""

    return tuple(
        index
        for index, row in enumerate(rows)
        if row.present != smt.FALSE
    )


def bag_equal(left: Relation, right: Relation, scalar: ScalarEncoder) -> smt.Term:
    """Require the same number of occurrences of every NULL-safe row value."""
    if len(left.columns) != len(right.columns):
        return smt.FALSE
    if any(a.type != b.type for a, b in zip(left.columns, right.columns)):
        return smt.FALSE

    left_names = tuple(column.name for column in left.columns)
    right_names = tuple(column.name for column in right.columns)
    # A statically absent slot contributes zero to every multiplicity, and its
    # candidate obligation is true. Avoid constructing its payload comparisons;
    # symbolic presences must still participate in both counts and candidates.
    left_rows = tuple(row for row in left.rows if row.present != smt.FALSE)
    right_rows = tuple(row for row in right.rows if row.present != smt.FALSE)

    cell_equal = memoized_comparison(scalar.not_distinct)

    def row_equal(
        first: Row,
        first_names: tuple[str, ...],
        second: Row,
        second_names: tuple[str, ...],
    ) -> smt.Term:
        return smt.and_(
            *(
                cell_equal(first.values[first_name], second.values[second_name])
                for first_name, second_name in zip(first_names, second_names)
            )
        )

    def multiplicity(
        rows: tuple[Row, ...],
        names: tuple[str, ...],
        candidate: Row,
        candidate_names: tuple[str, ...],
    ) -> smt.Term:
        return smt.add(
            *(
                smt.ite(
                    smt.and_(row.present, row_equal(row, names, candidate, candidate_names)),
                    smt.ONE,
                    smt.ZERO,
                )
                for row in rows
            )
        )

    # Matching every value represented on one side accounts for all of that
    # side's rows. Equal total cardinality then excludes any extra value on the
    # other side. Multiplicities are nonnegative and not_distinct is an exact
    # equivalence relation, including NULL and raw Decimal/Double payloads.
    # Choose the smaller slot set without assuming any symbolic row is present.
    candidates, candidate_names = (
        (left_rows, left_names) if len(left_rows) <= len(right_rows)
        else (right_rows, right_names)
    )
    equalities = [smt.eq(
        smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in left_rows)),
        smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in right_rows)),
    )]
    for candidate in candidates:
        counts_equal = smt.eq(
            multiplicity(left_rows, left_names, candidate, candidate_names),
            multiplicity(right_rows, right_names, candidate, candidate_names),
        )
        equalities.append(smt.or_(smt.not_(candidate.present), counts_equal))
    return smt.and_(*equalities)


def sequence_equal(left: Relation, right: Relation, scalar: ScalarEncoder) -> smt.Term:
    """Compare compressed present-row sequences, ignoring guarded-out slots."""

    if not left.sequence or not right.sequence:
        return smt.FALSE
    if len(left.columns) != len(right.columns):
        return smt.FALSE
    if any(a.type != b.type for a, b in zip(left.columns, right.columns)):
        return smt.FALSE

    left_names = tuple(column.name for column in left.columns)
    right_names = tuple(column.name for column in right.columns)

    cell_equal = memoized_comparison(scalar.not_distinct)

    def values_equal(left_row: Row, right_row: Row) -> smt.Term:
        return smt.and_(
            *(
                cell_equal(
                    left_row.values[left_name],
                    right_row.values[right_name],
                )
                for left_name, right_name in zip(left_names, right_names)
            )
        )

    if left.present_prefix and right.present_prefix:
        aligned = min(len(left.rows), len(right.rows))
        return smt.and_(
            *(
                smt.and_(
                    smt.eq(
                        left.rows[index].present,
                        right.rows[index].present,
                    ),
                    smt.or_(
                        smt.not_(left.rows[index].present),
                        values_equal(
                            left.rows[index],
                            right.rows[index],
                        ),
                    ),
                )
                for index in range(aligned)
            ),
            *(
                smt.not_(row.present)
                for row in left.rows[aligned:]
            ),
            *(
                smt.not_(row.present)
                for row in right.rows[aligned:]
            ),
        )

    if left.present_prefix != right.present_prefix:
        prefix_on_left = left.present_prefix
        prefix = left if prefix_on_left else right
        sparse = right if prefix_on_left else left
        sparse_indices = live_row_indices(sparse.rows)
        aligned = min(len(prefix.rows), len(sparse_indices))
        sparse_ranks = (
            tuple(
                (index, compressed_rank(sparse, index))
                for index in sparse_indices
            )
            if aligned
            else ()
        )
        prefix_count = smt.add(
            *(smt.ite(row.present, smt.ONE, smt.ZERO) for row in prefix.rows)
        )
        sparse_count = smt.add(
            *(smt.ite(row.present, smt.ONE, smt.ZERO) for row in sparse.rows)
        )

        def mixed_values_equal(prefix_row: Row, sparse_row: Row) -> smt.Term:
            return (
                values_equal(prefix_row, sparse_row)
                if prefix_on_left
                else values_equal(sparse_row, prefix_row)
            )

        # A present-prefix slot's compressed rank is its slot index.  Sparse
        # slots that are syntactically absent need no rank, and no prefix slot
        # beyond the number of live sparse candidates can be present.
        return smt.and_(
            smt.eq(prefix_count, sparse_count),
            *(smt.not_(row.present) for row in prefix.rows[aligned:]),
            *(
                smt.or_(
                    smt.not_(
                        smt.and_(
                            sparse.rows[sparse_index].present,
                            prefix_row.present,
                            smt.eq(
                                sparse_rank,
                                smt.int_value(prefix_index),
                            ),
                        )
                    ),
                    mixed_values_equal(
                        prefix_row,
                        sparse.rows[sparse_index],
                    ),
                )
                for sparse_index, sparse_rank in sparse_ranks
                for prefix_index, prefix_row in enumerate(prefix.rows[:aligned])
            ),
        )

    left_ranks = tuple(
        compressed_rank(left, index) for index in range(len(left.rows))
    )
    right_ranks = tuple(
        compressed_rank(right, index) for index in range(len(right.rows))
    )
    left_count = smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in left.rows))
    right_count = smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in right.rows))
    return smt.and_(
        smt.eq(left_count, right_count),
        *(
            smt.or_(
                smt.not_(
                    smt.and_(
                        left_row.present,
                        right_row.present,
                        smt.eq(left_ranks[left_index], right_ranks[right_index]),
                    )
                ),
                values_equal(left_row, right_row),
            )
            for left_index, left_row in enumerate(left.rows)
            for right_index, right_row in enumerate(right.rows)
        ),
    )


def compressed_rank(relation: Relation, index: int) -> smt.Term:
    """Zero-based position among present rows in the represented sequence."""

    if relation.ordinals is None:
        return smt.add(
            *(
                smt.ite(row.present, smt.ONE, smt.ZERO)
                for row in relation.rows[:index]
            )
        )
    ordinal = relation.ordinals[index]
    return smt.add(
        *(
            smt.ite(
                smt.and_(row.present, smt.lt(other, ordinal)),
                smt.ONE,
                smt.ZERO,
            )
            for row, other in zip(relation.rows, relation.ordinals)
        )
    )
