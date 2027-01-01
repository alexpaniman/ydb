"""Candidate positions and optional proofs by pairing output slots.

Candidate ranks are guesses. Equal slots suffice for bags. Sequences
additionally require a valid common order on all live occurrences.
"""

from __future__ import annotations

from dataclasses import replace
from itertools import combinations
from typing import TYPE_CHECKING, Callable

from . import smt
from .scalar import Encoder, memoized_comparison

if TYPE_CHECKING:
    from .rows import BoundedChoice, Relation, Row


# Bound the extra quadratic work for both the rank guess and the slot check.
_MAX_ORDINALS = 36


def sort_candidates(
    rows: tuple[Row, ...],
    choices: tuple[BoundedChoice, ...],
    less: Callable[[Row, Row], smt.Term],
) -> tuple[BoundedChoice, ...]:
    """Suggest one tie-breaking order while all sort keys are still in scope.

    Count present predecessors, breaking ties by input slot. A window
    with only one or two positions may feed a much larger sort. Even a
    bad guess must pass the full enabled predicate before use.
    """
    if not 1 <= len(choices) <= _MAX_ORDINALS:
        return choices
    live = tuple(i for i, row in enumerate(rows) if row.present != smt.FALSE)
    predecessors: dict[int, list[smt.Term]] = {i: [] for i in live}
    for i, j in combinations(live, 2):
        j_first = less(rows[j], rows[i])
        predecessors[i].append(smt.and_(rows[j].present, j_first))
        predecessors[j].append(smt.and_(rows[i].present, smt.not_(j_first)))

    def rank(i: int) -> smt.Term:
        count = smt.add(*(smt.ite(p, smt.ONE, smt.ZERO) for p in predecessors[i]))
        return smt.ite(rows[i].present, count, smt.ZERO)

    return tuple(replace(choice, candidate=rank(i)) for i, choice in zip(live, choices, strict=True))


def aligned_bag(left: Relation, right: Relation) -> smt.Term | None:
    """Same presence and visible values at each position imply equal multiplicities."""
    if len(left.rows) != len(right.rows) or len(left.rows) > 2 * _MAX_ORDINALS:
        return None
    if tuple(c.type for c in left.columns) != tuple(c.type for c in right.columns):
        return None

    constraints = []
    columns = tuple(zip(left.columns, right.columns, strict=True))
    cell_equal = memoized_comparison(Encoder.not_distinct)
    for a, b in zip(left.rows, right.rows, strict=True):
        constraints.append(smt.eq(a.present, b.present))
        same = smt.and_(*(cell_equal(a.values[x.name], b.values[y.name]) for x, y in columns))
        constraints.append(smt.or_(smt.not_(a.present), same))
    return smt.and_(*constraints)


def aligned_sequences(left: Relation, right: Relation) -> smt.Term | None:
    """Return a sufficient condition for equality after compressing absent rows.

    Prove the same slots are present with equal payloads and ordinals.
    Distinct ordinals on live left slots then hold on the right as well.
    Each live slot has exactly the same predecessors on both sides, so
    sorting and dropping gaps produces identical sequences. Do not assume
    uniqueness, density, or an input key.
    """
    if not left.sequence or not right.sequence or left.ordinals is None or right.ordinals is None:
        return None
    same = aligned_bag(left, right)
    if same is None:
        return None
    constraints = [same]
    for row, i, j in zip(left.rows, left.ordinals, right.ordinals, strict=True):
        constraints.append(smt.or_(smt.not_(row.present), smt.eq(i, j)))
    for i, j in combinations(range(len(left.rows)), 2):
        constraints.append(smt.not_(smt.and_(
            left.rows[i].present, left.rows[j].present, smt.eq(left.ordinals[i], left.ordinals[j]),
        )))
    return smt.and_(*constraints)
