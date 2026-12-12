"""Optional solver checks for sequences represented by bounded ordinals.

The candidate ranks below are guesses. The aligned sequence predicate is a
sufficient condition for equality. Neither changes the original row model.
"""

from __future__ import annotations

from dataclasses import replace
from itertools import combinations
from typing import TYPE_CHECKING, Callable

from . import smt
from .outcomes import MismatchBranch, ScheduleProof
from .value_transport import select_scalar

if TYPE_CHECKING:
    from .relation import BoundedChoice, Outcome, Relation, Row
    from .scalar import Encoder, Value


# Bound the extra quadratic work for both the rank guess and the slot check.
_MAX_ORDINALS = 36


def sort_candidates(
    rows: tuple[Row, ...],
    choices: tuple[BoundedChoice, ...],
    less: Callable[[Row, Row], smt.Term],
) -> tuple[BoundedChoice, ...]:
    """Suggest one tie-breaking order while all sort keys are still in scope.

    Count present predecessors, breaking ties by input slot. Keep tiny
    binary domains on their existing exhaustive expansion. Even a bad
    guess must pass the full enabled predicate before use.
    """
    if not 3 <= len(choices) <= _MAX_ORDINALS:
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


def aligned_sequences(left: Relation, right: Relation, scalar: Encoder) -> smt.Term | None:
    """Return a sufficient condition for equality after compressing absent rows.

    Prove the same slots are present with equal payloads and ordinals.
    Distinct ordinals on live left slots then hold on the right as well.
    Each live slot has exactly the same predecessors on both sides, so
    sorting and dropping gaps produces identical sequences. Do not assume
    uniqueness, density, or an input key.
    """
    if not left.sequence or not right.sequence or left.ordinals is None or right.ordinals is None:
        return None
    if len(left.rows) != len(right.rows) or len(left.rows) > 2 * _MAX_ORDINALS:
        return None
    if tuple(c.type for c in left.columns) != tuple(c.type for c in right.columns):
        return None

    constraints = []
    columns = tuple(zip(left.columns, right.columns, strict=True))
    for a, b, i, j in zip(left.rows, right.rows, left.ordinals, right.ordinals, strict=True):
        constraints.append(smt.eq(a.present, b.present))
        same = smt.and_(
            smt.eq(i, j),
            *(scalar.not_distinct(a.values[x.name], b.values[y.name]) for x, y in columns),
        )
        constraints.append(smt.or_(smt.not_(a.present), same))

    for i, j in combinations(range(len(left.rows)), 2):
        constraints.append(smt.not_(smt.and_(
            left.rows[i].present, left.rows[j].present, smt.eq(left.ordinals[i], left.ordinals[j]),
        )))
    return smt.and_(*constraints)


def _single_payload(relation: Relation) -> tuple[Value, ...]:
    """Select the sole present row. The caller ignores the payload on absence."""
    return tuple(
        select_scalar(
            tuple((row.present, row.values[c.name]) for row in relation.rows[:-1]),
            relation.rows[-1].values[c.name],
        )
        for c in relation.columns
    )


def _zero_schedule(outcome: Outcome) -> smt.Term | None:
    """Check all guards at zero under the separately proved single-row premise.

    Every distinct pair of slots has a true exclusion. Discard only
    conjuncts with such a literal as a direct disjunct. Keep any other
    condition intact, including extra guards introduced after sorting.
    """
    exclusions = {
        smt.not_(smt.and_(a.present, b.present))
        for a, b in combinations(outcome.relation.rows, 2)
    }
    remaining = []
    pending = [outcome.enabled]
    seen = set()
    while pending:
        term = pending.pop()
        if id(term) in seen:
            continue
        seen.add(id(term))
        if term.operation == "and":
            pending.extend(term.arguments)
        elif term.operation != "or" or not any(arg in exclusions for arg in term.arguments):
            remaining.append(term)
    return smt.instantiate_choices(
        smt.and_(*remaining), {c.term: smt.ZERO for c in outcome.choices},
    )


def single_row_comparison(left: Outcome, right: Outcome, scalar: Encoder) -> ScheduleProof | None:
    """Reduce a large sort to an optional row after proving all prerequisites.

    Only the ordinals may vary across enabled schedules. Check that the
    zero assignment is legal and that at most one slot is present per
    side, on every input. Then all schedules have the same observation
    and the residual is exact, including on errors or two empty results.
    """
    a, b = left.relation, right.relation
    if not a.rows or not b.rows or not (left.choices or right.choices):
        return None
    if not _MAX_ORDINALS < max(len(a.rows), len(b.rows)) <= 128:
        return None
    if tuple(c.type for c in a.columns) != tuple(c.type for c in b.columns):
        return None

    observable = [left.error, right.error]
    for relation in (a, b):
        if not relation.sequence or relation.present_prefix:
            return None
        for row in relation.rows:
            observable.append(row.present)
            for col in relation.columns:
                cell = row.values[col.name]
                if cell.type != col.type or cell.average_metadata is not None or cell.binary64_state is not None:
                    return None
                observable.extend((cell.is_null, cell.value))
    if scalar.script.quantified_choice_dependencies(observable):
        return None

    checks = []
    for name, relation in (("left", a), ("right", b)):
        count = smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in relation.rows))
        checks.append(MismatchBranch(f"{name}_multiple_rows", smt.lt(smt.ONE, count)))
    for name, outcome in (("left", left), ("right", right)):
        enabled = _zero_schedule(outcome)
        if enabled is None:
            return None
        checks.append(MismatchBranch(f"{name}_zero_schedule_disabled", smt.not_(enabled)))

    present_a = smt.or_(*(row.present for row in a.rows))
    present_b = smt.or_(*(row.present for row in b.rows))
    success = smt.and_(smt.not_(left.error), smt.not_(right.error))
    equal = smt.and_(*(scalar.not_distinct(x, y)
                       for x, y in zip(_single_payload(a), _single_payload(b), strict=True)))
    residual = (
        MismatchBranch("single_row_status", smt.not_(smt.eq(left.error, right.error))),
        MismatchBranch("single_row_presence", smt.and_(success, smt.not_(smt.eq(present_a, present_b)))),
        MismatchBranch("single_row_payload", smt.and_(success, present_a, present_b, smt.not_(equal))),
    )
    abstract = scalar.arithmetic_proof.abstract_mismatch(
        scalar.script, smt.or_(*(b.predicate for b in residual)),
    )
    return ScheduleProof(
        tuple(checks), residual,
        None if abstract is None else MismatchBranch("single_row_abstract_arithmetic", abstract),
    )
