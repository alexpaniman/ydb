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
from .scalar import memoized_comparison
from .value_transport import select_scalar

if TYPE_CHECKING:
    from .rows import BoundedChoice, Outcome, Relation, Row
    from .scalar import Encoder, Value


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
    cell_equal = memoized_comparison(scalar.not_distinct)
    for a, b, i, j in zip(left.rows, right.rows, left.ordinals, right.ordinals, strict=True):
        constraints.append(smt.eq(a.present, b.present))
        same = smt.and_(
            smt.eq(i, j),
            *(cell_equal(a.values[x.name], b.values[y.name]) for x, y in columns),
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

    For two distinct slots, P = present_i AND present_j is false. A
    disjunct NOT(P AND ...) therefore makes its entire clause true.
    Match P either as a single conjunct or as a flattened prefix. A
    missed match merely leaves the original clause for the solver.
    """
    prefixes: dict[int, set[tuple[smt.Term, ...]]] = {}
    for a, b in combinations(outcome.relation.rows, 2):
        pair = smt.and_(a.present, b.present)
        prefixes.setdefault(1, set()).add((pair,))
        if pair.operation == "and":
            prefixes.setdefault(len(pair.arguments), set()).add(pair.arguments)

    def implied(disjunct: smt.Term) -> bool:
        if disjunct.operation != "not":
            return False
        premise, = disjunct.arguments
        terms = premise.arguments if premise.operation == "and" else (premise,)
        return any(terms[:size] in group for size, group in prefixes.items())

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
        elif term.operation != "or" or not any(implied(arg) for arg in term.arguments):
            remaining.append(term)
    return smt.instantiate_choices(
        smt.and_(*remaining), {c.term: smt.ZERO for c in outcome.choices},
    )


def _choice_independent_rows(left: Outcome, right: Outcome, script: smt.Script) -> bool:
    """The family audit registers all choices before comparing outcomes."""
    a, b = left.relation, right.relation
    if tuple(c.type for c in a.columns) != tuple(c.type for c in b.columns):
        return False

    observable = [left.error, right.error]
    for relation in (a, b):
        if not relation.sequence or relation.present_prefix:
            return False
        for row in relation.rows:
            observable.append(row.present)
            for col in relation.columns:
                cell = row.values[col.name]
                if cell.type != col.type or cell.average_metadata is not None or cell.binary64_state is not None:
                    return False
                observable.extend((cell.is_null, cell.value))
    return not script.quantified_choice_dependencies(observable)


def _multiple_rows(relation: Relation) -> smt.Term:
    count = smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in relation.rows))
    return smt.lt(smt.ONE, count)


def single_row_comparison(left: Outcome, right: Outcome, scalar: Encoder) -> ScheduleProof | None:
    """Reduce a large sort to an optional row after proving all prerequisites.

    Only the ordinals may vary across enabled schedules. Check that at
    most one slot is present per side and the zero assignment is legal
    on every input. Then all schedules have the same observation and the
    residual is exact, including on errors or two empty results.
    """
    a, b = left.relation, right.relation
    if not a.rows or not b.rows or not (left.choices or right.choices):
        return None
    slots = max(len(a.rows), len(b.rows))
    # Rank matching is usually cheaper on smaller sorts. Expanded Decimal
    # quotients can already dominate the comparison at sixteen slots.
    if slots > 128:
        return None
    if slots <= _MAX_ORDINALS and (slots < 16 or not scalar.arithmetic_proof.has_divisions):
        return None
    if not _choice_independent_rows(left, right, scalar.script):
        return None

    zero_a, zero_b = _zero_schedule(left), _zero_schedule(right)
    if zero_a is None or zero_b is None:
        return None
    # One solver call per premise lets Z3 share common subexpressions.
    checks = (
        MismatchBranch("multiple_rows", smt.or_(_multiple_rows(a), _multiple_rows(b))),
        MismatchBranch("zero_schedule_disabled", smt.not_(smt.and_(zero_a, zero_b))),
    )

    present_a = smt.or_(*(row.present for row in a.rows))
    present_b = smt.or_(*(row.present for row in b.rows))
    success = smt.and_(smt.not_(left.error), smt.not_(right.error))
    cells = zip(_single_payload(a), _single_payload(b), strict=True)
    equal = smt.and_(*(scalar.not_distinct(x, y) for x, y in cells))
    residual = (
        MismatchBranch("single_row_status", smt.not_(smt.eq(left.error, right.error))),
        MismatchBranch("single_row_presence", smt.and_(success, smt.not_(smt.eq(present_a, present_b)))),
        MismatchBranch("single_row_payload", smt.and_(success, present_a, present_b, smt.not_(equal))),
    )
    abstract = scalar.arithmetic_proof.abstract_mismatch(
        scalar.script, smt.or_(*(b.predicate for b in residual)),
    )
    return ScheduleProof(
        checks, residual,
        None if abstract is None else MismatchBranch("single_row_abstract_arithmetic", abstract),
    )
