"""Prove equality via empty or single-row results.

These are checks of complete executions. An empty or sparse result
never permits omitting a domain exclusion or assuming a legal schedule.
"""

from __future__ import annotations

from itertools import combinations
from typing import TYPE_CHECKING

from . import smt
from .arithmetic_proof import Abstraction
from .outcomes import MismatchBranch, ScheduleProof
from .value_transport import select_scalar

if TYPE_CHECKING:
    from .rows import Outcome, Relation
    from .scalar import Encoder, Value


_SMALL_SORT_LIMIT = 36
_MAX_SLOTS = 128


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


def _optional_row_mismatch(left: Outcome, right: Outcome, scalar: Encoder) -> tuple[MismatchBranch, ...]:
    """Exact when each side has at most one row and a legal execution."""
    a, b = left.relation, right.relation
    present_a = smt.or_(*(row.present for row in a.rows))
    present_b = smt.or_(*(row.present for row in b.rows))
    success = smt.and_(smt.not_(left.error), smt.not_(right.error))
    cells = zip(_single_payload(a), _single_payload(b), strict=True)
    equal = smt.and_(*(scalar.not_distinct(x, y) for x, y in cells))
    return (
        MismatchBranch("single_row_status", smt.not_(smt.eq(left.error, right.error))),
        MismatchBranch("single_row_presence", smt.and_(success, smt.not_(smt.eq(present_a, present_b)))),
        MismatchBranch("single_row_payload", smt.and_(success, present_a, present_b, smt.not_(equal))),
    )


def _abstract_row(scalar: Encoder, branches: tuple[MismatchBranch, ...]) -> MismatchBranch | None:
    """UNSAT suffices for agreement. A difference may depend on invented arithmetic."""
    abstract = scalar.arithmetic_proof.abstract_mismatch(
        scalar.script, smt.or_(*(b.predicate for b in branches)), Abstraction.INTEGER,
    )
    return None if abstract is None else MismatchBranch("single_row_abstract_arithmetic", abstract)


def sparse_bags(left: Outcome, right: Outcome, scalar: Encoder) -> tuple[ScheduleProof, ...]:
    """Sufficient proofs for the standalone multiplicity comparison.

    The caller has audited two unconditional, choice-free bags. The
    existential distinguishing tuple is private to the original check.
    Keep it out of this proof and never accept SAT on one of these checks
    as evidence of a mismatch.
    """
    a, b = left.relation, right.relation
    if not a.rows or not b.rows or max(len(a.rows), len(b.rows)) > _MAX_SLOTS:
        return ()
    if any(o.enabled != smt.TRUE or o.choices or o.decisions or o.relation.sequence for o in (left, right)):
        return ()
    many = MismatchBranch("multiple_rows", smt.or_(_multiple_rows(a), _multiple_rows(b)))
    branches = _optional_row_mismatch(left, right, scalar)
    exact = ScheduleProof((many, *branches))
    abstract = _abstract_row(scalar, branches)
    return (exact,) if abstract is None else (ScheduleProof((many, abstract)), exact)


def empty_results(left: Outcome, right: Outcome, scalar: Encoder) -> ScheduleProof | None:
    """Try to rule out even one present row with opaque division calls.

    Free schedule variables range over both sides. If the overapproximation
    has no row, check that each side admits an execution by instantiating
    its choices with zero. Require unconditional success on both sides.
    """
    n = max(len(left.relation.rows), len(right.relation.rows))
    if not 4 <= n <= _MAX_SLOTS or not scalar.arithmetic_proof.has_divisions:
        return None
    if left.error != smt.FALSE or right.error != smt.FALSE:
        return None
    present = smt.or_(*(row.present for outcome in (left, right) for row in outcome.relation.rows))
    abstract = scalar.arithmetic_proof.abstract_mismatch(scalar.script, present, Abstraction.CALLS)
    if abstract is None:
        return None
    a, b = _zero_schedule(left), _zero_schedule(right)
    if a is None or b is None:
        return None
    return ScheduleProof((
        MismatchBranch("nonempty_abstract_result", abstract),
        MismatchBranch("zero_schedule_disabled", smt.not_(smt.and_(a, b))),
    ))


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
    if slots > _MAX_SLOTS:
        return None
    if slots <= _SMALL_SORT_LIMIT and (slots < 16 or not scalar.arithmetic_proof.has_divisions):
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

    residual = _optional_row_mismatch(left, right, scalar)
    return ScheduleProof(checks, residual, _abstract_row(scalar, residual))
