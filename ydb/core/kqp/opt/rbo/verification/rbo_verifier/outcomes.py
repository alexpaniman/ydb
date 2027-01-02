"""Compare the sets of observations allowed by two plans on a shared database.

The caller supplies complete outcome equality, including errors, and audits
choice dependencies, ranges and disjointness. Each enabled outcome may have
many executions. A successful check must establish that *both* plans admit at
least one execution for every legal input, even if both would return no rows.
"""

from __future__ import annotations

from dataclasses import KW_ONLY, dataclass, replace
from enum import Enum
from functools import cached_property
from typing import TYPE_CHECKING, Iterable, Literal

from . import smt
from .errors import RelationError

if TYPE_CHECKING:
    from .rows import Outcome


MAX_OUTCOME_COMPARISONS = 4096
# Each candidate can create a bounded, substituted copy of its guard.
_MAX_CANDIDATES_PER_SIDE = 16
# A single renaming spans both complete schedules and the observation.
# Allow twice the DAG budget of a single candidate substitution.
_MAX_RENAMING_NODES = 131_072
# Up to 64 response assignments. The separate DAG budget in binary_exists
# applies at each step, including the results of earlier substitutions.
MAX_BINARY_RESPONSE_CHOICES = 6


class GuardKind(Enum):
    """The remaining failure after accounting for reads that must happen."""

    PRODUCER = "producer_count"   # No conclusion about which rows are consumed.
    UNPROBED = "unprobed_group"   # A mandatory failing match is already a query error.
    UNREAD_PAGE = "unread_page"   # Even a match can be absent from the returned page.


Side = Literal["before", "after"]


@dataclass(frozen=True, slots=True)
class ScalarGuard:
    """Only a top-level logical producer can serve as a lifting premise.

    A physical or nested producer still has a side for diagnostics. Its
    execution depends on the route or caller, so it has no logical node.
    """

    side: Side
    node: str | None
    kind: GuardKind = GuardKind.PRODUCER

    def __post_init__(self):
        if self.side not in ("before", "after") or not isinstance(self.kind, GuardKind):
            raise ValueError("invalid scalar guard side or condition")
        if self.node is None:
            if self.kind is not GuardKind.PRODUCER:
                raise ValueError("a demand exclusion requires a logical producer")
        elif not isinstance(self.node, str) or not self.node:
            raise ValueError("a logical guard needs a node ID")

    @property
    def logical_producer(self) -> bool:
        return self.node is not None and self.kind is GuardKind.PRODUCER

    def to_json(self) -> dict[str, str | None]:
        return {"side": self.side, "node": self.node, "condition": self.kind.value}


@dataclass(frozen=True, slots=True)
class UnwrapGuard:
    """Local input columns whose NULLs exclude an invocation of a logical Map."""

    side: Side
    node: str
    columns: tuple[str, ...]

    def __post_init__(self):
        if self.side not in ("before", "after") or not isinstance(self.node, str) or not self.node:
            raise ValueError("invalid unwrap guard site")
        if type(self.columns) is not tuple or not self.columns or not all(isinstance(k, str) and k for k in self.columns):
            raise ValueError("an unwrap guard must identify all checked columns")


@dataclass(frozen=True, slots=True)
class MismatchBranch:
    """One solver query. Its containing portfolio determines how to interpret SAT."""

    name: str
    predicate: smt.Term
    domain_reason: str | None = None
    _: KW_ONLY
    scalar_guard: ScalarGuard | None = None
    unwrap_guard: UnwrapGuard | None = None
    witness_error_side: Side | None = None

    def __post_init__(self):
        if self.predicate.sort != smt.BOOL:
            raise ValueError("a solver branch needs a Boolean predicate")
        if self.scalar_guard is not None and not isinstance(self.scalar_guard, ScalarGuard):
            raise ValueError("a scalar exclusion needs a typed guard")
        if self.unwrap_guard is not None and (
                not isinstance(self.unwrap_guard, UnwrapGuard) or self.scalar_guard is not None):
            raise ValueError("an unwrap exclusion needs its own typed guard")
        if self.witness_error_side is not None:
            if self.witness_error_side not in ("before", "after"):
                raise ValueError("invalid error witness side")
            if self.scalar_guard is not None or self.unwrap_guard is not None or self.domain_reason is not None:
                raise ValueError("a domain exclusion cannot certify a witness")

    def unread_failure(self, demanded: smt.Term, *, paged: bool = False) -> MismatchBranch:
        """Split a count failure into a mandatory error and an unread residual."""
        site = self.scalar_guard
        if site is None or not site.logical_producer:
            raise ValueError("only a logical producer count can be split by demand")
        kind = GuardKind.UNREAD_PAGE if paged else GuardKind.UNPROBED
        reason = ("the result slice may omit a failing scalar group" if paged else
                  "an unprobed scalar group may fail cardinality")
        return replace(self, predicate=smt.and_(self.predicate, smt.not_(demanded)),
                       domain_reason=reason, scalar_guard=replace(site, kind=kind))


def _check_alternative(branch: MismatchBranch) -> None:
    if (not isinstance(branch, MismatchBranch) or branch.domain_reason is not None
            or branch.scalar_guard is not None or branch.unwrap_guard is not None):
        raise ValueError("an exact mismatch needs semantic branches without domain exclusions")


@dataclass(frozen=True, slots=True)
class ScheduleProof:
    """All checks must be UNSAT. Only then is the residual an exact cover.

    An empty residual means the checks alone establish equality. SAT on
    a check rejects the proof attempt and never supplies a witness.
    """

    checks: tuple[MismatchBranch, ...]
    residual: tuple[MismatchBranch, ...] = ()
    # Optional overapproximation of the residual. Only UNSAT is conclusive.
    abstract_residual: MismatchBranch | None = None

    @property
    def obligations(self) -> tuple[MismatchBranch, ...]:
        optional = () if self.abstract_residual is None else (self.abstract_residual,)
        return self.checks + optional + self.residual

    def __post_init__(self):
        object.__setattr__(self, "checks", tuple(self.checks))
        object.__setattr__(self, "residual", tuple(self.residual))
        if not self.checks:
            raise ValueError("schedule proof requires at least one check")
        if self.abstract_residual is not None and not self.residual:
            raise ValueError("an abstract residual needs exact branches for fallback")
        for branch in self.obligations:
            _check_alternative(branch)


@dataclass(frozen=True, slots=True)
class ExecutionStatus:
    """Which kinds of execution exist on a fixed input, after binding local choices."""

    success: smt.Term
    failure: smt.Term

    @classmethod
    def of(cls, outcomes: tuple[Outcome, ...]) -> ExecutionStatus:
        return cls(
            smt.or_(*(possible(o, smt.not_(o.error)) for o in outcomes)),
            smt.or_(*(possible(o, o.error) for o in outcomes)),
        )

    @classmethod
    def buffered(cls, slots: tuple[ExecutionStatus, ...]) -> tuple[smt.Term, ExecutionStatus]:
        # Independent slots must all execute. One failed slot then hides
        # every buffered result, including any earlier successful slots.
        enabled = smt.and_(*(smt.or_(slot.success, slot.failure) for slot in slots))
        return enabled, cls(
            smt.and_(*(slot.success for slot in slots)),
            smt.and_(enabled, smt.or_(*(slot.failure for slot in slots))),
        )

    def always_fails_against(self, other: ExecutionStatus) -> smt.Term:
        """One error-only language opposite a nonempty success-only language."""
        return smt.and_(self.failure, smt.not_(self.success), other.success, smt.not_(other.failure))


@dataclass(frozen=True)
class GuardedBranches:
    """Keep the common guard factored in the formula and distribute it for independent checks."""

    guard: smt.Term
    alternatives: tuple[MismatchBranch, ...]

    def __post_init__(self):
        object.__setattr__(self, "alternatives", tuple(self.alternatives))
        if self.guard.sort != smt.BOOL or not self.alternatives:
            raise ValueError("guarded alternatives need a Boolean guard and at least one branch")
        for branch in self.alternatives:
            _check_alternative(branch)

    @cached_property
    def predicate(self) -> smt.Term:
        return smt.and_(self.guard, smt.or_(*(b.predicate for b in self.alternatives)))

    @cached_property
    def branches(self) -> tuple[MismatchBranch, ...]:
        return tuple(replace(b, predicate=smt.and_(self.guard, b.predicate)) for b in self.alternatives)


@dataclass(frozen=True)
class FamilyMismatch:
    """One exact disjunction. Derive the canonical and expanded queries from the same cases."""

    alternatives: tuple[MismatchBranch | GuardedBranches, ...]
    _: KW_ONLY
    # Optional exact portfolio whose shape is preferable to the canonical
    # formula for the solver.  None deliberately means that ordinary
    # canonical-first scheduling remains in force.
    preferred_branches: tuple[MismatchBranch, ...] | None = None
    sufficient_proofs: tuple[ScheduleProof, ...] = ()
    # Optional error flags for witness reporting. They do not participate in the proof.
    witness_errors: tuple[smt.Term, smt.Term] | None = None
    # Discovery only. Different counts or one failed schedule pairing
    # cannot establish a discrepancy between full execution languages.
    input_hint: smt.Term | None = None
    # For an all-schedules comparison, a fixed input distinguishes the
    # plans only if both languages exist and no observation is shared.
    disjointness_blocker: smt.Term | None = None

    def __post_init__(self):
        object.__setattr__(self, "alternatives", tuple(self.alternatives))
        if not self.alternatives:
            raise ValueError("an exact mismatch needs at least one alternative")
        for branch in self.alternatives:
            if not isinstance(branch, GuardedBranches):
                _check_alternative(branch)
        if self.preferred_branches is not None:
            object.__setattr__(self, "preferred_branches", tuple(self.preferred_branches))
            if not self.preferred_branches:
                raise ValueError("a preferred exact portfolio needs at least one branch")
            for branch in self.preferred_branches:
                _check_alternative(branch)
        object.__setattr__(self, "sufficient_proofs", tuple(self.sufficient_proofs))
        if any(not isinstance(proof, ScheduleProof) for proof in self.sufficient_proofs):
            raise ValueError("each sufficient proof needs its own schedule checks")
        if self.witness_errors is not None:
            object.__setattr__(self, "witness_errors", tuple(self.witness_errors))
            if len(self.witness_errors) != 2 or any(flag.sort != smt.BOOL for flag in self.witness_errors):
                raise ValueError("a witness needs one Boolean error flag per side")
        if self.input_hint is not None and self.input_hint.sort != smt.BOOL:
            raise ValueError("an input hint must be Boolean")
        if self.disjointness_blocker is not None and self.disjointness_blocker.sort != smt.BOOL:
            raise ValueError("the outcome overlap check must be Boolean")

    @cached_property
    def counterexample(self) -> smt.Term:
        # Preserve the identity of a sole predicate, including a large disjunction.
        if len(self.alternatives) == 1:
            return self.alternatives[0].predicate
        return smt.or_(*(b.predicate for b in self.alternatives))

    @cached_property
    def branches(self) -> tuple[MismatchBranch, ...]:
        return tuple(branch for case in self.alternatives
                     for branch in (case.branches if isinstance(case, GuardedBranches) else (case,)))

    def with_status(self, left: ExecutionStatus, right: ExecutionStatus) -> FamilyMismatch:
        flags = left.always_fails_against(right), right.always_fails_against(left)
        if flags == (smt.FALSE, smt.FALSE):
            return self
        return replace(self, witness_errors=flags)


def initial_schedule(choices: Iterable[smt.Term], predicate: smt.Term) -> dict[smt.Term, smt.Term]:
    """Propose one visit, giving tied ranks different values.

    A hint can fail. The caller must check all bounds and actual guards.
    """
    values = dict.fromkeys(choices, smt.ZERO)
    pending = [predicate]
    seen = set()
    while pending:
        term = pending.pop()
        if id(term) in seen:
            continue
        seen.add(id(term))
        if term.operation in {"and", "or"}:
            pending.extend(term.arguments)
        elif term.operation == "distinct" and all(c in values for c in term.arguments):
            for i, choice in enumerate(term.arguments):
                values[choice] = smt.int_value(i)
    return values


def _constant_schedule(outcome: Outcome) -> bool:
    """Check a concrete solution to a conjunction of choice constraints."""
    guard, choices = outcome.enabled, outcome.choices
    if len(choices) < 3 or guard.operation != "and":
        return False
    values = initial_schedule((c.term for c in choices), guard)
    if len(values) != len(choices) or any(not 0 <= values[c.term].atom < c.bound for c in choices):
        return False
    for clause in guard.arguments:
        negated = clause.operation == "not"
        term = clause.arguments[0] if negated else clause
        args = tuple(values.get(x, x) for x in term.arguments)
        if any(arg.operation != "int" for arg in args):
            return False
        if term.operation == "distinct":
            result = smt.distinct(*args)
        elif term.operation == "<":
            result = smt.lt(*args)
        else:
            return False
        if result != smt.bool_value(not negated):
            return False
    return True


def possible(outcome: Outcome, condition: smt.Term = smt.TRUE) -> smt.Term:
    """Existence of a legal execution satisfying a test on the complete observation."""
    if condition == smt.TRUE and _constant_schedule(outcome):
        return smt.TRUE
    body = smt.and_(outcome.enabled, condition)
    if 1 <= len(outcome.choices) <= MAX_BINARY_RESPONSE_CHOICES and all(c.bound == 2 for c in outcome.choices):
        # The audit conjoins 0 <= c < 2 for each choice. Enumerate the
        # joint assignments so all dependencies between choices survive.
        # If any substitution declines, bind the entire original body.
        expanded = body
        for choice in outcome.choices:
            expanded = smt.binary_exists(choice.term, expanded)
            if expanded is None:
                break
        else:
            return expanded
    return smt.exists(tuple(c.term for c in outcome.choices), body)


def _unmatched(source, target, equality):
    """Leave source choices free for a witness. Bind only the responding choices."""
    for outcome, row in zip(source, equality, strict=True):
        matches = smt.or_(*(possible(other, same) for other, same in zip(target, row, strict=True)))
        yield smt.and_(outcome.enabled, smt.not_(matches))


def _candidate_failure(outcome: Outcome) -> MismatchBranch | None:
    """A guessed execution must satisfy all original guards and choice ranges."""
    candidates = {c.term: c.candidate for c in outcome.choices if c.candidate is not None}
    if not candidates or len(candidates) != len(outcome.choices):
        return None
    # A later ordinal may depend on values computed under an earlier
    # window order. Check one complete vector, including those dependencies.
    feasible = smt.instantiate_choices(outcome.enabled, candidates, compose=True)
    if feasible is None:
        return None
    return MismatchBranch("candidate_schedule_disabled", smt.not_(feasible))


def _no_candidate(outcomes: tuple[Outcome, ...]) -> MismatchBranch | None:
    """Try one legal schedule per alternative for a nonemptiness proof.

    The enabled alternative can depend on the input. If every candidate
    fails on some input, revert to the complete existential check. Omitting
    an alternative without a guess only makes this proof harder.
    """
    failures = []
    for outcome in outcomes:
        if not outcome.choices:
            failures.append(smt.not_(outcome.enabled))
        elif (failure := _candidate_failure(outcome)) is not None:
            failures.append(failure.predicate)
    if not failures:
        return None
    return MismatchBranch("candidate_schedule_disabled", smt.and_(*failures))


def _matched_schedules(
    left: Outcome, right: Outcome, equal: smt.Term, failure: MismatchBranch,
) -> ScheduleProof | None:
    """Prove equality by a bijection of choices and one legal execution.

    Both vectors have distinct, disjoint symbols with audited bounds. Rename
    the right vector to the left one. For every possible vector, enabledness
    must coincide and the complete observations must agree when enabled.
    This proves both inclusions, even if different vectors give different
    results. The separate failure check rules out a disabled candidate.

    This is only sufficient. A different pairing or witness may work, so
    SAT on either test only rejects this pairing or candidate.
    """
    if tuple(c.bound for c in left.choices) != tuple(c.bound for c in right.choices):
        return None
    rename = {b.term: a.term for a, b in zip(left.choices, right.choices, strict=True)}
    differs = smt.instantiate_choices(smt.or_(
        smt.not_(smt.eq(left.enabled, right.enabled)),
        smt.and_(left.enabled, smt.not_(equal)),
    ), rename, max_nodes=_MAX_RENAMING_NODES)
    if differs is None:
        return None
    return ScheduleProof((MismatchBranch("matched_schedules_differ", differs), failure))


def language_mismatch(
    left: tuple[Outcome, ...],
    right: tuple[Outcome, ...],
    equality: tuple[tuple[smt.Term, ...], ...],
    *,
    universal: bool,
    aligned_observation: smt.Term | None = None,
) -> FamilyMismatch:
    """A mismatch is an empty execution language or failure of either inclusion.

    An optional stronger predicate for one pair must imply full observation
    equality. Only the sufficient schedule proof may use it.
    """
    if len(left) * len(right) > MAX_OUTCOME_COMPARISONS:
        raise RelationError("outcome comparison exceeds the pair audit bound")

    def with_execution_status(mismatch: FamilyMismatch) -> FamilyMismatch:
        # A disjoint witness can still be a success versus an error.
        # Check both complete status languages on replay, independently
        # of the particular visits used to find the candidate.
        if any(o.error != smt.FALSE for o in (*left, *right)):
            return mismatch.with_status(ExecutionStatus.of(left), ExecutionStatus.of(right))
        return mismatch

    empty = (
        MismatchBranch("left_language_empty", smt.not_(smt.or_(*(possible(o) for o in left)))),
        MismatchBranch("right_language_empty", smt.not_(smt.or_(*(possible(o) for o in right)))),
    )
    if universal:
        # For abstract floating operations even matching sets can conceal
        # schedule-dependent results. Require every enabled pair to agree.
        differences = tuple(
            MismatchBranch(
                f"schedule_pair_{i}_{j}_differs",
                smt.and_(a.enabled, b.enabled, smt.not_(equality[i][j])),
            )
            for i, a in enumerate(left) for j, b in enumerate(right)
        )
        branches = empty + differences
        proofs = ()
        # A pair of enabled schedules can disprove the universal claim
        # without solving either quantified nonemptiness obligation. Keep
        # both obligations for UNSAT, even if all pairs agree vacuously.
        preferred = None
        if any(o.choices for o in (*left, *right)):
            disagreement = smt.or_(*(b.predicate for b in differences))
            preferred = (MismatchBranch("any_schedule_pair_differs", disagreement), *empty)
            if (max(len(left), len(right)) <= _MAX_CANDIDATES_PER_SIDE
                    and any(len(o.choices) >= 3 for o in (*left, *right))):
                # Only discharge nonemptiness. Keep every pair with the
                # original independent choices, including non-candidates.
                a_failure = _no_candidate(left)
                b_failure = _no_candidate(right)
                if a_failure is not None and b_failure is not None:
                    residual = differences if len(differences) == 1 else (preferred[0],)
                    proofs = (ScheduleProof((a_failure, b_failure), residual),)
        # A SAT difference can be just two visits to the same bag.
        # For witness replay leave both choice vectors free and look
        # for *any* agreeing pair, including two errors. Empty languages
        # must block replay too, even if all pairs disagree vacuously.
        overlap = smt.or_(*(smt.and_(a.enabled, b.enabled, equality[i][j])
                            for i, a in enumerate(left) for j, b in enumerate(right)))
        blocker = smt.or_(empty[0].predicate, empty[1].predicate, overlap)
        return with_execution_status(FamilyMismatch(
            branches, preferred_branches=preferred, sufficient_proofs=proofs, disjointness_blocker=blocker))

    enabled = smt.and_(
        smt.or_(*(o.enabled for o in left)),
        smt.or_(*(o.enabled for o in right)),
    )
    # Observation equality is symmetric. Reuse its terms in both directions.
    unmatched = (
        ("left", tuple(_unmatched(left, right, equality))),
        ("right", tuple(_unmatched(right, left, tuple(zip(*equality, strict=True))))),
    )
    differences = tuple(
        MismatchBranch(f"{name}_outcome_{i}_unmatched", predicate)
        for name, side in unmatched for i, predicate in enumerate(side)
    )
    mismatch = with_execution_status(FamilyMismatch((*empty, GuardedBranches(enabled, differences))))
    if len(left) != 1 or len(right) != 1 or not (left[0].choices or right[0].choices):
        return mismatch

    # If both plans can execute and all pairs agree, both languages contain
    # the same single observation. Only with a deterministic side is this
    # also necessary, so only then can a differing pair supply a witness.
    a, b = left[0], right[0]
    same = equality[0][0]
    differs = MismatchBranch("some_schedule_pair_differs", smt.and_(enabled, smt.not_(same)))
    if a.choices and b.choices:
        proofs = []
        hint = None
        left_failure = _candidate_failure(a)
        if left_failure is not None:
            agreement = same if aligned_observation is None else aligned_observation
            matched = _matched_schedules(a, b, agreement, left_failure)
            if matched is not None:
                proofs.append(matched)
                # Changes to sort keys or payloads can preserve counts.
                # Sample data that breaks the pairing before solving
                # both quantified inclusions on an arbitrary database.
                if (aligned_observation is not None and len(a.choices) >= 4
                        and matched.checks[0].predicate != smt.FALSE):
                    hint = matched.checks[0].predicate

        # A rewrite can move rows between slots while producing just one
        # observable sequence. Test every pair independently of the renaming.
        # This proof needs its own execution on each side.
        right_failure = _candidate_failure(b)
        if same != smt.TRUE or left_failure is not None or right_failure is not None:
            proofs.append(ScheduleProof((differs, left_failure or empty[0], right_failure or empty[1])))
        return replace(mismatch, sufficient_proofs=tuple(proofs), input_hint=hint)

    # Keep the exact portfolio for fallback. In the stronger test only
    # the nondeterministic side needs a candidate execution.
    varying, fixed_empty = (a, empty[1]) if a.choices else (b, empty[0])
    failure = _candidate_failure(varying)
    sufficient = (ScheduleProof((failure, fixed_empty, differs)),) if failure is not None else ()
    preferred = (differs, *empty) if same != smt.TRUE else None
    return replace(mismatch, preferred_branches=preferred, sufficient_proofs=sufficient)
