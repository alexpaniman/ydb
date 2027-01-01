"""Find candidate inputs and prove a mismatch survives admissible choices.

Sample predicates can produce witnesses. Their failure is never a proof.
An abstract candidate needs a second query with only the inputs fixed.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cached_property
from pathlib import Path
from typing import Iterator, Mapping

from . import floating, smt, smt_process, witness_search
from .errors import SolverError, VerificationError
from .methods import WitnessMethod
from .outcomes import MismatchBranch, Side
from .problem import Problem
from .rows import BoundedChoice
from .smt_process import QueryPhase, RequestedValues, SolverBudget, SolverQuery
from .types import FLOAT_TYPES, OPAQUE_INPUT_TYPES, STRING_TYPES, supports_parameter
from .witness import term_value, text_witness_error
from .witness_policy import WitnessCheck


def input_constraints(problem: Problem, values: Mapping[str, bool | int | str]) -> smt.Term:
    """Keep the decoded input possible under every interpretation of the calls."""
    pins = []
    strings = []

    def flag(term):
        enabled = term_value(term, values)
        pins.append(term if enabled else smt.not_(term))
        return enabled

    def pin(cell):
        if flag(cell.is_null):
            return
        if cell.type == "Bool":
            flag(cell.value)
        elif cell.type in STRING_TYPES:
            strings.append((cell.value, term_value(cell.value, values)))
        else:
            pins.append(smt.eq(cell.value, smt.int_value(term_value(cell.value, values))))

    for rows in problem.witness.values():
        for row in rows:
            if flag(row.present):
                for cell in row.cells.values():
                    pin(cell)
    for parameter in problem.parameters.values():
        pin(parameter)
    if strings:
        pins.append(problem.script.preserve_input_order(strings))
    return smt.and_(*pins)


def _disjoint_replay_impossible(problem: Problem, solver: str | Path, budget: SolverBudget) -> bool:
    """Test a necessary condition for a disjoint witness.

    A replay must rule out the blocker for *every* choice assignment.
    In particular it must do so with every free choice set to zero.
    The blocker still checks the enabled guards, so an illegal schedule
    cannot manufacture agreement. Leave all inputs and operations free.
    Even a proof of overlap says nothing about the other outcomes.
    """
    blocker = problem.disjointness_blocker
    if blocker is None or not problem.can_check_disjointness:
        return False
    probe = budget.share(4, 2000)
    if probe is None:
        return False
    choices = problem.script.quantified_choice_dependencies((blocker,))
    if not choices:
        return False
    predicate = smt.and_(smt.not_(blocker), *(smt.eq(c, smt.ZERO) for c in choices))
    branch = MismatchBranch("possible_disjoint_input", predicate)
    query = smt_process.query_obligation(problem.probe(branch), solver, (), probe, branch)
    return query.status == "unsat"


def _language_agreement(script: smt.Script, mismatch: smt.Term) -> smt.Term:
    """Negate the existence of an unmatched execution, not one assignment.

    The ordinary mismatch leaves the source choices free for SAT and
    binds the responding choices locally. On replay a function can make
    the languages equal only if no source choices witness a mismatch.
    Keep the response quantifiers and all enabledness conditions intact.
    """
    choices = script.quantified_choice_dependencies((mismatch,))
    if not choices:
        return smt.not_(mismatch)
    ranges = (test for c in choices for test in BoundedChoice(c, script.quantified_choice_bound(c)).range_constraints())
    return smt.not_(smt.exists(choices, smt.and_(mismatch, *ranges)))


def forced_on_input(
    problem: Problem, solver: str | Path, budget: SolverBudget,
    fixed_input: smt.Term, claim: smt.Term, limit_ms: int | None = None,
) -> bool:
    """Require UNSAT for every way to refute the claim on this input."""
    alternative = MismatchBranch("refute_on_input", smt.and_(fixed_input, smt.not_(claim)))
    check = smt_process.query_obligation(
        problem.probe(alternative), solver, (), budget, alternative, check_limit_ms=limit_ms,
    )
    return check.status == "unsat"


def _replayed_error_side(
    problem: Problem, solver: str | Path, budget: SolverBudget, fixed_input: smt.Term,
) -> Side | None:
    """Refute each error-only versus success-only claim on the same input.

    The original witness already establishes that this input is possible.
    A direction must hold independently of schedules and function values.
    """
    flags = problem.witness_errors
    if not flags or smt.status_observation(flags) == "omit":
        return None
    try:
        for side, status in zip(("before", "after"), flags, strict=True):
            if status == smt.FALSE:
                continue
            remaining = budget.share(1, 250)
            if remaining is None:
                break
            if forced_on_input(problem, solver, remaining, fixed_input, status):
                return side
    except SolverError:
        pass  # An optional diagnostic cannot invalidate an established mismatch.
    return None


def explain_quantified_error(
    problem: Problem, solver: str | Path, budget: SolverBudget, answer: SolverQuery,
) -> SolverQuery:
    """Attach the failure direction when get-value could not inspect the flags."""
    flags = problem.witness_errors
    if (answer.witness_error_side or not flags or not problem.can_confirm_scalar_input
            or smt.status_observation(flags) != "replay"):
        return answer
    try:
        # Diagnostic callers can request a subset of the input symbols.
        fixed_input = input_constraints(problem, answer.values)
    except SolverError:
        return answer
    side = _replayed_error_side(problem, solver, budget, fixed_input)
    return replace(answer, witness_error_side=side) if side else answer


def _decodable_mismatch(problem: Problem) -> smt.Term | None:
    """Restrict the in-domain mismatch to values we can present to the user."""
    binary64 = problem.witness_check is WitnessCheck.DISJOINT

    def concrete(cell):
        return supports_parameter(cell.type) or (binary64 and cell.type in FLOAT_TYPES)

    if not all(concrete(p) for p in problem.parameters.values()):
        return None
    # An opaque atom has no decoding to a database value. NULL does.
    # Restrict only candidate discovery. input_constraints pins each
    # null flag on replay and leaves the hidden payload unconstrained.
    nulls = []
    for rows in problem.witness.values():
        for row in rows:
            for cell in row.cells.values():
                if cell.type in OPAQUE_INPUT_TYPES and cell.is_null != smt.FALSE:
                    nulls.append(cell.is_null)
                elif not concrete(cell):
                    return None
    return problem.candidate_predicate(*nulls)


@dataclass(frozen=True, slots=True)
class _Trial:
    """Discovery can request known primitive facts. It cannot supply any."""

    answer: SolverQuery
    use_primitive_facts: bool

    def __post_init__(self):
        if type(self.use_primitive_facts) is not bool:
            raise VerificationError("a search hint cannot supply replay assumptions")
        if self.answer.status == "sat" and self.answer.evidence is not QueryPhase.CHECK:
            raise VerificationError("witness search expects a raw model")


@dataclass(frozen=True)
class _Search:
    """Try samples in order under one deadline, always retaining the mismatch."""

    problem: Problem
    solver: str | Path
    budget: SolverBudget
    predicate: smt.Term
    observations: tuple[smt.Term, ...]

    @cached_property
    def primitive_facts(self) -> smt.Term:
        if self.problem.witness_check is not WitnessCheck.DISJOINT:
            raise VerificationError("ground facts require binary64 replay")
        return floating.replay_facts(self.problem.model.binary64_primitives)

    def _trial(self, name: str, *hints: smt.Term, ground: bool = False) -> _Trial:
        facts = self.primitive_facts if ground else smt.TRUE
        branch = MismatchBranch(name, smt.and_(self.predicate, facts, *hints))
        answer = smt_process.query_obligation(
            self.problem.probe(branch), self.solver, self.observations, self.budget, branch,
        )
        return _Trial(answer, ground)

    def trials(self, ground_hint: smt.Term | None) -> Iterator[_Trial]:
        if ground_hint is not None:
            yield self._trial("single_double_input", ground_hint, ground=True)
            return

        problem = self.problem
        binary64 = problem.witness_check is WitnessCheck.DISJOINT
        if (hint := witness_search.literal_text(problem)) is not None:
            yield self._trial("literal_input", hint)
        if binary64 and (pair := witness_search.double_pair(problem)) is not None:
            # Try one simple schedule for discovery only. Zero selects
            # the unswapped visit, a single flush epoch and left folds.
            choices = problem.script.quantified_choice_dependencies((self.predicate,))
            yield self._trial("double_pair_input", pair, *(smt.eq(c, smt.ZERO) for c in choices), ground=True)
        # A SAT mismatch may just reflect two different schedules. Check
        # whether any input can pass replay before sampling more models.
        if _disjoint_replay_impossible(problem, self.solver, self.budget):
            return
        if binary64 and (finite := witness_search.finite_input(problem)) is not None:
            yield self._trial("finite_input", finite)
        original = self._trial("candidate_input")
        if original.answer.status != "sat":
            return
        yield original

        change = witness_search.alternate(problem, original.answer.values)
        if change != smt.FALSE:
            yield self._trial("alternate_input", change)
        if binary64 and problem.model.binary64_primitives:
            yield from self._ground_trials()

    def _ground_trials(self) -> Iterator[_Trial]:
        # A dropped row may distinguish the plans independently of how
        # integers round. Try that stronger replay before relying on any
        # ground conversion facts for a precision-boundary collision.
        if (precision := witness_search.integer_precision(self.problem)) is not None:
            yield self._trial("integer_precision", precision, ground=True)
        # Welford reduces two copies to zero but one copy to NaN.
        # Try duplicates without constraining replay.
        if {"div", "sqrt"} <= dict(self.problem.model.binary64_primitives).keys():
            if (repeated := witness_search.repeated_numeric(self.problem)) is not None:
                small = witness_search.small_numeric(self.problem, include_zero=False)
                yield self._trial("repeated_input", small, repeated, ground=True)
        # Zero can separate predicates such as x+y > 0 and x*y > 0.
        # Bound inputs can also require keys outside the sample.
        for include_zero in (False, True):
            hint = witness_search.small_numeric(self.problem, include_zero=include_zero)
            trial = self._trial("binary64_input", hint, ground=True)
            if trial.answer.status != "unsat" or hint == smt.TRUE:
                yield trial
                return
        yield self._trial("binary64_input", ground=True)


def confirm_witness(
    problem: Problem, solver: str | Path, requested: RequestedValues, budget: SolverBudget,
    *, ground_hint: smt.Term | None = None,
) -> SolverQuery | None:
    """Prove that a concrete input distinguishes the plans for every interpretation.

    A sample only suggests the input. Leave every admissible function graph
    possible on the second check. Preserve comparisons without pinning
    nonliteral input ranks relative to function results.
    """
    if problem.witness_check not in (WitnessCheck.FUNCTIONS, WitnessCheck.DISJOINT):
        return None
    if problem.semantic_proof or callable(requested):
        return None
    predicate = _decodable_mismatch(problem)
    if predicate is None or predicate == smt.FALSE:
        return None

    # A trace may observe intermediate values. Only input_constraints
    # decides which values can cross into the second query.
    observations = tuple(dict.fromkeys((*problem.witness_values(), *requested)))
    search = _Search(problem, solver, budget, predicate, observations)
    # Negating a universal difference could miss an agreeing pair among
    # other outcomes. Binary64 replay must exclude every such pair.
    if problem.witness_check is WitnessCheck.DISJOINT:
        blocker = problem.disjointness_blocker
        if blocker is None:
            raise VerificationError("disjointness replay needs an outcome overlap test")
        method = WitnessMethod.DISJOINT_OUTCOMES
    else:
        blocker = _language_agreement(problem.script, problem.semantic_mismatch.predicate)
        method = WitnessMethod.FUNCTION_INDEPENDENT
    guard = problem.soundness_exclusion.predicate if problem.soundness_exclusion is not None else smt.FALSE
    refutation = smt.or_(guard, blocker)
    for trial in search.trials(ground_hint):
        candidate = trial.answer
        if candidate.status != "sat" or text_witness_error(problem, candidate.values):
            continue
        # No hint, schedule or modeled function value enters the proof.
        facts = search.primitive_facts if trial.use_primitive_facts else smt.TRUE
        fixed_input = smt.and_(facts, input_constraints(problem, candidate.values))
        agreement = MismatchBranch("agreement_on_candidate", smt.and_(fixed_input, refutation))
        check = smt_process.query_obligation(problem.probe(agreement), solver, (), budget, agreement)
        if check.status == "unsat":
            side = _replayed_error_side(problem, solver, budget, fixed_input)
            evidence = method if facts == smt.TRUE else WitnessMethod.BINARY64_GROUND
            return replace(candidate, evidence=evidence, witness_error_side=side)
        if check.status != "sat":
            break
    return None
