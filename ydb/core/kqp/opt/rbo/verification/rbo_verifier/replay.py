"""Find candidate inputs and prove a mismatch survives admissible choices.

Sample predicates can produce witnesses. Their failure is never a proof.
An abstract candidate needs a second query with only the inputs fixed.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum
from functools import cached_property
from pathlib import Path
from typing import Iterator, Mapping

from . import column_shard, dq_hash, floating_replay, moment_inputs, smt, smt_process, witness_search
from .dq_hash import RoutingEvidence
from .errors import SolverError, VerificationError
from .methods import WitnessMethod
from .outcomes import MismatchBranch, Side, initial_schedule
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


def sample_input(problem: Problem, solver: str | Path, budget: SolverBudget, hint: smt.Term) -> smt.Term | None:
    """Suggest input pins from a diagnostic. Its SAT answer is never evidence.

    Only the input cells cross into the actual comparison. Recheck all
    guards, choices and function interpretations under the usual contract.
    """
    probe = MismatchBranch("sample_input", hint)
    answer = smt_process.query_obligation(problem.probe(probe), solver, problem.witness_values(),
                                         budget, probe, search_model=True)
    if answer.status != "sat" or not answer.values:
        return None
    try:
        if text_witness_error(problem, answer.values):
            return None
        return input_constraints(problem, answer.values)
    except SolverError:
        return None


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


def _language_agreement(
    script: smt.Script, mismatch: smt.Term, *, guess: Mapping[str, bool | int | str] | None = None,
) -> smt.Term:
    """Negate the existence of an unmatched execution, not one assignment.

    The ordinary mismatch leaves the source choices free for SAT and
    binds the responding choices locally. On replay a function can make
    the languages equal only if no source choices witness a mismatch.
    Keep the response quantifiers and all enabledness conditions intact.

    An optional guess narrows the existential *inside* the negation.
    This strengthens the refutation required for a witness. Even a bad
    or out-of-range guess cannot make agreement harder to satisfy.
    """
    choices = script.quantified_choice_dependencies((mismatch,))
    if not choices:
        return smt.not_(mismatch)
    ranges = (test for c in choices for test in BoundedChoice(c, script.quantified_choice_bound(c)).range_constraints())
    picks = () if guess is None else tuple(
        smt.eq(c, smt.int_value(value)) for c in choices if type(value := guess.get(c.atom)) is int
    )
    return smt.not_(smt.exists(choices, smt.and_(*picks, mismatch, *ranges)))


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


def confirm_scalar_separation(
    problem: Problem, solver: str | Path, budget: SolverBudget, requested: RequestedValues,
) -> SolverQuery | None:
    """Refute all agreement on one input, allowing an optional COUNT failure."""
    claim = problem.scalar_separation
    if claim is None or claim == smt.FALSE or not requested or callable(requested):
        return None
    observations = tuple(dict.fromkeys((*problem.witness_values(), *requested)))
    sample = witness_search.short_text_join(problem)
    if sample is None:
        sample = next((hint for _, hint in witness_search.literal_text(problem, require_present=False)), None)
    for hint in (sample, smt.TRUE):
        if hint is None:
            continue
        part = budget if hint == smt.TRUE else budget.share(2, 4000)
        if part is None or part.remaining_ms() == 0:
            continue
        branch = MismatchBranch("separate_scalar_results", smt.and_(claim, hint))
        candidate = smt_process.query_obligation(problem.probe(branch), solver, observations, part, branch,
                                                 search_model=True)
        if candidate.status != "sat" or text_witness_error(problem, candidate.values):
            continue
        pins = input_constraints(problem, candidate.values)
        if forced_on_input(problem, solver, budget, pins, claim):
            return replace(candidate, evidence=WitnessMethod.SCALAR_SEPARATION)
    return None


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


def _decodable_inputs(problem: Problem) -> smt.Term | None:
    """Restrict candidate discovery to values we can present to the user."""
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
    return smt.and_(*nulls)


class SearchKind(Enum):
    SAMPLED_INPUT = "sampled_input"
    RESTRICTED_INPUT = "restricted_input"
    TEXT_JOIN = "short_join_input"
    FLOATING = "single_double_input"
    INTEGER_MEAN = "integer_mean_input"
    DEVIATION = "deviation_input"


@dataclass(frozen=True, slots=True)
class Suggestion:
    """A search restriction. Only the replay code can select ground facts."""

    kind: SearchKind
    predicate: smt.Term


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
    route_samples: tuple[tuple[str, dq_hash.Payload], ...] = ()
    route_kind: RoutingEvidence | None = None

    @cached_property
    def hash_facts(self) -> smt.Term:
        if self.route_kind is None:
            return smt.TRUE
        routes = self.problem.model.routes
        if routes is not None:
            if self.route_kind is RoutingEvidence.HASH_V2:
                return dq_hash.replay_facts(routes.hash_v2, self.route_samples)
            if self.route_kind is RoutingEvidence.COLUMN_SHARD:
                return column_shard.replay_facts(routes.shards, self.route_samples)
        raise VerificationError("route replay requires registered staged routing functions")

    @cached_property
    def primitive_facts(self) -> smt.Term:
        if self.problem.witness_check is not WitnessCheck.DISJOINT:
            raise VerificationError("ground facts require binary64 replay")
        return floating_replay.replay_facts(self.problem.model.binary64_primitives)

    @cached_property
    def extra_choices(self) -> tuple[smt.Term, ...]:
        """Ask the discovery solver for one source schedule on larger sorts."""
        if self.problem.witness_check is not WitnessCheck.FUNCTIONS:
            return ()
        choices = self.problem.script.quantified_choice_dependencies((self.problem.semantic_mismatch.predicate,))
        if not 4 <= len(choices) <= 128:
            return ()
        observed = set(self.observations)
        return tuple(c for c in choices if c not in observed)

    def _trial(self, name: str, *hints: smt.Term, ground: bool = False) -> _Trial:
        facts = self.primitive_facts if ground else smt.TRUE
        branch = MismatchBranch(name, smt.and_(self.predicate, facts, self.hash_facts, *hints))
        answer = smt_process.query_obligation(
            self.problem.probe(branch), self.solver, self.observations + self.extra_choices, self.budget, branch,
            search_model=not ground,
        )
        return _Trial(answer, ground)

    @cached_property
    def refutation(self) -> smt.Term:
        return self._refutation()

    def _refutation(self, guess: Mapping[str, bool | int | str] | None = None) -> smt.Term:
        problem = self.problem
        # A binary64 replay must exclude *any* shared outcome. Ordinary
        # replay refutes equality of the complete outcome languages.
        if problem.witness_check is WitnessCheck.DISJOINT:
            blocker = problem.disjointness_blocker
            if blocker is None:
                raise VerificationError("disjointness replay needs an outcome overlap test")
        else:
            blocker = _language_agreement(problem.script, problem.semantic_mismatch.predicate, guess=guess)
        guard = problem.soundness_exclusion
        return smt.or_(guard.predicate, blocker) if guard is not None else blocker

    def _refuted(self, trial: _Trial, fixed: smt.Term) -> bool:
        problem = self.problem
        if self.extra_choices and (part := self.budget.share(3, 3000)) is not None:
            # Try to exhibit one unmatched source execution for every
            # interpretation. The responding plan keeps all its choices.
            test = self._refutation(trial.answer.values)
            probe = MismatchBranch("agreement_on_schedule", smt.and_(fixed, test))
            check = smt_process.query_obligation(problem.probe(probe), self.solver, (), part, probe)
            if check.status == "unsat":
                return True

        agreement = MismatchBranch("agreement_on_candidate", smt.and_(fixed, self.refutation))
        # The default portfolio spends most of this check preprocessing
        # the Welford recurrence under symbolic permutations. A direct
        # SMT check retains the shared terms and all the same choices.
        deviation = trial.use_primitive_facts and "sqrt" in dict(problem.model.binary64_primitives)
        check = smt_process.query_obligation(
            problem.probe(agreement), self.solver, (), self.budget, agreement, direct_smt=deviation)
        return check.status == "unsat"

    def confirm(self, trial: _Trial) -> SolverQuery | None:
        """Only input pins and independently computed equations constrain replay."""
        problem, candidate = self.problem, trial.answer
        if candidate.status != "sat" or text_witness_error(problem, candidate.values):
            return None
        facts = self.primitive_facts if trial.use_primitive_facts else smt.TRUE
        fixed = smt.and_(facts, self.hash_facts, input_constraints(problem, candidate.values))
        if not self._refuted(trial, fixed):
            return None
        if self.extra_choices:
            private = {c.atom for c in self.extra_choices}
            candidate = replace(candidate, values={k: v for k, v in candidate.values.items() if k not in private})
        evidence = QueryPhase.CHECK
        if problem.witness_check is WitnessCheck.DISJOINT:
            evidence = WitnessMethod.DISJOINT_OUTCOMES if facts == smt.TRUE else WitnessMethod.BINARY64_GROUND
        elif problem.witness_check is WitnessCheck.FUNCTIONS:
            evidence = WitnessMethod.FUNCTION_INDEPENDENT
        routing = None
        if problem.model.routes is not None:
            routing = RoutingEvidence.INDEPENDENT if self.hash_facts == smt.TRUE else self.route_kind
        side = _replayed_error_side(problem, self.solver, self.budget, fixed)
        return replace(candidate, evidence=evidence, routing=routing, witness_error_side=side)

    def replay_routes(self, values: Mapping[str, bool | int | str]) -> SolverQuery | None:
        """Check feasibility and refute agreement with the same routing equations.

        A symbolic model may rely on a split where DQ collides. Prefer a
        small reproducible split, then try the original values. Neither a
        failed search nor a collision discharges a comparison obligation.
        """
        problem = self.problem
        routes = problem.model.routes
        if routes is None or not (routes.shards or routes.hash_v2):
            return None
        original = input_constraints(problem, values), tuple(_input_samples(problem, values))

        def attempts():
            # Each evidence label certifies one specific partitioner.
            # Never carry a constraint on another partitioner into replay.
            if routes.shards:
                for sample in witness_search.shard_samples(problem, routes.shards):
                    yield RoutingEvidence.COLUMN_SHARD, sample
                yield RoutingEvidence.COLUMN_SHARD, original
            if routes.hash_v2:
                yield RoutingEvidence.HASH_V2, witness_search.shuffle_sample(problem)
                yield RoutingEvidence.HASH_V2, original

        for kind, (pins, codes) in attempts():
            if self.budget.remaining_ms() == 0:
                break
            routed = replace(self, route_kind=kind, route_samples=codes)
            if routed.hash_facts == smt.TRUE:
                continue
            trial = routed._trial(f"{kind.value}_candidate", pins)
            if witness := routed.confirm(trial):
                return witness
        return None

    @cached_property
    def initial_schedule(self) -> tuple[smt.Term, ...]:
        # Discovery only. Try the input order, a single flush epoch,
        # left folds and the first representative.
        choices = self.problem.script.quantified_choice_dependencies((self.predicate,))
        return tuple(smt.eq(c, v) for c, v in initial_schedule(choices, self.predicate).items())

    def suggested(self, hint: Suggestion, decodable: smt.Term) -> _Trial:
        """Only a concrete input can use the separate feasibility check."""
        problem = self.problem
        if (hint.kind is SearchKind.SAMPLED_INPUT and problem.witness_check is WitnessCheck.DISJOINT
                and self.observations == problem.witness_values()):
            # Replay rules out either empty language and any shared result.
            # First show feasibility, without asking for a particular differing
            # execution. A trace would still need its own observation terms.
            branch = MismatchBranch(hint.kind.value, smt.and_(hint.predicate, decodable))
            feasible = smt_process.query_obligation(
                problem.probe(branch), self.solver, self.observations, self.budget, branch,
                search_model=True,
            )
            return _Trial(feasible, False)
        moment = hint.kind in (SearchKind.INTEGER_MEAN, SearchKind.DEVIATION)
        ground = hint.kind is SearchKind.FLOATING or moment
        visit = self.initial_schedule if moment else ()
        return self._trial(hint.kind.value, hint.predicate, *visit, ground=ground)

    def trials(self) -> Iterator[_Trial]:
        problem = self.problem
        binary64 = problem.witness_check is WitnessCheck.DISJOINT
        if (binary64 and problem.script.restricted and any(len(rs) >= 3 for rs in problem.witness.values())
                and {"add", "div", "from_Uint64", "from_Int64"} <= dict(problem.model.binary64_primitives).keys()):
            # A repeated value and one different value can change an integer
            # mean. Try the supplied database before choosing an arbitrary
            # function interpretation or guessing new values for pinned keys.
            # Keep all schedules free, including the final sort of each arm.
            if budget := self.budget.share(2, 3500):
                yield replace(self, budget=budget)._trial("binary64_input", ground=True)
        for name, hint in witness_search.literal_text(problem):
            if name == "short_text_input":
                if budget := self.budget.share(2, 4000):
                    yield replace(self, budget=budget)._trial(name, hint)
            else:
                yield self._trial(name, hint)
        if binary64 and len(problem.witness) == 2 and self.initial_schedule:
            for name, pins in witness_search.floating_join_inputs(problem):
                if budget := self.budget.share(4, 2000):
                    probe = replace(self, budget=budget)
                    yield probe._trial(name, pins, *self.initial_schedule, ground=True)
        if binary64 and (triple := moment_inputs.integer_mean_triple(problem)) is not None:
            if budget := self.budget.share(2, 4000):
                probe = replace(self, budget=budget)
                yield probe._trial("integer_mean_input", triple, *self.initial_schedule, ground=True)
        if binary64 and (pair := witness_search.double_pair(problem)) is not None:
            initial = self.initial_schedule
            # AVG already got a separate one-row search budget. For
            # selectors, replaying an entire two-row family can be much
            # harder than replaying the same wrong binding on one row.
            if not {"div", "from_Uint64"} <= dict(problem.model.binary64_primitives).keys():
                if (single := witness_search.single_floating(problem)) is not None:
                    yield self._trial("single_floating_input", single, *initial, ground=True)
            yield self._trial("double_pair_input", pair, *initial, ground=True)
            if (triple := moment_inputs.double_mean_triple(problem)) is not None:
                yield self._trial("double_mean_input", triple, *initial, ground=True)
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
    *, suggestion: Suggestion | None = None,
) -> SolverQuery | None:
    """Prove that a concrete input distinguishes the plans for every interpretation.

    The sample suggests an input and optionally a source visit. Leave every
    admissible function graph possible. Preserve comparisons without pinning
    nonliteral input ranks relative to function results.
    """
    if problem.witness_check not in (WitnessCheck.FUNCTIONS, WitnessCheck.DISJOINT):
        return None
    if problem.semantic_proof or callable(requested):
        return None
    decodable = _decodable_inputs(problem)
    if decodable is None:
        return None
    predicate = problem.candidate_predicate(decodable)
    if predicate == smt.FALSE:
        return None

    # A trace may observe intermediate values. Only input_constraints
    # decides which values can cross into the second query.
    inputs = problem.witness_values()
    observations = tuple(dict.fromkeys((*inputs, *requested)))
    search = _Search(problem, solver, budget, predicate, observations)
    if suggestion is not None:
        return search.confirm(search.suggested(suggestion, decodable))
    first = None
    for trial in search.trials():
        if witness := search.confirm(trial):
            return witness
        if first is None and trial.answer.status == "sat":
            first = trial.answer.values
        if budget.remaining_ms() == 0:
            return None
    if first is not None:
        return search.replay_routes(first)
    return None


def _input_samples(problem: Problem, values: Mapping[str, bool | int | str]) -> Iterator[tuple[str, dq_hash.Payload]]:
    """Suggest actual scalar inputs for DQ calls. Never read a task assignment."""
    for rows in problem.witness.values():
        for row in rows:
            if term_value(row.present, values):
                for cell in row.cells.values():
                    yield cell.type, None if term_value(cell.is_null, values) else term_value(cell.value, values)
    for cell in problem.parameters.values():
        yield cell.type, None if term_value(cell.is_null, values) else term_value(cell.value, values)


def qualify_routing(
    problem: Problem, solver: str | Path, requested: RequestedValues, budget: SolverBudget, answer: SolverQuery,
) -> SolverQuery:
    """Optionally strengthen an already established symbolic counterexample."""
    if problem.model.routes is None or problem.witness_check is not WitnessCheck.DIRECT:
        return answer
    symbolic = replace(answer, routing=RoutingEvidence.SYMBOLIC)
    if problem.list_parameters or (probe := budget.share(2, 1500)) is None:
        return symbolic
    try:
        # The deferred request here can only be the input columns.
        inputs = problem.witness_values()
        projection = inputs if callable(requested) else tuple(dict.fromkeys((*inputs, *requested)))
        search = _Search(problem, solver, probe, problem.candidate_predicate(), projection)
        return search.confirm(_Trial(answer, False)) or search.replay_routes(answer.values) or symbolic
    except SolverError:
        # A diagnostic caller may have requested only a subset of the
        # input. Optional replay never invalidates the first SAT answer.
        return symbolic
