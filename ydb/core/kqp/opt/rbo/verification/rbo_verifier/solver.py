"""Interpret the residual proof obligations and classify the evidence.

Check the model domain before proving agreement. A heuristic
may provide a concrete witness or a sufficient proof, never a verdict
from a failed attempt. Each exact portfolio must cover the full mismatch.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
from typing import Any, Callable, Iterable, Iterator, Mapping

from . import moment_inputs, replay, smt, smt_process, witness_search
from .bounds import RowBound
from .dq_hash import RoutingEvidence
from .errors import SolverError, VerificationError
from .list_parameters import ListWitnessError
from .methods import Method, ReportMethod, WitnessMethod
from .outcomes import MismatchBranch
from .problem import Problem, Result
from .smt_process import QueryPhase, RequestedValues, SolverBudget, SolverQuery
from .witness import bind_input, decode_model_inputs, text_witness_error
from .witness_policy import WitnessCheck


def _schedule_residual(
    problem: Problem, solver: str | Path, budget: SolverBudget,
) -> tuple[MismatchBranch, ...] | None:
    """Return exact remaining branches, () for equality or None for fallback."""
    if not problem.sufficient_proofs:
        return None
    # Reserve at least half the remaining time for exact fallback.
    probe = budget.share(2, 30000, unbounded_ms=10000)
    if probe is None:
        return None

    # Two alternatives can share the very same premise, e.g. the upper
    # bound on live slots. All branches stay alive in this problem.
    answers: dict[int, bool] = {}

    def discharged(branch: MismatchBranch) -> bool:
        if id(branch) not in answers:
            answers[id(branch)] = (branch.predicate == smt.FALSE or
                                   smt_process.query_obligation(problem, solver, (), probe, branch).status == "unsat")
        return answers[id(branch)]

    # A guessed execution or pairing can fail even on identical plans.
    # Only a complete proof succeeds. Never combine partial proofs.
    for proof in problem.sufficient_proofs:
        if all(discharged(b) for b in proof.checks):
            if proof.abstract_residual is not None and discharged(proof.abstract_residual):
                return ()
            return proof.residual
    return None


class _ComparisonSolver:
    """One deadline and one set of witness terms across every proof attempt."""

    def __init__(self, problem: Problem, solver: str | Path, values: RequestedValues, timeout_ms: int | None):
        self.problem = problem
        self.solver = solver
        self.requested = values if callable(values) else tuple(values)
        self.timeout_ms = problem.script.timeout_ms if timeout_ms is None else timeout_ms
        self.budget = SolverBudget.start(self.timeout_ms)

    def _values_with_text_inputs(self, timeout):
        values = self.requested(timeout) if callable(self.requested) else self.requested
        bounded = (term for present, missing, value, _ in self.problem.script.bounded_text_inputs
                   for term in (present, missing, value) if term.operation == "symbol")
        return (*values, *bounded)

    def _model_values(self) -> RequestedValues:
        # Abstract SAT needs independent replay, including the direction
        # of failure. Only request a concrete model for an exact comparison.
        if self.problem.requires_replay:
            return ()
        if self.problem.script.bounded_text_inputs:
            return self._values_with_text_inputs
        return self.requested

    def _check(self, branch: MismatchBranch, *, limit_ms: int | None = None) -> SolverQuery:
        return smt_process.query_obligation(
            self.problem, self.solver, self._model_values(), self.budget, branch, limit_ms,
            witness_errors=self.problem.witness_errors,
        )

    def _probe_mismatch(self, name: str, hint: smt.Term, budget: SolverBudget, *,
                        decide: bool = False) -> SolverQuery | None:
        """A probe must establish the same difference, including the model domain."""
        problem = self.problem
        predicate = problem.candidate_predicate(hint)
        if predicate == smt.FALSE:
            return None
        branch = MismatchBranch(name, predicate)
        return smt_process.query_obligation(
            problem.probe(branch), self.solver, self._model_values(), budget, branch,
            witness_errors=problem.witness_errors, search_model=not decide,
        )

    def _classify(self, answer: SolverQuery) -> SolverQuery:
        if answer.status != "sat":
            return answer
        problem = self.problem
        if problem.requires_replay:
            witness = replay.confirm_witness(problem, self.solver, self.requested, self.budget)
            if witness is not None:
                return witness
            reason = problem.model.unconfirmed_reason(overlap_test=problem.disjointness_blocker is not None)
            return SolverQuery("unknown", {}, reason, QueryPhase.UNCONFIRMED)
        if problem.script.bounded_text_inputs and (reason := text_witness_error(problem, answer.values)):
            return SolverQuery("unknown", {}, reason, QueryPhase.UNCONFIRMED)
        if self.requested:
            answer = replay.qualify_routing(problem, self.solver, self.requested, self.budget, answer)
            return replay.explain_quantified_error(problem, self.solver, self.budget, answer)
        return answer

    def check_domain(self) -> SolverQuery | None:
        """Only UNSAT on the exclusion permits a universal comparison."""
        domain = self.problem.soundness_exclusion
        if domain is None or domain.predicate == smt.FALSE:
            return None
        answer = smt_process.query_obligation(self.problem, self.solver, (), self.budget, domain)
        if answer.status == "unsat":
            return None
        if answer.status == "sat":
            return self._reachable_exclusion()
        reason = "could not rule out a model-domain exclusion: " + (answer.reason or "solver returned unknown")
        return SolverQuery("unknown", {}, reason, QueryPhase.DOMAIN)

    def try_moment_witness(self) -> SolverQuery | None:
        """A fixed input can discharge its own rounding guard much faster.

        A grouped AVG can make even the all-input domain check expensive.
        As in _reachable_exclusion, replay must rule out every exclusion
        and any shared outcome on the same input. A failed trial conveys
        no information about the domain or the mismatch.
        """
        problem = self.problem
        if not self.requested or problem.semantic_proof or problem.witness_check is not WitnessCheck.DISJOINT:
            return None
        hint = moment_inputs.deviation_groups(problem)
        if hint is not None:
            kind = replay.SearchKind.DEVIATION
        elif problem.soundness_exclusions:
            hint = moment_inputs.integer_mean_triple(problem, fixed_group=True)
            kind = replay.SearchKind.INTEGER_MEAN
        else:
            return None
        # With pinned measurements this is already the requested replay.
        # Reserve a separate half for unrestricted input discovery only.
        parts = 1 if problem.script.restricted and kind is replay.SearchKind.DEVIATION else 2
        if hint is None or not (budget := self.budget.share(parts, 6800)):
            return None
        suggestion = replay.Suggestion(kind, hint)
        return replay.confirm_witness(problem, self.solver, self.requested, budget, suggestion=suggestion)

    def _reachable_exclusion(self) -> SolverQuery:
        # A failing guard on one database rules out a universal proof.
        # Another database can still witness a mismatch if every guard
        # is total there for every legal execution on both sides.
        problem = self.problem
        method = problem.method if problem.method is Method.GUARDED else None
        # A separate witness theorem may cover both possible outcomes of
        # a checked projection. It never discharges a domain obligation.
        if problem.scalar_separation is not None and (part := self.budget.share(2, 8000)) is not None:
            separated = replay.confirm_scalar_separation(problem, self.solver, part, self.requested)
            if separated is not None:
                return separated
        if problem.requires_replay:
            # Replay rules out every exclusion, including those depending on
            # unknown functions, on the same proposed input.
            witness = replay.confirm_witness(problem, self.solver, self.requested, self.budget)
            if witness is not None:
                return witness
        elif (witness := self._probe_mismatch("in_domain_mismatch", smt.TRUE, self.budget, decide=True)) is not None:
            if witness.status == "sat" or witness.evidence is QueryPhase.SAT_WITHOUT_MODEL:
                return self._classify(witness)
            if witness.status == "unsat":
                method = ReportMethod.SMT

        # Attribute the disjunction only when all live arms agree.
        reasons = {b.domain_reason for b in problem.soundness_exclusions if b.predicate != smt.FALSE}
        reason = "a model-domain exclusion is reachable within the bound"
        if len(reasons) == 1 and None not in reasons:
            reason += " (" + reasons.pop() + ")"
        return SolverQuery("unknown", {}, reason, QueryPhase.DOMAIN, in_domain=method)

    def try_sampled_input(self) -> SolverQuery | None:
        """Find a promising input cheaply and check the full in-domain mismatch."""
        problem = self.problem
        comparison = problem.comparison
        if (comparison is None or comparison.input_hint is None or problem.semantic_proof
                or callable(self.requested) or problem.list_parameters
                or problem.witness_check is WitnessCheck.UNAVAILABLE):
            return None
        if not (budget := self.budget.share(3, 5000)):
            return None
        pins = replay.sample_input(problem, self.solver, budget, comparison.input_hint)
        if pins is None or budget.remaining_ms() == 0:
            return None
        if problem.requires_replay:
            suggestion = replay.Suggestion(replay.SearchKind.SAMPLED_INPUT, pins)
            return replay.confirm_witness(problem, self.solver, self.requested, budget, suggestion=suggestion)
        answer = self._probe_mismatch("sampled_input", pins, budget)
        if answer and answer.status == "sat" and answer.values:
            return self._classify(answer)
        return None

    def _floating_inputs(self, hints: Iterable[smt.Term | None]) -> SolverQuery | None:
        for hint in hints:
            if hint is None or not (budget := self.budget.share(3, 2000)):
                continue
            suggestion = replay.Suggestion(replay.SearchKind.FLOATING, hint)
            witness = replay.confirm_witness(self.problem, self.solver, self.requested, budget, suggestion=suggestion)
            if witness is not None:
                return witness
        return None

    def try_witnesses(self) -> SolverQuery | None:
        """Try cheap candidates. Never use UNSAT here to prove equality."""
        if not self.requested:
            return None
        problem = self.problem
        if problem.script.restricted and problem.witness_check is WitnessCheck.DIRECT:
            # Replaying a database already constrains the input. Keep
            # the full mismatch and leave equality to compare().
            if budget := self.budget.share(2, 5000):
                hint = witness_search.restricted_schedule(problem)
                answer = self._probe_mismatch("restricted_input", hint, budget)
                if answer and answer.status == "sat" and answer.values:
                    return self._classify(answer)
            return None
        if (problem.script.restricted and problem.witness_check is WitnessCheck.FUNCTIONS
                and (budget := self.budget.share(3, 3500)) is not None):
            # Replaying a concrete input already fixes the text columns.
            # Extra literal suggestions can obscure a cheap model. Keep
            # the full mismatch and the independent agreement check.
            hint = witness_search.restricted_schedule(problem)
            suggestion = replay.Suggestion(replay.SearchKind.RESTRICTED_INPUT, hint)
            if (found := replay.confirm_witness(problem, self.solver, self.requested, budget, suggestion=suggestion)):
                return found
        if ((group := witness_search.joined_group(problem)) is not None
                and (budget := self.budget.share(3, 4000)) is not None):
            answer = self._probe_mismatch("joined_group", group, budget)
            if answer and answer.status == "sat" and answer.values:
                return self._classify(answer)
        if problem.witness_check is WitnessCheck.DISJOINT:
            # Prefer a reproducible one-row precision boundary or NaN over
            # arbitrary rounded values picked by a cardinality probe.
            specific = (witness_search.nan_membership(problem), *witness_search.precision_collisions(problem))
            if (found := self._floating_inputs(specific)) is not None:
                return found
        if (problem.witness_check in (WitnessCheck.FUNCTIONS, WitnessCheck.DISJOINT)
                and (hint := witness_search.short_text_join(problem)) is not None
                and (budget := self.budget.share(3, 4000)) is not None):
            suggestion = replay.Suggestion(replay.SearchKind.TEXT_JOIN, hint)
            if (found := replay.confirm_witness(problem, self.solver, self.requested, budget, suggestion=suggestion)):
                return found
        if (found := self.try_sampled_input()) is not None:
            return found
        if problem.witness_check is WitnessCheck.DISJOINT:
            hints = [witness_search.separated_numeric_rows(problem)]
            if {"div", "from_Uint64"} <= dict(problem.model.binary64_primitives).keys():
                # One contributing row can expose a changed AVG argument.
                hints.append(witness_search.single_floating(problem))
            if (found := self._floating_inputs(hints)) is not None:
                return found
        hints = tuple(witness_search.exact_hints(problem))
        # A window followed by a sort can enumerate two independent
        # orderings. Reserve time to render the full witness query.
        limit = 2000 if problem.observation_kind == "sequence" else 500
        if hints and (budget := self.budget.share(5, limit)):
            for name, hint in hints:
                if budget.remaining_ms() == 0:
                    break
                probe = self._probe_mismatch(name, hint, budget)
                if probe and probe.status == "sat" and probe.values and self.budget.remaining_ms() != 0:
                    return self._classify(probe)
        return None

    def compare(self) -> SolverQuery:
        """Only switch to a residual after proving every prerequisite."""
        problem = self.problem
        residual = _schedule_residual(problem, self.solver, self.budget)
        if residual is not None:
            if not residual:
                return SolverQuery("unsat", {}, evidence=QueryPhase.ALL_SCHEDULES)
            return self._exact_branches(residual)
        if problem.preferred_branches is not None:
            return self._exact_branches(problem.preferred_branches)

        # Reserve one quarter of a finite budget for the exact decomposition.
        limit = None if self.timeout_ms is None else max(1, self.timeout_ms * 3 // 4)
        canonical = self._check(problem.semantic_mismatch, limit_ms=limit)
        if canonical.status != "unknown" or canonical.evidence is QueryPhase.SAT_WITHOUT_MODEL:
            return self._classify(canonical)
        return self._exact_branches(problem.mismatch_branches)

    def _exact_branches(self, branches: tuple[MismatchBranch, ...]) -> SolverQuery:
        """One confirmed SAT suffices. UNSAT requires the entire cover."""
        if not branches:
            raise SolverError("an exact mismatch portfolio cannot be empty")
        first_unknown = None
        for index, branch in enumerate(branches, start=1):
            label = f"branch {index}/{len(branches)} ({branch.name})"
            if self.budget.remaining_ms() == 0:
                first_unknown = first_unknown or f"global solver deadline expired before {label}"
                break
            answer = self._check(branch)
            if answer.status == "sat":
                if branch.witness_error_side:
                    answer = replace(answer, witness_error_side=branch.witness_error_side)
                return self._classify(answer)
            if answer.evidence is QueryPhase.SAT_WITHOUT_MODEL:
                return answer
            if answer.status == "unknown" and first_unknown is None:
                first_unknown = f"{label}: {answer.reason or 'solver returned unknown'}"
        if first_unknown is not None:
            reason = f"counterexample decomposition remains unresolved; first: {first_unknown}"
            return SolverQuery("unknown", {}, reason)
        return SolverQuery("unsat", {})


def query_solver(
    problem: Problem,
    solver: str | Path,
    requested_values: RequestedValues = (),
    timeout_ms: int | None = None,
) -> SolverQuery:
    """Check the current script, including any extra assumptions, without issuing a verdict."""
    problem.require_comparison()
    session = _ComparisonSolver(problem, solver, requested_values, timeout_ms)
    if (answer := session.try_moment_witness()) is not None:
        return answer
    if (answer := session.check_domain()) is not None:
        return answer
    if problem.semantic_proof:
        return SolverQuery("unsat", {})
    if (answer := session.try_witnesses()) is not None:
        return answer
    return session.compare()


def query_diagnostic_obligations(
    problem: Problem,
    branches: Iterable[MismatchBranch],
    solver: str | Path,
    timeout_ms: int,
    *,
    include_inputs: bool = False,
    extra_values: tuple[smt.Term, ...] = (),
    confirm_input: Callable[[Mapping[str, bool | int | str]], smt.Term] | None = None,
) -> Iterator[SolverQuery]:
    """Raw predicate checks under a separate deadline, without proof classification.

    Iteration can stop after an inconclusive prerequisite. Replacing the marked
    obligation preserves the database/model constraints, not the mismatch.
    Request diagnostic symbols alongside the inputs to observe the same
    satisfying assignment. Neither the problem nor its verdict is modified.
    For a text abstraction the caller can require a second, universal
    check of a predicate on the proposed input under the same deadline.
    """
    if confirm_input is not None and (not include_inputs or not problem.can_confirm_scalar_input):
        raise VerificationError("expected a replayable diagnostic with scalar inputs")

    def requested(remaining):
        return (problem.witness_values(remaining) if include_inputs else ()) + extra_values

    def check(branch, budget):
        diagnostic = problem.probe(branch)
        answer = smt_process.query_obligation(diagnostic, solver, requested if include_inputs or extra_values else (), budget, branch)
        if confirm_input is not None and answer.status == "sat":
            values = answer.values
            if text_witness_error(problem, values) or not replay.forced_on_input(
                    problem, solver, budget, replay.input_constraints(problem, values), confirm_input(values)):
                answer = SolverQuery("unknown", {}, "diagnostic is not established on the decoded input")
        return answer

    budget = SolverBudget.start(timeout_ms)
    sample = None
    if confirm_input is not None and problem.model.abstract_text:
        sample = next(witness_search.literal_text(problem, require_present=False), None)
    for branch in branches:
        if sample is not None and (part := budget.share(3, 1500)) is not None:
            # A canonical text often fixes an otherwise uninterpreted
            # parser. Replay the caller's full claim with only the inputs
            # fixed. A failed trial cannot rule out the original branch.
            name, hint = sample
            answer = check(MismatchBranch(name, smt.and_(branch.predicate, hint)), part)
            if answer.status == "sat":
                yield answer
                continue
        yield check(branch, budget)


def solve(
    problem: Problem,
    solver: str | Path,
    row_bound: RowBound | None = None,
    timeout_ms: int | None = None,
) -> Result:
    """Classify the full comparison. Only its original domain supports a proof."""
    problem.require_original_domain()
    problem.check_bound(row_bound)
    return _solve(problem, solver, timeout_ms, fixed_input=False)


def replay_input(
    problem: Problem,
    solver: str | Path,
    tables: Mapping[str, list[dict[str, Any]]],
    parameters: Mapping[str, Any] | None = None,
    *,
    timeout_ms: int | None = None,
) -> Result:
    """Consume one fresh comparison to recheck a single proposed counterexample.

    The input may be infeasible, or no mismatch may exist for that input.
    Either way an UNSAT answer here says nothing about other databases.
    """
    problem.require_original_domain()
    bind_input(problem, tables, parameters)
    return _solve(problem, solver, timeout_ms, fixed_input=True)


def solve_observed(
    problem: Problem,
    solver: str | Path,
    observations: Iterable[smt.Term],
    timeout_ms: int | None,
    *,
    fixed_input: bool,
) -> tuple[Result, Mapping[str, bool | int | str]]:
    """Return one model for inspection, with the same verdict rules as solve.

    An observer may read more terms than a witness contains. These values
    describe one execution only. In particular a confirmed difference need
    not force any particular intermediate function result.
    """
    if not fixed_input:
        problem.require_original_domain()
    if problem.list_parameters:
        raise VerificationError("model inspection does not support list parameters")
    requested = tuple(dict.fromkeys((*problem.witness_values(), *observations)))
    query = query_solver(problem, solver, requested, timeout_ms)
    return _verdict(problem, query, fixed_input=fixed_input), query.values


def _solve(problem: Problem, solver: str | Path, timeout_ms: int | None, *,
           fixed_input: bool) -> Result:
    # Even a constant query with no input columns may have status flags
    # to read on SAT. Abstract function replay needs the input terms alone.
    defer_witness = (problem.list_parameters or problem.semantic_proof
                     or (problem.witness_errors is not None and not problem.requires_replay))
    requested = problem.witness_values if defer_witness else problem.witness_values()
    query = query_solver(problem, solver, requested, timeout_ms)
    return _verdict(problem, query, fixed_input=fixed_input)


def _verdict(problem: Problem, query: SolverQuery, *, fixed_input: bool) -> Result:
    """The sole conversion from solver evidence to a comparison verdict."""
    problem.require_comparison()
    row_bound = problem.row_bound
    if query.status == "unsat":
        if fixed_input:
            return Result("WITNESS_NOT_REPRODUCED", row_bound, semantic_mode=problem.semantic_mode)
        problem.require_original_domain()
        if problem.semantic_mode is not None and problem.uses_structural_reduction:
            return Result("VERIFIED_BOUNDED", row_bound, input_semantic_mode=problem.semantic_mode)
        return Result("VERIFIED_BOUNDED", row_bound, semantic_mode=problem.semantic_mode)
    if query.status == "unknown":
        if (query.evidence is QueryPhase.SAT_WITHOUT_MODEL and not problem.requires_replay and not problem.semantic_proof
                and not problem.list_parameters and not problem.script.bounded_text_inputs):
            return Result("COUNTEREXAMPLE", row_bound, reason=query.reason)
        return Result("UNKNOWN", row_bound, reason=query.reason, semantic_mode=problem.semantic_mode,
                      in_domain_proof_method=query.in_domain_proof_method)
    if query.status != "sat":
        raise SolverError(f"unexpected solver status {query.status!r}")

    replay = query.evidence if isinstance(query.evidence, WitnessMethod) else None
    if problem.semantic_proof or not problem.accepts_witness(replay):
        raise SolverError("solver evidence does not establish a witness under this comparison's semantics")
    routing = query.routing
    if routing is not None and (problem.model.routes is None or not problem.model.routes.supports(routing)):
        raise SolverError("routing evidence does not match the encoded task assignments")
    if problem.model.routes is not None and routing is None:
        routing = RoutingEvidence.SYMBOLIC
    disjoint = problem.witness_check is WitnessCheck.DISJOINT
    try:
        inputs = decode_model_inputs(problem, query.values, binary64_bits=disjoint)
    except ListWitnessError as error:
        return Result("UNKNOWN", row_bound, reason=str(error), semantic_mode=problem.semantic_mode)
    return Result("COUNTEREXAMPLE", row_bound, witness_error_side=query.witness_error_side,
                  witness_method=replay.code if replay is not None else None,
                  witness_routing=routing.value if routing is not None else None,
                  input_semantic_mode=problem.semantic_mode if disjoint else None, **inputs)
