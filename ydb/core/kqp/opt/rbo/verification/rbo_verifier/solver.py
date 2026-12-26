"""Interpret the residual proof obligations and classify the evidence.

Check the model domain first, then the semantic mismatch. A heuristic
may provide a concrete witness or a sufficient proof, never a verdict
from a failed attempt. Each exact portfolio must cover the full mismatch.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
from typing import Any, Callable, Iterable, Iterator, Mapping

from . import replay, smt, smt_process
from .bounds import RowBound
from .errors import SolverError, VerificationError
from .list_parameters import ListWitnessError
from .methods import Method, ReportMethod, WitnessMethod
from .outcomes import MismatchBranch
from .problem import Problem, Result
from .smt_process import QueryPhase, RequestedValues, SolverBudget, SolverQuery
from .witness import bind_input, decode_model_inputs, text_witness_error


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

    def discharged(branch: MismatchBranch) -> bool:
        return branch.predicate == smt.FALSE or smt_process.query_obligation(problem, solver, (), probe, branch).status == "unsat"

    # A guessed execution or pairing can fail even on identical plans.
    # Only a complete proof succeeds. Never combine partial proofs.
    for proof in problem.sufficient_proofs:
        if all(discharged(b) for b in proof.checks):
            if proof.abstract_residual is not None and discharged(proof.abstract_residual):
                return ()
            return proof.residual
    return None


def _abstract_mismatch_reason(problem: Problem) -> str:
    """A SAT model does not identify which abstraction is responsible."""
    if problem.disjointness_blocker is not None and not problem.can_check_disjointness:
        return "outcome replay requires an explicit binary64 model"
    if problem.omitted_text_error:
        return "a common text-size error in an omitted buffered result could mask this mismatch"
    sources = []
    if problem.abstract_udf:
        sources.append("uninterpreted function or opaque input")
    if problem.abstract_text:
        sources.append("byte-string function")
    if problem.semantic_mode is not None:
        sources.append("binary64 primitive or visitation/flush order")
    if problem.abstract_integral_average:
        sources.append("integral AVG rounding")
    if len(sources) > 1:
        return f"possible mismatch under multiple abstractions ({', '.join(sources)}). Exact replay is required"
    if problem.abstract_udf:
        return "uninterpreted function or opaque input admits a mismatch requiring exact replay"
    if problem.abstract_text:
        return "byte-string function abstraction admits a mismatch; exact replay is required"
    if problem.semantic_mode is not None:
        return ("binary64 primitive abstraction or visitation/flush order admits a mismatch; "
                "the all-schedules sufficient proof is inconclusive")
    assert problem.abstract_integral_average
    return "the abstract integral AVG carrier admits a possible mismatch; exact binary64 replay is required"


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

    def _check(self, branch: MismatchBranch | None, *, limit_ms: int | None = None,
               budget: SolverBudget | None = None, probe: bool = False) -> SolverQuery:
        if probe and branch is None:
            raise VerificationError("a probe needs its own predicate")
        # A witness probe changes what is asserted. Its model still
        # describes this comparison, including the side that failed.
        problem = self.problem
        query = problem.probe(branch) if probe else problem
        # Abstract SAT needs independent replay, including the direction
        # of failure. Only request a concrete model for an exact comparison.
        requested = self.requested
        if problem.requires_replay:
            requested = ()
        elif problem.script.bounded_text_inputs:
            requested = self._values_with_text_inputs
        return smt_process.query_obligation(
            query, self.solver, requested, budget or self.budget, branch, limit_ms,
            witness_errors=problem.witness_errors,
        )

    def _classify(self, answer: SolverQuery) -> SolverQuery:
        if answer.status != "sat":
            return answer
        problem = self.problem
        if problem.requires_replay:
            witness = replay.confirm_witness(problem, self.solver, self.requested, self.budget)
            return witness or SolverQuery("unknown", {}, _abstract_mismatch_reason(problem), QueryPhase.UNCONFIRMED)
        if problem.script.bounded_text_inputs and (reason := text_witness_error(problem, answer.values)):
            return SolverQuery("unknown", {}, reason, QueryPhase.UNCONFIRMED)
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
            return self._reachable_exclusion(domain.predicate)
        reason = "could not rule out a model-domain exclusion: " + (answer.reason or "solver returned unknown")
        return SolverQuery("unknown", {}, reason, QueryPhase.DOMAIN)

    def _reachable_exclusion(self, excluded: smt.Term) -> SolverQuery:
        # A failing guard on one database rules out a universal proof.
        # Another database can still witness a mismatch if every guard
        # is total there for every legal execution on both sides.
        problem = self.problem
        method = problem.method if problem.method is Method.GUARDED else None
        if problem.requires_replay:
            # Replay rules out every exclusion, including those depending on
            # unknown functions, on the same proposed input.
            witness = replay.confirm_witness(problem, self.solver, self.requested, self.budget)
            if witness is not None:
                return witness
        elif problem.semantic_mismatch is not None:
            in_domain = smt.and_(problem.semantic_mismatch.predicate, smt.not_(excluded))
            if in_domain != smt.FALSE:
                branch = MismatchBranch("in_domain_mismatch", in_domain)
                witness = self._check(branch, probe=True)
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

    def try_witnesses(self) -> SolverQuery | None:
        """Try cheap candidates. Never use UNSAT here to prove equality."""
        if not self.requested:
            return None
        problem = self.problem
        if problem.can_check_disjointness and {"div", "from_Uint64"} <= dict(problem.binary64_primitives).keys():
            # One contributing row can expose a changed AVG argument.
            hint = replay.single_double_candidate(problem)
            if hint is not None and (budget := self.budget.share(3, 2000)):
                witness = replay.confirm_witness(problem, self.solver, self.requested, budget, ground_hint=hint)
                if witness is not None:
                    return witness
        candidates = list(replay.bit_candidates(problem))
        if (single := replay.single_row_candidate(problem)) is not None:
            candidates.append(single)
        if candidates and (budget := self.budget.share(5, 500)):
            for candidate in candidates:
                if budget.remaining_ms() == 0:
                    break
                probe = self._check(candidate, probe=True, budget=budget)
                if probe.status == "sat" and probe.values and self.budget.remaining_ms() != 0:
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
            if not problem.preferred_branches:
                raise SolverError("preferred exact mismatch portfolio has no branches")
            return self._exact_branches(problem.preferred_branches)
        if problem.mismatch_branches is None:
            return self._classify(self._check(None))
        if not problem.mismatch_branches:
            raise SolverError("exact mismatch decomposition has no branches")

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

    budget = SolverBudget.start(timeout_ms)
    for branch in branches:
        diagnostic = problem.probe(branch)
        answer = smt_process.query_obligation(diagnostic, solver, requested if include_inputs or extra_values else (), budget, branch)
        if confirm_input is not None and answer.status == "sat":
            values = answer.values
            if text_witness_error(problem, values) or not replay.forced_on_input(
                    problem, solver, budget, replay.input_constraints(problem, values), confirm_input(values)):
                answer = SolverQuery("unknown", {}, "diagnostic is not established on the decoded input")
        yield answer


def solve(
    problem: Problem,
    solver: str | Path,
    row_bound: RowBound | None = None,
    timeout_ms: int | None = None,
) -> Result:
    """Classify the full comparison. Only its original domain supports a proof."""
    problem.require_original_domain()
    return _solve(problem, solver, problem.checked_bound(row_bound), timeout_ms, fixed_input=False)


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
    bound = problem.checked_bound(None)
    bind_input(problem, tables, parameters)
    return _solve(problem, solver, bound, timeout_ms, fixed_input=True)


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
    bound = problem.checked_bound(None)
    if problem.list_parameters:
        raise VerificationError("model inspection does not support list parameters")
    requested = tuple(dict.fromkeys((*problem.witness_values(), *observations)))
    query = query_solver(problem, solver, requested, timeout_ms)
    return _verdict(problem, query, bound, fixed_input=fixed_input), query.values


def _solve(problem: Problem, solver: str | Path, row_bound: RowBound, timeout_ms: int | None, *,
           fixed_input: bool) -> Result:
    # Even a constant query with no input columns may have status flags
    # to read on SAT. Abstract function replay needs the input terms alone.
    defer_witness = (problem.list_parameters or problem.semantic_proof
                     or (problem.witness_errors is not None and not (problem.abstract_udf or problem.abstract_text)))
    requested = problem.witness_values if defer_witness else problem.witness_values()
    query = query_solver(problem, solver, requested, timeout_ms)
    return _verdict(problem, query, row_bound, fixed_input=fixed_input)


def _verdict(problem: Problem, query: SolverQuery, row_bound: RowBound, *, fixed_input: bool) -> Result:
    """The sole conversion from solver evidence to a comparison verdict."""
    if query.status == "unsat":
        if fixed_input:
            return Result("WITNESS_NOT_REPRODUCED", row_bound, semantic_mode=problem.semantic_mode)
        problem.require_original_domain()
        if problem.semantic_mode is not None and problem.uses_structural_reduction:
            return Result("VERIFIED_BOUNDED", row_bound, input_semantic_mode=problem.semantic_mode)
        return Result("VERIFIED_BOUNDED", row_bound, semantic_mode=problem.semantic_mode)
    if query.status == "unknown":
        if (query.evidence is QueryPhase.SAT_WITHOUT_MODEL and not problem.requires_replay
                and not problem.list_parameters and not problem.script.bounded_text_inputs):
            return Result("COUNTEREXAMPLE", row_bound, reason=query.reason)
        return Result("UNKNOWN", row_bound, reason=query.reason, semantic_mode=problem.semantic_mode,
                      in_domain_proof_method=query.in_domain_proof_method)
    if query.status != "sat":
        raise SolverError(f"unexpected solver status {query.status!r}")

    replayed = isinstance(query.evidence, WitnessMethod)
    disjoint = query.evidence in (WitnessMethod.DISJOINT_OUTCOMES, WitnessMethod.BINARY64_GROUND)
    if problem.requires_replay != replayed or problem.can_check_disjointness != disjoint:
        raise SolverError("solver evidence does not establish a witness under this comparison's semantics")
    try:
        inputs = decode_model_inputs(problem, query.values, binary64_bits=disjoint)
    except ListWitnessError as error:
        return Result("UNKNOWN", row_bound, reason=str(error), semantic_mode=problem.semantic_mode)
    return Result("COUNTEREXAMPLE", row_bound, witness_error_side=query.witness_error_side,
                  witness_method=query.evidence.code if replayed else None,
                  input_semantic_mode=problem.semantic_mode if disjoint else None, **inputs)
