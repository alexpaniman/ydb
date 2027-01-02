"""Run one bounded comparison of snapshots, a native pair or a result bundle.

The caller handles argument parsing, sweeps and plan chains. Construction
prepares a complete problem or a restricted search. Only the complete
comparison can establish equivalence over the requested domain.
"""

from __future__ import annotations

import hashlib
import time
from argparse import Namespace
from dataclasses import dataclass
from functools import partial
from typing import TYPE_CHECKING, Callable

from .admission import union_catalog
from .bound_reports import sampled_witness
from .bounds import RowBound, at_most_rows, bound_json, default_rows
from .bundle import build_bundle_problem, load_bundle
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .diagnostics import NonemptyOutputObserver, diagnose_nonempty_outputs
from .errors import DecimalAccumulatorLimit, RowConstructionLimit
from .explanations import (
    explain_example, explain_inconclusive, optional_output_comparison, pair_limit_diagnostic, runtime_warnings,
)
from .input_options import requested_fields, resolve_input_bounds, unresolved_restrictions
from .ir import (
    NativeContextBoundary, NativeWindowProgram, ResultObservation, Snapshot, SnapshotError,
    load_snapshot, parse_snapshot_bytes,
)
from .methods import Method, ReportMethod
from .native_context import NativeContextCheck
from .native_pair import (
    explicit_pair, load_native_pair, partition_expansion, replay_scalar_products, replay_windows,
)
from .problem import Problem
from .stages import TASKS
from .verify import (
    ObservationSchemaMismatch, SchemaMismatch, SolverError, VerificationError, WindowBoundError, build_problem,
    build_transformation_pair_problem, build_transformation_prefix_problem, native_context_requirement, solve,
)

if TYPE_CHECKING:
    from .average_probe import CompactAverageProbe, MomentProbe
    from .guard_probe import GuardProbe


def _lookup_witness(problem, solver, bound, timeout_ms):
    """Lift only a concrete difference on all original result slots."""
    try:
        result = solve(problem, solver, problem.row_bound, timeout_ms)
    except VerificationError:
        return None
    verdict = sampled_witness(result, bound, sparse=True)
    if verdict is not None and problem.observation_kind is not None:
        verdict["observation_kind"] = problem.observation_kind
    return verdict


def _capture_identity(pairs, hashes):
    """Only the loader identifies the archives. It cannot supply any part of the verdict."""
    if not isinstance(hashes, dict) or hashes.keys() != {"native_capture_sha256", "native_structure_sha256"}:
        raise SnapshotError("a native capture must provide only the capture and result archive hashes")
    capture = hashes["native_capture_sha256"]
    slots = hashes["native_structure_sha256"]
    if not isinstance(capture, str) or not capture or not isinstance(slots, list) or not (
        isinstance(pairs, (tuple, list)) and pairs and len(pairs) == len(slots)
    ):
        raise SnapshotError("a native capture needs hashes for every result pair")
    for pair, slot in zip(pairs, slots, strict=True):
        if (not isinstance(pair, (tuple, list)) or len(pair) != 2 or not isinstance(slot, dict)
                or slot.keys() != {"before", "after"} or not all(isinstance(d, str) and d for d in slot.values())):
            raise SnapshotError("a native capture needs two archive hashes per result pair")
    return {"native_capture_sha256": capture, "native_structure_sha256": [dict(slot) for slot in slots]}


class _InvalidRequest(ValueError):
    """A CLI argument cannot be applied to this comparison."""


_Plan = Snapshot | NativeWindowProgram
_Pair = tuple[_Plan, _Plan]


@dataclass(frozen=True, slots=True, kw_only=True)
class _Comparison:
    """Loaded input, observation and domain to preserve through every retry."""

    options: Namespace
    pairs: tuple[_Pair, ...]
    bound: RowBound
    observation: Snapshot | ResultObservation | None
    observer: NonemptyOutputObserver | None
    native_loader: Callable | None
    digests: dict[str, str] | None
    boundaries: tuple[NativeContextBoundary, ...]
    context_prover: NativeContextCheck | None
    required_context: str | None

    @property
    def bundle(self) -> bool:
        # Even a single-slot semantic bundle uses the buffered-result builder.
        return self.options.bundle is not None or len(self.pairs) != 1

    @property
    def pair(self) -> _Pair:
        if self.bundle:
            raise VerificationError("a single-plan check cannot drop buffered results")
        return self.pairs[0]

    @property
    def native(self) -> bool:
        return self.native_loader is not None or self.options.capture is not None

    @property
    def physical(self) -> bool:
        options = self.options
        return not (options.diagnostic_transformation_pair or options.diagnostic_transformation_prefix
                    or options.explicit_rows or options.emit_smt is not None or self.observer is not None)

    @property
    def pair_search_enabled(self) -> bool:
        options = self.options
        return (options.diagnostic_transformation_pair and not options.explicit_rows and self.observer is None
                and options.emit_smt is None and options.solver is not None and self.observation is not None)

    @property
    def logical_pair_search(self) -> bool:
        return self.pair_search_enabled and not any(isinstance(p, NativeWindowProgram) for p in self.pair)

    @property
    def pair_diagnostics(self) -> bool:
        return self.logical_pair_search and self.required_context is None

    def build(self, solver_ms: int, *, bound: RowBound | None = None, structural_only=False) -> Problem | None:
        """Use the same observation on every attempt, including smaller witness searches."""
        bound = self.bound if bound is None else bound
        problem = self._build_at(bound, solver_ms, structural_only)
        if problem is not None and problem.evidence is not None:
            problem.evidence.require(self.pairs, bound, self.observation)
        return problem

    def _build_at(self, bound: RowBound, solver_ms: int, structural_only: bool) -> Problem | None:
        kwargs: dict[str, object] = {} if self.observer is None else {"boundary_observer": self.observer}
        if self.physical:
            kwargs["use_physical_congruence"] = True
        if self.bundle:
            return build_bundle_problem(self.pairs, bound, solver_ms, **kwargs)
        if self.options.explicit_rows:
            kwargs["explicit_rows"] = True
        if structural_only:
            kwargs["structural_only"] = True
        if self.options.diagnostic_transformation_pair:
            if self.required_context is not None:
                kwargs.update(required_native_context=self.required_context, native_boundaries=self.boundaries)
            if self.context_prover is not None:
                kwargs["native_context_prover"] = self.context_prover
            return build_transformation_pair_problem(
                *self.pair, bound, solver_ms, observation_snapshot=self.observation, **kwargs)
        if self.options.diagnostic_transformation_prefix:
            return build_transformation_prefix_problem(*self.pair, bound, solver_ms, **kwargs)
        return build_problem(*self.pair, bound, solver_ms, **kwargs)


def _load(options, metadata, native_loader, capture_loader, observation_loader, context_prover) -> _Comparison:
    observation = digests = prover = None
    boundaries = ()
    if options.capture is not None:
        pairs, hashes = capture_loader(options.capture)
        metadata.update(_capture_identity(pairs, hashes))
    elif options.bundle is not None:
        pairs = load_bundle(options.bundle)
    elif native_loader is not None:
        before, after, observation, digests = load_native_pair(
            options.before, options.after, options.diagnostic_observation_snapshot, native_loader, observation_loader)
        if isinstance(observation, NativeContextBoundary):
            raise VerificationError("a context-only boundary cannot establish the original observation")
        if isinstance(observation, ResultObservation):
            metadata["observation_source"] = "native_terminal_sort"
        metadata["native_structure_sha256"] = digests
        boundaries = tuple(plan for plan in (before, after) if isinstance(plan, NativeContextBoundary))
        if boundaries and not options.diagnostic_transformation_pair:
            raise VerificationError("a context-only boundary requires a native transformation pair")
        before = before.snapshot if isinstance(before, NativeContextBoundary) else before
        after = after.snapshot if isinstance(after, NativeContextBoundary) else after
        if (observation is not None and context_prover is not None
                and not isinstance(before, NativeWindowProgram) and not isinstance(after, NativeWindowProgram)):
            prover = NativeContextCheck(
                before, after, digests["before"], digests["after"],
                partial(context_prover, options.before, options.after, dict(digests)),
            )
        pairs = ((before, after),)
    else:
        try:
            if options.diagnostic_observation_snapshot is not None:
                source = options.diagnostic_observation_snapshot.read_bytes()
                metadata["observation_snapshot_sha256"] = hashlib.sha256(source).hexdigest()
                observation = parse_snapshot_bytes(source, options.diagnostic_observation_snapshot)
            pairs = ((load_snapshot(options.before), load_snapshot(options.after)),)
        except OSError as error:
            raise _InvalidRequest(f"cannot read snapshot: {error}") from error

    if native_loader is not None or options.capture is not None:
        if warnings := list(runtime_warnings(pairs)):
            metadata["runtime_warnings"] = warnings
    bound = options.rows
    if requested_fields(options):
        try:
            bound = resolve_input_bounds(options, union_catalog(pairs))
        except ValueError as error:
            raise _InvalidRequest(str(error)) from error
        metadata.update(bound_json(bound))
    required = None
    for boundary in boundaries:
        required = native_context_requirement(boundary, bound)
        if required is not None:
            break
    return _Comparison(
        options=options, pairs=pairs, bound=bound, observation=observation,
        observer=NonemptyOutputObserver() if options.diagnose_nonempty_output else None,
        native_loader=native_loader, digests=digests, boundaries=boundaries,
        context_prover=prover, required_context=required,
    )


@dataclass(frozen=True, slots=True)
class _WitnessSearch:
    """A smaller domain. An UNSAT answer here cannot prove the original claim."""

    problem: Problem
    limit: str
    fallback: dict | None = None


@dataclass(frozen=True, slots=True)
class _Probe:
    """A possible failure of a premise. It cannot decide equivalence."""

    query: GuardProbe | CompactAverageProbe | MomentProbe
    endpoint_report: dict | None = None
    full_problem: Problem | None = None


@dataclass(frozen=True, slots=True)
class _Inconclusive:
    report: dict

    def __post_init__(self):
        if self.report.get("status") != "UNKNOWN":
            raise VerificationError("a diagnostic cannot establish a comparison verdict")


@dataclass(frozen=True, slots=True)
class _EarlySearch:
    """A concrete database and a smaller symbolic bound are independent probes."""

    symbolic: RowBound | None
    concrete: bool = False


def _early_search(request: _Comparison, solver_ms: int) -> _EarlySearch | None:
    if solver_ms < 1000 or request.options.solver is None:
        return None
    if request.pair_diagnostics and not request.boundaries:
        from .lookup_samples import has_aggregate_probe
        from .row_samples import join_sample
        sample = join_sample(request.pair, request.bound)
        if sample is not None or any(has_aggregate_probe(s, request.bound) for s in request.pair):
            return _EarlySearch(sample, concrete=True)
        return None
    if not (request.native and request.physical):
        return None
    from .physical_scalar import lookup_source_bound

    sample = lookup_source_bound(request.pairs, request.bound)
    if sample is None and default_rows(request.bound) > 1:
        # A single matching pair can distinguish a packed NaN key from
        # scalar equality. Solve the complete comparison on that subset
        # before expanding large products. Only a decoded mismatch lifts.
        if any(isinstance(after, Snapshot) and after.has_decimal_peer_key for _, after in request.pairs):
            sample = at_most_rows(request.bound, 1)
    return _EarlySearch(sample) if sample is not None else None


def _sample_problem(request: _Comparison, sample: RowBound, solver_ms: int) -> Problem | None:
    try:
        if request.pair_diagnostics:
            return request.build(solver_ms, bound=sample)
        # Even the other slots must be checked. Their errors could mask
        # a mismatch at the checked join.
        if request.bundle:
            return build_bundle_problem(request.pairs, sample, solver_ms)
        return build_problem(*request.pair, sample, solver_ms)
    except VerificationError:
        return None  # Try the original problem and its full diagnostics.


def _explicit_retry(request: _Comparison, solver_ms: int, failure: VerificationError) -> Problem | _WitnessSearch:
    problem = explicit_pair(
        request.pair, request.options, request.native_loader, request.digests,
        request.observation, request.bound, solver_ms, failure,
    )
    if problem.row_bound == request.bound:
        return problem
    return _WitnessSearch(problem, str(failure))


def _endpoint_limit(request: _Comparison, solver_ms: int, error: VerificationError) -> _Inconclusive | _WitnessSearch:
    from . import endpoint_probe
    from .physical_scalar import witness_bound
    from .row_samples import witness_sample

    try:
        report = endpoint_probe.explain(request.pairs, request.bound)
    except ValueError:
        report = None
    if report is not None:
        report["construction_limit"] = str(error)

    # A conditional proof can still be defeated on a smaller input to
    # the complete comparison. Keep the report if that search fails.
    sample = witness_bound(request.pairs, request.bound)
    if sample is None and report is None and not request.bundle:
        # Keep the entire stage graph and both results. A matching sample
        # cannot establish the requested bound, even by a structural proof.
        sample = witness_sample(request.pair, request.bound, sweep=request.options.row_bounds or ())
    if sample is not None and request.options.solver is not None:
        try:
            return _WitnessSearch(request.build(solver_ms, bound=sample), str(error), report)
        except ValueError:
            pass
    if report is not None:
        return _Inconclusive(report)
    raise error


def _pair_limit(request: _Comparison, error, solver_ms: int) -> _Inconclusive | None:
    if not request.pair_diagnostics:
        return None
    report = pair_limit_diagnostic(
        error, request.pair, request.observation, request.bound, solver_ms, request.options.solver, request.boundaries,
    )
    return _Inconclusive(report) if report is not None else None


def _recover(
    request: _Comparison, solver_ms: int, error: VerificationError, window_error: VerificationError | None,
) -> Problem | _WitnessSearch | _Inconclusive:
    """A failed row construction can admit a window proof, a witness or a diagnosis."""
    if not isinstance(error.__cause__, (RowConstructionLimit, DecimalAccumulatorLimit)):
        raise error
    if request.native and request.physical:
        return _endpoint_limit(request, solver_ms, error)
    if not request.pair_diagnostics:
        raise error
    if isinstance(window_error, WindowBoundError):
        raise window_error
    if request.native_loader is not None and not request.boundaries:
        problem = replay_scalar_products(
            request.options, request.native_loader, request.digests, request.pair,
            request.observation, request.bound, solver_ms,
        )
        if problem is not None:
            return problem
    if window_error is None and (report := _pair_limit(request, error, solver_ms)) is not None:
        return report
    if (request.native_loader is None or request.boundaries or request.options.rows <= 2
            or not isinstance(error.__cause__, RowConstructionLimit)
            or any(s.stage_graph is not None for s in request.pair)):
        raise window_error or error
    return _explicit_retry(request, solver_ms, window_error or error)


def _try_probe(request: _Comparison, solver_ms: int) -> Problem | _Probe | None:
    """Give an exact proof priority over every diagnostic search."""
    if request.options.rows < 2 or solver_ms < 1000 or request.options.solver is None:
        return None
    if request.native and request.physical and not request.bundle:
        from . import average_probe
        if not average_probe.endpoint_candidate(*request.pair, request.bound):
            return None
        prepare = partial(average_probe.prepare_endpoint, *request.pair, request.bound, solver_ms)
        endpoint = True
    elif request.logical_pair_search:
        from . import average_probe, guard_probe
        args = (*request.pair, request.observation, request.bound, solver_ms)
        endpoint = False
        if request.required_context is not None:
            if not request.boundaries or not all(b.only_scalar_guards for b in request.boundaries):
                return None
            prepare = partial(guard_probe.prepare_assigned_join, *args, request.boundaries)
        elif request.options.rows > 2 and guard_probe.applicable(*request.pair):
            prepare = partial(guard_probe.prepare, *args)
        elif average_probe.applicable(*request.pair, request.bound):
            prepare = partial(average_probe.prepare, *args)
        else:
            return None
    else:
        return None

    problem = request.build(solver_ms, structural_only=True)
    if problem is not None:
        return problem
    try:
        query, report = prepare() if endpoint else (prepare(), None)
        return _Probe(query, report) if query is not None else None
    except ValueError:
        return None  # The complete evaluator can still run.


def _prepare(request: _Comparison, solver_ms: int) -> Problem | _Probe | _WitnessSearch | _Inconclusive:
    window_error = None
    if request.pair_search_enabled and request.native_loader is not None and not request.boundaries:
        if all(isinstance(s, NativeWindowProgram) and not s.assigned_count_join for s in request.pair):
            try:
                return request.build(solver_ms)
            except WindowBoundError:
                raise  # A bound diagnostic can recheck both complete programs.
            except VerificationError as mismatch:
                return _explicit_retry(request, solver_ms, mismatch)
        if request.pair_diagnostics and partition_expansion(request.pair):
            # A rejected window proof must still allow explicit comparison
            # of a changed kernel.
            try:
                problem = replay_windows(
                    request.options, request.native_loader, request.digests,
                    request.observation, request.bound, solver_ms,
                )
                if problem is not None:
                    return problem
            except VerificationError as error:
                window_error = error

    attempt = _try_probe(request, solver_ms)
    if isinstance(attempt, _Probe):
        return attempt
    if attempt is None:
        try:
            attempt = request.build(solver_ms)
        except VerificationError as error:
            return _recover(request, solver_ms, error, window_error)
    if request.pair_diagnostics and request.options.rows == 2 and solver_ms >= 1000:
        from . import guard_probe
        # The two-row model is also the full model. Save it for the
        # normal solver when this faster diagnostic finds no example.
        if query := guard_probe.at_bound(attempt, request.bound):
            return _Probe(query, full_problem=attempt)
    return attempt


def _remaining(started: float, milliseconds: int | None) -> int | None:
    if milliseconds is None:
        return None
    return max(1, milliseconds - int(1000 * (time.monotonic() - started)))


def _early_difference(request: _Comparison, search: _EarlySearch, construction_ms: int | None, solver_ms: int):
    """Offer concrete inputs first, then a smaller symbolic domain.

    Share the search budgets between probes. A failed search leaves the
    caller responsible for the complete problem on the original domain.
    """
    budget = max(1, construction_ms // 3) if construction_ms is not None else solver_ms // 3
    solver = request.options.solver
    if search.concrete:
        from .lookup_samples import lookup_difference

        started = time.monotonic()
        hit = lookup_difference(request.pair, request.bound, solver, request.observation, min(budget, solver_ms // 3))
        if hit is not None and (report := sampled_witness(hit, request.bound, sparse=True)) is not None:
            return report, solver_ms
        budget = _remaining(started, budget)
        solver_ms = _remaining(started, solver_ms)
    if search.symbolic is None:
        return None, solver_ms
    try:
        with construction_deadline(budget):
            problem = _sample_problem(request, search.symbolic, solver_ms // 3)
    except (ConstructionTimeout, DeadlineUnavailable):
        return None, solver_ms
    if problem is None:
        return None, solver_ms
    started = time.monotonic()
    report = _lookup_witness(problem, solver, request.bound, solver_ms // 3)
    return report, _remaining(started, solver_ms)


def _probe_report(request: _Comparison, probe: _Probe, solver_ms: int, remaining: int | None) -> _Inconclusive | None:
    from . import average_probe, guard_probe

    search = guard_probe if isinstance(probe.query, guard_probe.GuardProbe) else average_probe
    try:
        # Keep two thirds of the budget for the general solver on a miss.
        example = search.check(probe.query, request.options.solver, request.bound, solver_ms // 3)
    except VerificationError:
        return None  # An unrepresentable model cannot serve as evidence.
    if example is None:
        return None
    if probe.endpoint_report is not None:
        # Two reductions of one Initial group refute a stability premise.
        return _Inconclusive({**probe.endpoint_report, "rounding_example": example["rounding_example"]})

    result = _Inconclusive(example)
    if {"guard_example", "rounding_example", "compact_rounding_example"}.intersection(example):
        try:
            with construction_deadline(remaining):
                explain_example(
                    example, request.pair, request.observation, request.bound, solver_ms,
                    request.options.solver, request.boundaries,
                )
        except (ValueError, SolverError, ConstructionTimeout, MemoryError):
            pass  # Keep the original exclusion when an optional recheck fails.
    return result


def _chain_domain(request: _Comparison, attempt: Problem | _Probe | _WitnessSearch, scope, metadata) -> dict | None:
    if isinstance(attempt, _Probe):
        mode = request.pair[0].semantic_mode
        kind = attempt.query.observation
    else:
        problem = attempt.problem if isinstance(attempt, _WitnessSearch) else attempt
        if problem.method is not None:
            return None
        mode, kind = problem.semantic_mode, problem.observation_kind
    domain = scoped({**bound_json(request.bound), "task_bound": TASKS, "semantic_mode": mode}, scope, metadata)
    if kind is not None:
        domain["observation_kind"] = kind
    return domain


def _check_sample(request: _Comparison, attempt: _WitnessSearch, solver_ms: int) -> tuple[int, dict]:
    problem = attempt.problem
    result = solve(problem, request.options.solver, problem.row_bound, solver_ms)
    if (verdict := sampled_witness(result, request.bound)) is not None:
        if problem.observation_kind is not None:
            verdict["observation_kind"] = problem.observation_kind
        return 1, verdict
    if attempt.fallback is not None:
        return 2, _Inconclusive(attempt.fallback).report
    raise VerificationError(attempt.limit)


def _finish(
    request: _Comparison, problem: Problem, solver_ms: int, started, chain_failure, native_function_example,
) -> tuple[int, dict]:
    """Only this path can prove the direct comparison over its original domain."""
    options = request.options
    # Keep evidence out of the input metadata. A solver exception must
    # retain the admitted domain without inheriting the attempted proof.
    details = {}
    if problem.observation_kind is not None:
        details["observation_kind"] = problem.observation_kind
    if problem.proof_method is not None:
        details["proof_method"] = problem.proof_method
    if problem.solver_row_bound is not None:
        details["solver_row_bound"] = problem.solver_row_bound
    if options.explain_proof and problem.evidence is not None:
        with construction_deadline(_remaining(started, options.construction_timeout_ms)):
            details["proof_evidence"] = problem.evidence.to_json()
    if options.solver is None:
        return 0, {**details, "status": "FORMULA_EMITTED", "row_bound": options.rows, "task_bound": TASKS,
                   **problem.formula_metadata()}

    result = solve(problem, options.solver, request.bound, solver_ms)
    verdict = result.to_json()
    if result.status == "UNKNOWN":
        if problem.method is Method.GUARDED:
            details.pop("proof_method", None)
        if chain_failure is not None:
            verdict["chain_stopped"] = chain_failure
        if (problem.model.abstract_udf and not problem.soundness_exclusions
                and (problem.method is Method.SINGLE_ROW_BAG
                     or (options.rows == 1 and request.pair_diagnostics and problem.method is None))):
            from .row_lifting import function_condition
            condition = problem.equivalence_condition or function_condition(*request.pair)
            if condition is not None:
                verdict["equivalence_condition"] = condition
                if native_function_example is not None:
                    example = native_function_example(request.pair[0], condition, request.bound)
                    if example is not None:
                        verdict["conditional_counterexample"] = example
        _explain_unknown(request, problem, solver_ms, started, verdict)
    elif result.status == "VERIFIED_BOUNDED" and problem.method is None and (request.native or options.explicit_rows):
        details["proof_method"] = ReportMethod.SMT.code
    if result.status == "VERIFIED_BOUNDED" and problem.evidence is not None:
        details["proof_origin"] = problem.evidence.origin
    if request.observer is not None:
        try:
            verdict["nonempty_output_diagnostic"] = diagnose_nonempty_outputs(
                problem, request.observer, options.solver, request.bound, options.diagnostic_timeout_ms,
            )
        except Exception as error:
            # Even an unexpected diagnostic failure must leave the completed
            # equivalence verdict and exit code intact.
            verdict["nonempty_output_diagnostic"] = {"status": "ERROR", "reason": str(error)}
    code = {"VERIFIED_BOUNDED": 0, "COUNTEREXAMPLE": 1, "UNKNOWN": 2}[result.status]
    return code, {**verdict, **details}


def _explain_unknown(request: _Comparison, problem: Problem, solver_ms: int, started: float, verdict: dict) -> None:
    lookup = (request.native and request.physical
              and any(g.side == "after" for b in problem.soundness_exclusions if (g := b.scalar_guard)))
    physical_exclusion = request.native and request.physical and bool(problem.soundness_exclusions)
    if not physical_exclusion and not (request.pair_diagnostics and not request.boundaries):
        return
    try:
        with construction_deadline(_remaining(started, request.options.construction_timeout_ms)):
            if physical_exclusion:
                from . import endpoint_probe
                if lookup and (proof := endpoint_probe.restricted_lookup_proof(request.pairs, request.bound)):
                    verdict["restricted_proofs"] = {"scalar_lookups": proof}
                elif proof := endpoint_probe.restricted_unwrap_proof(request.pairs, request.bound):
                    verdict["restricted_proofs"] = {"not_null_columns": proof}
            else:
                explain_inconclusive(
                    verdict, problem, request.pair, request.observation,
                    request.bound, solver_ms, request.options.solver,
                )
    except (ValueError, SolverError, DeadlineUnavailable, ConstructionTimeout, MemoryError):
        pass  # Optional restrictions cannot replace the original solver verdict.


def _run(
    request: _Comparison, metadata, scope, started, construction_ms, solver_ms, try_chain, native_function_example,
) -> tuple[int, dict]:
    options = request.options
    with construction_deadline(construction_ms):
        attempt = _prepare(request, solver_ms)
        if isinstance(attempt, _Inconclusive):
            return 2, attempt.report
        if options.emit_smt is not None:
            # Rendering is part of construction. Only replace the requested
            # file after rendering the complete original comparison.
            if isinstance(attempt, (_Probe, _WitnessSearch)):
                raise VerificationError("a diagnostic cannot be exported as a comparison")
            formula = attempt.formula()
    if options.emit_smt is not None:
        try:
            options.emit_smt.write_text(formula, encoding="utf-8")
        except (OSError, ValueError) as error:
            reason = error.strerror if isinstance(error, OSError) and error.strerror else str(error)
            raise _InvalidRequest(f"cannot write --emit-smt to {options.emit_smt}: {reason}") from error
        del formula

    # Try the supplied links before either solver query. A failed link
    # need not distinguish the endpoints, so keep the direct problem.
    remaining = _remaining(started, options.construction_timeout_ms)
    chain_failure = None
    if try_chain is not None and (domain := _chain_domain(request, attempt, scope, metadata)) is not None:
        code, chain = try_chain(domain)
        if code == 0:
            return code, chain
        chain_failure = chain["chain_stopped"]

    if isinstance(attempt, _Probe):
        probe_start = time.monotonic()
        if example := _probe_report(request, attempt, solver_ms, remaining):
            if chain_failure is not None:
                example.report["chain_stopped"] = chain_failure
            return 2, example.report
        attempt = attempt.full_problem
        solver_ms = _remaining(probe_start, solver_ms)
        if attempt is None:
            with construction_deadline(remaining):
                try:
                    attempt = request.build(solver_ms)
                except VerificationError as error:
                    if report := _pair_limit(request, error, solver_ms):
                        return 2, report.report
                    raise
    if isinstance(attempt, _WitnessSearch):
        return _check_sample(request, attempt, solver_ms)
    return _finish(request, attempt, solver_ms, started, chain_failure, native_function_example)


def check(options, native_loader, native_capture_loader, comparison_scope, native_observation_loader=None,
          native_context_prover=None, try_chain=None, native_function_example=None):
    """Check one requested bound. Interrupted loading can only identify completed steps."""
    metadata: dict[str, object] = {}
    started = time.monotonic()
    solver_ms = options.timeout_ms
    request = None
    try:
        with construction_deadline(options.construction_timeout_ms):
            request = _load(
                options, metadata, native_loader, native_capture_loader,
                native_observation_loader, native_context_prover,
            )
            search = _early_search(request, solver_ms)
            # A full structural proof is cheaper than constructing a
            # join even on the smaller input. It has no row assumptions
            # beyond those in the original comparison.
            if search is not None and request.pair_diagnostics:
                certified = request.build(solver_ms, structural_only=True)
            else:
                certified = None
        if certified is not None:
            code, verdict = _finish(request, certified, solver_ms, started, None, native_function_example)
            return code, scoped(verdict, comparison_scope, metadata)
        construction_ms = _remaining(started, options.construction_timeout_ms)
        if search is not None:
            hit, solver_ms = _early_difference(request, search, construction_ms, solver_ms)
            if hit is not None:
                return 1, scoped(hit, comparison_scope, metadata)
            construction_ms = _remaining(started, options.construction_timeout_ms)
        code, verdict = _run(
            request, metadata, comparison_scope, started, construction_ms, solver_ms,
            try_chain, native_function_example,
        )
        return code, scoped(verdict, comparison_scope, metadata)
    except (ConstructionTimeout, MemoryError) as error:
        if isinstance(error, MemoryError):
            # Release the failed renderer's frames and accumulated DAG
            # before allocating the verdict under the same process limit.
            error.__traceback__ = None
            request = None
            failure = {"phase": "memory", "reason": "verifier ran out of memory"}
        else:
            failure = {"phase": "construction", "reason": str(error),
                       "construction_timeout_ms": options.construction_timeout_ms}
        return 2, scoped({
            "status": "UNKNOWN", **failure, "row_bound": options.rows, "task_bound": TASKS,
            **unresolved_restrictions(options, metadata),
        }, comparison_scope, metadata)
    except (DeadlineUnavailable, _InvalidRequest) as error:
        verdict = {"status": "INVALID_ARGUMENT", "reason": str(error)}
        if request is not None:
            verdict["row_bound"] = options.rows
        return 2, scoped(verdict, comparison_scope, metadata)
    except (SchemaMismatch, ObservationSchemaMismatch) as error:
        if isinstance(error, SchemaMismatch):
            code = 1
            verdict = {"status": "SCHEMA_MISMATCH", "row_bound": options.rows, "task_bound": TASKS}
        else:
            code, verdict = 2, {"status": "UNSUPPORTED"}
        verdict["reason"] = str(error)
        if request is not None and request.pair_diagnostics:
            details = optional_output_comparison(options, request.pair, request.observation, request.bound, started)
            if details is not None:
                verdict["after_optional_lift"] = details
        return code, scoped(verdict, comparison_scope, metadata)
    except (SnapshotError, VerificationError) as error:
        if (isinstance(error, WindowBoundError) and request is not None and options.solver is not None
                and options.emit_smt is None and not options.explicit_rows):
            from .restricted_proof import explain_window_limit
            try:
                with construction_deadline(_remaining(started, options.construction_timeout_ms)):
                    report = explain_window_limit(
                        error.before, error.after, request.bound, str(error), solver_ms, options.solver,
                    )
                if report is not None:
                    return 2, scoped(_Inconclusive(report).report, comparison_scope, metadata)
            except (ValueError, SolverError, ConstructionTimeout, MemoryError):
                pass  # An interrupted recheck cannot support a restriction.
        retain = requested_fields(options) or "native_structure_sha256" in metadata
        verdict = {"status": "UNSUPPORTED", "reason": str(error)}
        return 2, scoped(verdict, comparison_scope, metadata if retain else None)
    except SolverError as error:
        verdict = {"status": "SOLVER_ERROR", "reason": str(error), "row_bound": options.rows}
        return 2, scoped(verdict, comparison_scope, metadata)


def scoped(
    verdict: dict[str, object], comparison_scope: str | None,
    observation_metadata: dict[str, object] | None = None,
) -> dict[str, object]:
    if observation_metadata:
        verdict = {**verdict, **observation_metadata}
    if comparison_scope is not None:
        return {**verdict, "comparison_scope": comparison_scope}
    return verdict
