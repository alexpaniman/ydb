"""Run one bounded comparison of snapshots, a native pair or a result bundle.

The caller handles argument parsing, sweeps and plan chains. Construction
prepares a complete problem or a restricted search. Only the complete
comparison can establish equivalence over the requested domain.
"""

from __future__ import annotations

import hashlib
import json
import time

from .admission import union_catalog
from .bound_reports import sampled_witness
from .bounds import bound_json
from .bundle import build_bundle_problem, load_bundle
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .diagnostics import NonemptyOutputObserver, diagnose_nonempty_outputs
from .errors import DecimalAccumulatorLimit, RowConstructionLimit
from .explanations import explain_reductions, optional_output_comparison, pair_limit_diagnostic, runtime_warnings
from .input_options import requested_fields, resolve_input_bounds, unresolved_restrictions
from .ir import (
    NativeContextBoundary, NativeWindowProgram, ResultObservation, SnapshotError, load_snapshot, parse_snapshot,
)
from .methods import Method, ReportMethod
from .native_pair import (
    explicit_pair, load_native_pair, partition_expansion, replay_scalar_products, replay_windows,
)
from .stages import TASKS
from .verify import (
    ObservationSchemaMismatch, SchemaMismatch, SolverError, VerificationError, WindowBoundError, build_problem,
    build_transformation_pair_problem, build_transformation_prefix_problem, native_context_requirement, solve,
)


def _lookup_witness(problem, solver, sample, bound, timeout_ms):
    """Lift only a concrete difference on all original result slots."""
    try:
        result = solve(problem, solver, sample, timeout_ms)
    except VerificationError:
        return None
    return sampled_witness(result, bound, sparse=True)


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


def check(options, native_loader, native_capture_loader, bundled, comparison_scope, native_observation_loader=None,
           native_context_prover=None, try_chain=None, native_function_example=None):
    observer = NonemptyOutputObserver() if options.diagnose_nonempty_output else None
    observation_options = {} if observer is None else {"boundary_observer": observer}
    bound = options.rows
    restricted = requested_fields(options)
    observation_metadata: dict[str, object] = {}
    native = native_loader is not None or native_capture_loader is not None
    pair_diagnostics = False
    solver_ms = options.timeout_ms
    started = time.monotonic()
    try:
        with construction_deadline(options.construction_timeout_ms):
            if options.capture is not None:
                pairs, hashes = native_capture_loader(options.capture)
                observation_metadata.update(_capture_identity(pairs, hashes))
            elif native_loader is not None:
                before, after, definition, digests = load_native_pair(
                    options.before, options.after, options.diagnostic_observation_snapshot, native_loader, native_observation_loader)
                if definition is not None:
                    if isinstance(definition, NativeContextBoundary):
                        raise VerificationError("a context-only boundary cannot establish the original observation")
                    if isinstance(definition, NativeWindowProgram):
                        definition = definition.observation
                    if isinstance(definition, ResultObservation):
                        observation_metadata["observation_source"] = "native_terminal_sort"
                    observation_options["observation_snapshot"] = definition
                    if native_context_prover is not None:
                        observation_options["native_context_prover"] = lambda: native_context_prover(
                            options.before, options.after, digests)
                observation_metadata["native_structure_sha256"] = digests
            elif options.diagnostic_observation_snapshot is not None:
                try:
                    source = options.diagnostic_observation_snapshot.read_bytes()
                    observation_metadata["observation_snapshot_sha256"] = hashlib.sha256(source).hexdigest()
                    observation_options["observation_snapshot"] = parse_snapshot(json.loads(source.decode("utf-8")))
                except (OSError, UnicodeError, ValueError, RecursionError) as error:
                    raise SnapshotError(f"cannot load observation snapshot: {error}") from error
            boundaries = ()
            if bundled:
                if options.bundle is not None:
                    pairs = load_bundle(options.bundle)
            else:
                if native_loader is None:
                    before, after = load_snapshot(options.before), load_snapshot(options.after)
                boundaries = tuple(plan for plan in (before, after) if isinstance(plan, NativeContextBoundary))
                if boundaries:
                    if not options.diagnostic_transformation_pair:
                        raise VerificationError("a context-only boundary requires a native transformation pair")
                    before = before.snapshot if isinstance(before, NativeContextBoundary) else before
                    after = after.snapshot if isinstance(after, NativeContextBoundary) else after
                pairs = ((before, after),)
            if native and (warnings := list(runtime_warnings(pairs))):
                observation_metadata["runtime_warnings"] = warnings
            if restricted:
                try:
                    bound = resolve_input_bounds(options, union_catalog(pairs))
                except ValueError as error:
                    return 2, scoped({"status": "INVALID_ARGUMENT", "reason": str(error)}, comparison_scope)
                observation_metadata.update(bound_json(bound))
            for boundary in boundaries:
                reason = native_context_requirement(boundary, bound)
                if reason is not None:
                    observation_options["required_native_context"] = reason
                    observation_options["native_boundaries"] = boundaries
                    break
            if bundled and (options.capture is None or len(pairs) != 1):
                builder, inputs = build_bundle_problem, (pairs,)
            else:
                builder = (build_transformation_pair_problem if options.diagnostic_transformation_pair
                           else build_transformation_prefix_problem if options.diagnostic_transformation_prefix else build_problem)
                inputs = pairs[0]
            if options.explicit_rows:
                # With no certificates a bundle already evaluates every
                # result on the full shared database.
                if builder is not build_bundle_problem:
                    observation_options["explicit_rows"] = True
            elif builder in (build_problem, build_bundle_problem) and observer is None and options.emit_smt is None:
                observation_options["use_physical_congruence"] = True
            lookup_probe = None
            if native and observation_options.get("use_physical_congruence") and solver_ms >= 1000:
                from .physical_scalar import lookup_source_bound
                sample = lookup_source_bound(pairs, bound)
                if sample is not None:
                    try:
                        # Evaluate even the other slots explicitly. Their errors
                        # could mask a mismatch at the checked join.
                        lookup_probe = builder(*inputs, sample, solver_ms // 3)
                    except VerificationError:
                        pass  # Try the original problem and its full diagnostics.
        construction_ms = options.construction_timeout_ms
        if construction_ms is not None:
            construction_ms = max(1, construction_ms - int(1000 * (time.monotonic() - started)))
        if lookup_probe is not None:
            probe_start = time.monotonic()
            hit = _lookup_witness(lookup_probe, options.solver, sample, bound, solver_ms // 3)
            if hit is not None:
                return 1, scoped(hit, comparison_scope, observation_metadata)
            solver_ms = max(1, solver_ms - int(1000 * (time.monotonic() - probe_start)))
            del lookup_probe
        with construction_deadline(construction_ms):
            explain_pair = (options.diagnostic_transformation_pair and not options.explicit_rows
                            and not any(isinstance(p, NativeWindowProgram) for p in inputs)
                            and "observation_snapshot" in observation_options and observer is None
                            and options.emit_smt is None and options.solver is not None)
            pair_diagnostics = explain_pair and "required_native_context" not in observation_options
            problem = probe = window_error = endpoint_report = None
            witness_sample = None
            if (options.diagnostic_transformation_pair and native_loader is not None
                    and not options.explicit_rows and not boundaries and observer is None
                    and options.emit_smt is None and options.solver is not None
                    and all(isinstance(s, NativeWindowProgram) and not s.assigned_count_join for s in inputs)):
                try:
                    problem = builder(*inputs, bound, solver_ms, **observation_options)
                except WindowBoundError:
                    raise  # A bound diagnostic can recheck the complete programs.
                except VerificationError as mismatch:
                    problem, witness_sample = explicit_pair(
                        inputs, options, native_loader, digests, observation_options["observation_snapshot"],
                        bound, solver_ms, mismatch)
            if (explain_pair and not pair_diagnostics and options.rows >= 2 and solver_ms >= 1000
                    and boundaries and all(b.only_scalar_guards for b in boundaries)):
                # Preserve an exact native proof first. The fallback can
                # only explain an exclusion, never certify the join.
                from . import guard_probe
                problem = builder(*inputs, bound, solver_ms, structural_only=True, **observation_options)
                if problem is None:
                    search = guard_probe
                    try:
                        probe = search.prepare_assigned_join(
                            *inputs, observation_options["observation_snapshot"], bound, solver_ms, boundaries)
                    except ValueError:
                        pass  # Fall through to the original native requirement.
            if pair_diagnostics and native_loader is not None and not boundaries and partition_expansion(inputs):
                # Both plans may have row semantics as well as a native proof.
                # Preserve the latter's per-partition bounds. A rejected proof
                # must still allow explicit comparison of a changed kernel.
                try:
                    problem = replay_windows(options, native_loader, digests, observation_options["observation_snapshot"],
                                              bound, solver_ms)
                except VerificationError as error:
                    window_error = error
            if (native and builder is build_problem and observation_options.get("use_physical_congruence")
                    and options.rows >= 2 and solver_ms >= 1000 and options.solver is not None):
                from . import average_probe
                if average_probe.endpoint_candidate(*inputs, bound):
                    problem = builder(*inputs, bound, solver_ms, structural_only=True, **observation_options)
                    if problem is None:
                        search = average_probe
                        try:
                            probe, endpoint_report = search.prepare_endpoint(*inputs, bound, solver_ms)
                        except ValueError:
                            pass  # The complete endpoint evaluator can still run.
            try_example = problem is None and pair_diagnostics and options.rows >= 2 and solver_ms >= 1000
            if try_example:
                from . import average_probe, guard_probe
                search = (guard_probe if options.rows > 2 and guard_probe.applicable(*inputs)
                          else average_probe if average_probe.applicable(*inputs, bound) else None)
                if search is not None:
                    problem = builder(*inputs, bound, solver_ms, structural_only=True, **observation_options)
                    if problem is None:
                        # A small input can already defeat a premise of the
                        # full row model.
                        try:
                            probe = search.prepare(*inputs, observation_options["observation_snapshot"], bound, solver_ms)
                        except ValueError:
                            pass  # The general encoder handles unsupported prefixes.
            if problem is None and probe is None:
                try:
                    problem = builder(*inputs, bound, solver_ms, **observation_options)
                except VerificationError as error:
                    if not isinstance(error.__cause__, (RowConstructionLimit, DecimalAccumulatorLimit)):
                        raise
                    if native and observation_options.get("use_physical_congruence"):
                        from . import endpoint_probe
                        try:
                            report = endpoint_probe.explain(pairs, bound)
                        except ValueError:
                            report = None  # Retain the original construction failure.
                        if report is not None:
                            report["construction_limit"] = str(error)
                        # Even when a conditional proof exists, a smaller
                        # complete comparison can refute the original claim.
                        # Retain the diagnostic if the search is inconclusive.
                        from .physical_scalar import witness_bound
                        sample = witness_bound(pairs, bound)
                        if sample is not None and options.solver is not None:
                            try:
                                problem = builder(*inputs, sample, solver_ms, **observation_options)
                                witness_sample = sample, str(error), report
                            except ValueError:
                                pass  # Preserve the original construction limit.
                        if problem is None and report is not None:
                            return 2, scoped(report, comparison_scope, observation_metadata)
                    if problem is None and not pair_diagnostics:
                        raise
                    if isinstance(window_error, WindowBoundError):
                        raise window_error
                    if problem is None and native_loader is not None and not boundaries:
                        problem = replay_scalar_products(options, native_loader, digests, inputs,
                                                          observation_options["observation_snapshot"], bound, solver_ms)
                    if problem is None and window_error is None:
                        report = pair_limit_diagnostic(error, inputs, observation_options["observation_snapshot"],
                                                        bound, solver_ms, options.solver, boundaries)
                        if report is not None:
                            return 2, scoped(report, comparison_scope, observation_metadata)
                    if problem is None:
                        # The requested domain exceeded the explicit row budget.
                        # A concrete smaller input can still refute equivalence.
                        if (native_loader is None or boundaries or options.rows <= 2
                                or not isinstance(error.__cause__, RowConstructionLimit)
                                or any(s.stage_graph is not None for s in inputs)):
                            raise window_error or error
                        problem, witness_sample = explicit_pair(
                            inputs, options, native_loader, digests, observation_options["observation_snapshot"],
                            bound, solver_ms, window_error or error)
            if try_example and options.rows == 2 and probe is None:
                # The small model is also the full model. Reuse it if the
                # diagnostic has no example and the normal solver must run.
                search = guard_probe
                probe = guard_probe.at_bound(problem, bound)
            formula = problem.formula() if options.emit_smt is not None else None
        if probe is not None:
            # Keep subprocesses outside the construction alarm. Charge a
            # failed probe to the existing budgets before resuming the pair.
            remaining = options.construction_timeout_ms
            if remaining is not None:
                remaining = max(1, remaining - int(1000 * (time.monotonic() - started)))
        # Try the supplied links before either solver query. A failed link
        # need not distinguish the endpoints, so keep the direct problem.
        chain_failure = None
        if try_chain is not None and (probe is not None or problem.method is None):
            mode = before.semantic_mode if probe is not None else problem.semantic_mode
            kind = probe.observation if probe is not None else problem.observation_kind
            domain = scoped({**bound_json(bound), "task_bound": TASKS, "semantic_mode": mode},
                             comparison_scope, observation_metadata)
            if kind is not None:
                domain["observation_kind"] = kind
            code, chain = try_chain(domain)
            if code == 0:
                return code, chain
            chain_failure = chain["chain_stopped"]
        if probe is not None:
            probe_start = time.monotonic()
            try:
                # Reserve two thirds for the general solver if the sample
                # fails. A longer requested budget must also help this
                # search when the full bound exceeds the row model.
                example = search.check(probe, options.solver, bound, solver_ms // 3)
            except VerificationError:
                example = None  # An unrepresentable model cannot serve as evidence.
            if example is not None:
                if endpoint_report is not None:
                    # Different reductions of an Initial group refute a
                    # stability premise, never equivalence of the two plans.
                    endpoint_report["rounding_example"] = example["rounding_example"]
                    return 2, scoped(endpoint_report, comparison_scope, observation_metadata)
                if {"guard_example", "rounding_example", "compact_rounding_example"}.intersection(example):
                    # Preserve the unconditional exclusion even when an optional
                    # structural recheck runs out of construction time.
                    try:
                        with construction_deadline(remaining):
                            args = (*inputs, observation_options["observation_snapshot"], bound,
                                    solver_ms, options.solver, boundaries)
                            if "compact_rounding_example" in example:
                                # The compact probe already proved its row and group caps.
                                proofs = None
                            elif "guard_example" in example:
                                proof = guard_probe.restricted_proof(*args)
                                proofs = {"scalar_lookups": proof} if proof is not None else None
                            else:
                                from . import average_limits
                                proofs = average_limits.restricted_proof(*args)
                            if proofs:
                                example["restricted_proofs"] = proofs
                            if pair_diagnostics and not boundaries and "guard_example" not in example:
                                explain_reductions(example, inputs, observation_options["observation_snapshot"], bound)
                    except (ValueError, SolverError, ConstructionTimeout, MemoryError):
                        pass
                if chain_failure is not None:
                    example["chain_stopped"] = chain_failure
                return 2, scoped(example, comparison_scope, observation_metadata)
            probe = None
            solver_ms = max(1, solver_ms - int(1000 * (time.monotonic() - probe_start)))
            if problem is None:
                with construction_deadline(remaining):
                    try:
                        problem = builder(*inputs, bound, solver_ms, **observation_options)
                    except VerificationError as error:
                        if pair_diagnostics:
                            report = pair_limit_diagnostic(error, inputs, observation_options["observation_snapshot"],
                                                            bound, solver_ms, options.solver, boundaries)
                            if report is not None:
                                return 2, scoped(report, comparison_scope, observation_metadata)
                        raise
        if witness_sample is not None:
            # Never lift an UNSAT, exclusion or failed model extraction.
            # The witness must distinguish the complete original plans.
            sample, limit, report = witness_sample
            result = solve(problem, options.solver, sample, solver_ms)
            verdict = sampled_witness(result, bound)
            if verdict is None:
                if report is not None:
                    return 2, scoped(report, comparison_scope, observation_metadata)
                raise VerificationError(limit)
            if options.diagnostic_transformation_pair and problem.observation_kind is not None:
                verdict["observation_kind"] = problem.observation_kind
            return 1, scoped(verdict, comparison_scope, observation_metadata)
        if problem.observation_kind is not None:
            observation_metadata["observation_kind"] = problem.observation_kind
        if problem.proof_method is not None:
            observation_metadata["proof_method"] = problem.proof_method
        if problem.solver_row_bound is not None:
            observation_metadata["solver_row_bound"] = problem.solver_row_bound
        if options.emit_smt is not None:
            options.emit_smt.write_text(formula, encoding="utf-8")
        if options.solver is None:
            verdict = scoped(
                {
                    "status": "FORMULA_EMITTED",
                    "row_bound": options.rows,
                    "task_bound": TASKS,
                    **problem.formula_metadata(),
                },
                comparison_scope, observation_metadata,
            )
            return 0, verdict
        result = solve(problem, options.solver, bound, solver_ms)
        if (result.status == "UNKNOWN" and problem.model.abstract_udf and not problem.soundness_exclusions
                and (problem.method is Method.SINGLE_ROW_BAG
                     or (options.rows == 1 and pair_diagnostics and problem.method is None))):
            from .row_lifting import function_condition
            condition = problem.equivalence_condition or function_condition(*inputs)
            if condition is not None:
                observation_metadata["equivalence_condition"] = condition
                if native_function_example is not None:
                    example = native_function_example(inputs[0], condition, bound)
                    if example is not None:
                        observation_metadata["conditional_counterexample"] = example
        if result.status == "UNKNOWN" and problem.method is Method.GUARDED:
            observation_metadata.pop("proof_method", None)
        if result.status == "UNKNOWN" and chain_failure is not None:
            observation_metadata["chain_stopped"] = chain_failure
        if ((native_loader is not None or options.explicit_rows)
                and result.status == "VERIFIED_BOUNDED" and problem.method is None):
            # Structural certificates and reduced obligations name their method
            # at construction. The general path proves the bounded mismatch UNSAT.
            observation_metadata["proof_method"] = ReportMethod.SMT.code
    except (ConstructionTimeout, MemoryError) as error:
        if isinstance(error, MemoryError):
            # Release the failed renderer's frames and the accumulated DAG
            # before allocating the verdict under the same process limit.
            error.__traceback__ = None
            problem = formula = None
            observation_metadata.pop("proof_method", None)
            observation_metadata.pop("solver_row_bound", None)
            failure = {"phase": "memory", "reason": "verifier ran out of memory"}
        else:
            failure = {"phase": "construction", "reason": str(error),
                       "construction_timeout_ms": options.construction_timeout_ms}
        verdict = scoped({
            "status": "UNKNOWN", **failure,
            "row_bound": options.rows, "task_bound": TASKS,
            **unresolved_restrictions(options, observation_metadata),
        }, comparison_scope, observation_metadata)
        return 2, verdict
    except DeadlineUnavailable as error:
        return 2, scoped({"status": "INVALID_ARGUMENT", "reason": str(error)}, comparison_scope)
    except (SchemaMismatch, ObservationSchemaMismatch) as error:
        if isinstance(error, SchemaMismatch):
            code = 1
            verdict = {"status": "SCHEMA_MISMATCH", "row_bound": options.rows, "task_bound": TASKS}
        else:
            code, verdict = 2, {"status": "UNSUPPORTED"}
        verdict["reason"] = str(error)
        if pair_diagnostics:
            details = optional_output_comparison(
                options, inputs, observation_options["observation_snapshot"], bound, started)
            if details is not None:
                verdict["after_optional_lift"] = details
        return code, scoped(verdict, comparison_scope, observation_metadata)
    except (SnapshotError, VerificationError) as error:
        if (isinstance(error, WindowBoundError) and options.solver is not None
                and options.emit_smt is None and not options.explicit_rows):
            from .window_proof import explain_limit
            remaining = options.construction_timeout_ms
            if remaining is not None:
                remaining = max(1, remaining - int(1000 * (time.monotonic() - started)))
            try:
                with construction_deadline(remaining):
                    report = explain_limit(error.before, error.after, bound, str(error), solver_ms, options.solver)
                if report is not None:
                    return 2, scoped(report, comparison_scope, observation_metadata)
            except (ValueError, SolverError, ConstructionTimeout, MemoryError):
                pass  # A second mismatch or an interrupted recheck cannot support a restriction.
        return 2, scoped({"status": "UNSUPPORTED", "reason": str(error)}, comparison_scope,
                          observation_metadata if restricted or "native_structure_sha256" in observation_metadata else None)
    except SolverError as error:
        return 2, scoped({"status": "SOLVER_ERROR", "reason": str(error)}, comparison_scope, observation_metadata if restricted else None)

    verdict = scoped(result.to_json(), comparison_scope, observation_metadata)
    lookup_diagnostic = (native and observation_options.get("use_physical_congruence")
                         and any(g.side == "after" for b in problem.soundness_exclusions if (g := b.scalar_guard)))
    if result.status == "UNKNOWN" and (lookup_diagnostic or (pair_diagnostics and not boundaries)):
        # Structural reasoning can still prove a restricted input domain
        # or a joint subset of fields after an inconclusive row check.
        remaining = options.construction_timeout_ms
        if remaining is not None:
            remaining = max(1, remaining - int(1000 * (time.monotonic() - started)))
        try:
            with construction_deadline(remaining):
                if lookup_diagnostic:
                    from . import endpoint_probe
                    if proof := endpoint_probe.restricted_lookup_proof(pairs, bound):
                        verdict["restricted_proofs"] = {"scalar_lookups": proof}
                else:
                    observation = observation_options["observation_snapshot"]
                    explain_reductions(verdict, inputs, observation, bound)
                    from . import guard_probe, logical_scalar
                    if (guard_probe.applicable(*inputs) and any(logical_scalar.returned_page(s) for s in inputs)
                            and any(site.scalar_guard for site in problem.soundness_exclusions)):
                        proof = guard_probe.restricted_proof(*inputs, observation, bound, solver_ms,
                                                             options.solver, boundaries)
                        if proof is not None:
                            verdict.setdefault("restricted_proofs", {})["scalar_lookups"] = proof
                    if problem.can_check_disjointness:
                        from .average_limits import double_group_proof
                        proofs = double_group_proof(*inputs, observation, bound, solver_ms, options.solver)
                        if proofs:
                            verdict["restricted_proofs"] = proofs
        except (ValueError, SolverError, DeadlineUnavailable, ConstructionTimeout, MemoryError):
            pass  # Optional restrictions cannot replace the original solver verdict.
    if observer is not None:
        try:
            verdict["nonempty_output_diagnostic"] = diagnose_nonempty_outputs(
                problem, observer, options.solver, bound, options.diagnostic_timeout_ms,
            )
        except Exception as error:
            # Diagnostics are optional: even an unexpected diagnostic failure
            # must leave the completed equivalence verdict and exit code intact.
            verdict["nonempty_output_diagnostic"] = {"status": "ERROR", "reason": str(error)}
    code = {
        "VERIFIED_BOUNDED": 0,
        "COUNTEREXAMPLE": 1,
        "UNKNOWN": 2,
    }[result.status]
    return code, verdict


def scoped(
    verdict: dict[str, object], comparison_scope: str | None,
    observation_metadata: dict[str, object] | None = None,
) -> dict[str, object]:
    if observation_metadata:
        verdict = {**verdict, **observation_metadata}
    if comparison_scope is not None:
        return {**verdict, "comparison_scope": comparison_scope}
    return verdict
