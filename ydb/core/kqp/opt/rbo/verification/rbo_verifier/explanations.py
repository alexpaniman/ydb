"""Explanations for inconclusive or incompatible comparisons.

Each helper retains the original scope. A smaller domain, an altered
output schema or a partial projection gets its own nested report.
"""

from __future__ import annotations

import time

from .bounds import bound_json
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .errors import DecimalAccumulatorLimit, RowConstructionLimit
from .ir import Limit, Scan, Snapshot, Sort
from .methods import ReportMethod
from .restricted_proof import prove_restricted_pair, restricted_report
from .stages import TASKS
from .verify import SolverError, build_transformation_pair_problem, solve


def optional_output_comparison(options, pair, observation, bound, started):
    """A secondary row verdict cannot replace the original schema failure."""
    from .output_contract import lift_optional_outputs

    remaining = options.construction_timeout_ms
    if remaining is not None:
        remaining -= int(1000 * (time.monotonic() - started))
        if remaining <= 0:
            return None
    columns = None
    try:
        with construction_deadline(remaining):
            adapted = lift_optional_outputs(*pair, observation)
            if adapted is None:
                return None
            inputs, columns = adapted
            # The native archive hashes identify the original pair. Native
            # identity and context shortcuts cannot justify these new roots.
            problem = build_transformation_pair_problem(
                *inputs, bound, options.timeout_ms, observation_snapshot=observation)
        result = solve(problem, options.solver, bound, options.timeout_ms)
    except (ValueError, SolverError, ConstructionTimeout, DeadlineUnavailable, MemoryError) as error:
        if columns is None:
            return None
        return {**bound_json(bound), "task_bound": TASKS, "status": "UNKNOWN",
                "lifted_columns": columns, "reason": str(error) or type(error).__name__}

    details = {**result.to_json(), "lifted_columns": columns}
    if problem.observation_kind is not None:
        details["observation_kind"] = problem.observation_kind
    if result.status == "VERIFIED_BOUNDED":
        details["proof_method"] = problem.proof_method or ReportMethod.SMT.code
    if problem.solver_row_bound is not None:
        details["solver_row_bound"] = problem.solver_row_bound
    return details


def explain_reductions(report, inputs, observation, bound):
    """Keep projections, one-way proofs and schedule assumptions separate from the verdict."""
    from .conditional_proofs import logical_reductions
    from .reduction_projection import has_reduction
    from .shared_subtrees import shared_input_inclusion

    if report.get("status") != "UNKNOWN":
        return
    try:
        check = logical_reductions(*inputs, observation, bound)
        if not has_reduction((check.left, check.right)):
            return
        # Commit each fact to its own field before the next optional check.
        # No proof helper receives the verdict it is explaining.
        if inclusion := shared_input_inclusion(check.left, check.right, check.ordered, bound):
            report["outcome_inclusion"] = inclusion
        if projection := check.prove_projection():
            report["schedule_independent_projection"] = projection
        if "conditional_proof" not in report and (proof := check.schedule_proof()):
            report["conditional_proof"] = proof
    except (ValueError, RecursionError, ConstructionTimeout, MemoryError):
        return


def pair_limit_diagnostic(error, inputs, observation, bound, timeout_ms, solver, boundaries):
    """Use the same fallback whether or not a small example was attempted."""
    from . import average_limits, decimal_probe
    from .conditional_proofs import concat_limit_diagnostic, concat_limits
    from .ir import BINARY64_SEMANTIC_MODE

    if not isinstance(error.__cause__, (RowConstructionLimit, DecimalAccumulatorLimit)):
        return None
    report = concat_limit_diagnostic(*inputs, observation, bound)
    if report is not None:
        try:
            candidate = concat_limits(report["conditional_proof"]["before_concat_inputs"], bound)
            if candidate is not None:
                proof = prove_restricted_pair(*inputs, observation, candidate, timeout_ms, solver, boundaries=boundaries)
                if proof is not None:
                    report["restricted_proofs"] = {"max_text_bytes": proof}
        except (ValueError, SolverError, ConstructionTimeout, MemoryError):
            pass  # The conditional proof is independent of this optional restriction.
    else:
        try:
            report = decimal_probe.explain(*inputs, observation, bound, timeout_ms, solver, boundaries=boundaries)
            # A mixed Decimal and integral AVG can have an easy two-row
            # proof. Keep it, but also try caps at the requested bound.
            smaller_only = report is not None and report["restricted_proofs"].keys() == {"uniform_rows"}
            if (report is None or smaller_only) and all(
                    s.stage_graph is None and s.semantic_mode == BINARY64_SEMANTIC_MODE for s in inputs):
                proofs = average_limits.restricted_proof(*inputs, observation, bound, timeout_ms, solver, boundaries)
                if not proofs and report is None and not boundaries:
                    proofs = average_limits.double_group_proof(*inputs, observation, bound, timeout_ms, solver)
                if proofs:
                    if smaller_only:
                        proofs.update(report["restricted_proofs"])
                    reason = "comparison with rounded aggregates proved only under additional input restrictions"
                    report = restricted_report(bound, reason, proofs)
        except ValueError:
            pass  # Keep any successful Decimal proof or the construction failure.
    if report is not None:
        report["construction_limit"] = str(error)
        if not boundaries and "restricted_proofs" in report and "conditional_proof" not in report:
            explain_reductions(report, inputs, observation, bound)
    return report


def runtime_warnings(pairs):
    """Report execution hazards beyond the captured plans without changing the theorem."""
    def zero_limit(snapshot):
        if not isinstance(snapshot, Snapshot):
            return False
        for node in snapshot.plan.nodes:
            if isinstance(node, Limit):
                count = node.count
            elif isinstance(node, Sort):
                count = node.limit
            elif isinstance(node, Scan):
                count = node.pushed_limit
            else:
                continue
            if count is not None and count.kind == "literal" and count.value == 0:
                return True
        return False

    for ordinal, pair in enumerate(pairs):
        sides = [side for side, plan in zip(("before", "after"), pair) if zero_limit(plan)]
        if sides:
            yield {
                "code": "LIMIT_ZERO_ITERATOR", "result_ordinal": ordinal, "sides": sides,
                "reason": "LIMIT 0 can trigger a MiniKQL WideFetch or NarrowMap failure after plan capture. "
                          "The verdict covers only the captured plan semantics.",
            }


def explain_example(example, inputs, observation, bound, solver_ms, solver, boundaries):
    """Preserve the unconditional exclusion even when an optional recheck fails."""
    args = (*inputs, observation, bound, solver_ms, solver, boundaries)
    if "compact_rounding_example" in example:
        # The compact probe already proved its row and group caps.
        proofs = None
    elif "guard_example" in example:
        from . import guard_probe
        proof = guard_probe.restricted_proof(*args)
        proofs = {"scalar_lookups": proof} if proof is not None else None
    else:
        from . import average_limits
        proofs = average_limits.restricted_proof(*args)
    if proofs:
        example["restricted_proofs"] = proofs
    if not boundaries and "guard_example" not in example:
        explain_reductions(example, inputs, observation, bound)


def explain_inconclusive(verdict, problem, inputs, observation, bound, solver_ms, solver):
    """Structural reasoning can still prove a restricted input or a joint subset of fields."""
    from . import guard_probe, logical_scalar

    explain_reductions(verdict, inputs, observation, bound)
    if any(site.unwrap_guard for site in problem.soundness_exclusions):
        from .distinct_unwrap import present_columns
        from .unwrap_timing import timing_example

        if candidate := present_columns(inputs, bound):
            proof = prove_restricted_pair(*inputs, observation, candidate, solver_ms, solver, boundaries=())
            if proof is not None:
                verdict.setdefault("restricted_proofs", {})["not_null_columns"] = proof
        if example := timing_example(*inputs, bound, solver, solver_ms):
            verdict["unwrap_timing_example"] = example
    if (guard_probe.applicable(*inputs) and any(logical_scalar.returned_page(s) for s in inputs)
            and any(site.scalar_guard for site in problem.soundness_exclusions)):
        proof = guard_probe.restricted_proof(*inputs, observation, bound, solver_ms, solver, ())
        if proof is not None:
            verdict.setdefault("restricted_proofs", {})["scalar_lookups"] = proof
    if problem.can_check_disjointness:
        from .average_limits import double_group_proof
        proofs = double_group_proof(*inputs, observation, bound, solver_ms, solver)
        if proofs:
            verdict.setdefault("restricted_proofs", {}).update(proofs)
