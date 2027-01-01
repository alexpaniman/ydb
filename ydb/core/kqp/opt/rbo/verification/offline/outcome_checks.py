"""Cross-check explicit *abstract* outcomes without changing either verdict.

A floating-point structural proof may match executions. The explicit
verifier checks all independent schedules, even two visits to one plan.
A separate diagnostic can compare the sets of modeled outcomes. Matching
two enlarged sets alone cannot prove correspondence of actual executions.
"""

from rbo_verifier import verify
from rbo_verifier.comparison_proofs import FamilyComparison, aligned_observation
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.ir import BINARY64_SEMANTIC_MODE
from rbo_verifier.outcomes import MismatchBranch, language_mismatch


def _checks(compared: FamilyComparison) -> tuple[MismatchBranch, ...]:
    left, right = compared.left.outcomes, compared.right.outcomes
    aligned = None
    if compared.ordered and len(left) == len(right) == 1:
        aligned = aligned_observation(left[0], right[0])
    mismatch = language_mismatch(left, right, compared.pair_equal, universal=False,
                                 aligned_observation=aligned)
    # A complete sufficient check includes nonemptiness. Never treat a
    # failed pairing as a witness, or a partial check as agreement.
    for proof in mismatch.sufficient_proofs:
        if not proof.residual and proof.abstract_residual is None:
            return proof.checks
    return (MismatchBranch("abstract_outcome_difference", mismatch.counterexample),)


def abstract_outcome_check(trial, rows):
    """Diagnose a gap between a structural proof and the explicit binary64 check."""
    result = {"row_bound": rows, "status": "INCONCLUSIVE"}
    try:
        with construction_deadline(trial.timeout_ms):
            pairs = []
            problem = verify.build_transformation_pair_problem(
                trial.before, trial.mutant.after, rows, trial.timeout_ms,
                observation_snapshot=trial.observation, explicit_rows=True, comparison_observer=pairs.append,
            )
            problem.require_original_domain()
            if problem.proof_method or problem.semantic_mode != BINARY64_SEMANTIC_MODE:
                raise ValueError("expected an explicit binary64 comparison")
            pair, = pairs
            domain = problem.soundness_exclusion
            checks = (() if domain is None else (domain,)) + _checks(pair)

        answers = verify.query_diagnostic_obligations(problem, checks, trial.solver, trial.timeout_ms)
        result["checks"] = [c.name for c in checks]
        for branch, answer in zip(checks, answers, strict=True):
            if answer.status == "unsat":
                continue
            if branch is domain and answer.status == "sat":
                result["status"] = "EXCLUSION_REACHABLE"
            result.update(stopped_at=branch.name, reason=answer.reason or answer.status)
            return result
        result["status"] = "ABSTRACT_OUTCOMES_EQUAL"
    except (ValueError, ConstructionTimeout) as error:
        result["reason"] = str(error)
    return result
