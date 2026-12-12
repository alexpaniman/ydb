"""Find a small failing scalar guard after proving the admitted domain at the requested bound."""

from dataclasses import dataclass, replace

from . import smt, verify
from .analysis import ValidatedPlan
from .bounds import RowBound, bound_json
from .ir import Project, Snapshot
from .logical_proofs import guarded_inputs
from .terminal_order import logical_terminal


def applicable(before, after):
    return (all(isinstance(s, Snapshot) and s.stage_graph is None and s.semantic_mode is None
                for s in (before, after))
            and any(c.require_at_most_one is not None
                    for s in (before, after) for n in s.plan.nodes if isinstance(n, Project) for c in n.columns))


@dataclass(frozen=True)
class GuardProbe:
    problem: verify.Problem
    observation: str
    requested_bound: RowBound
    sample_bounds: dict


def _guard_only(problem):
    """Only the timing of a top-level count check can still block this proof."""
    return (problem.proof_method == "logical_guarded_congruence"
            and problem.semantic_mode is None
            and not (problem.abstract_udf or problem.abstract_text or problem.abstract_integral_average)
            and problem.semantic_mismatch is not None and problem.semantic_mismatch.predicate == smt.FALSE
            and problem.soundness_exclusion is not None
            and any(b.predicate != smt.FALSE for b in problem.soundness_exclusions)
            and all(b.scalar_guard_side in {"before", "after"}
                    and (b.logical_guard_node is not None or b.matched_guard_node is not None)
                    for b in problem.soundness_exclusions))


def at_bound(problem, bound):
    """Reuse the already built small problem without changing its proof obligation."""
    if not _guard_only(problem):
        return None
    return GuardProbe(problem, problem.observation_kind, bound, bound_json(bound))


def prepare(before, after, observation, bound, timeout_ms):
    # Use the actual evaluator to distinguish complete producer checks from
    # checks of unused groups. A nested check cannot justify a substitution.
    # Preserve every smaller cap and input constraint.
    if not applicable(before, after) or (bound if isinstance(bound, int) else bound.default) <= 2:
        return None
    sample = 2 if isinstance(bound, int) else replace(bound, default=2)
    problem = verify.build_transformation_pair_problem(before, after, sample, timeout_ms,
                                                       observation_snapshot=observation)
    if not _guard_only(problem):
        return None

    # The small problem establishes the observation and the guard sites.
    # Its cardinality and arithmetic proofs do not extend to larger inputs.
    # Recheck the entire conditional argument, including COUNT headroom.
    lhs, rhs = ValidatedPlan(before), ValidatedPlan(after)
    left, right = logical_terminal(lhs), logical_terminal(rhs)
    if left is not None and right is not None and left.order == right.order and left.limit == right.limit:
        lhs, rhs = left.bag, right.bag
    elif problem.observation_kind != "bag":
        return None
    if not guarded_inputs(lhs, rhs, bound, (before, after), problem.soundness_exclusions):
        return None
    return GuardProbe(problem, problem.observation_kind, bound, bound_json(sample))


def check(probe, solver, bound, timeout_ms):
    # SAT supplies a database in the larger domain. UNSAT at two rows
    # cannot discharge a larger guard, so fall back to the full check.
    if bound != probe.requested_bound:
        return None
    problem = probe.problem
    # Prefer the two lookup rows alone when they already trip the guard.
    # A populated probe could mask a timing difference during replay.
    guard = problem.soundness_exclusion
    sites = problem.soundness_exclusions
    flags = ()
    if len(sites) > 1:
        # A disjunction alone does not identify which guard fired. Name
        # its arms only in the diagnostic query and read them in the same
        # model as the input rows. Leave the ordinary assertions intact.
        flags = tuple(problem.script.fresh_constant("guard failure", smt.BOOL) for _ in sites)
        definitions = (smt.eq(flag, site.predicate) for flag, site in zip(flags, sites, strict=True))
        guard = replace(guard, predicate=smt.and_(guard.predicate, *definitions))
    branches = [guard]
    rows = [r for table in problem.witness.values() for r in table]
    if len(rows) > 2:
        size = smt.add(*(smt.ite(r.present, smt.ONE, smt.ZERO) for r in rows))
        small = smt.and_(guard.predicate, smt.lt(size, smt.int_value(3)))
        branches.insert(0, replace(guard, predicate=small))
    answers = verify.query_diagnostic_obligations(problem, branches, solver, timeout_ms,
                                                  include_inputs=True, extra_values=flags)
    answer = next((q for q in answers if q.status == "sat"), None)
    if answer is None:
        return None
    inputs = verify.decode_model_inputs(problem, answer.values)
    if flags:
        values = [verify.term_value(flag, answer.values) for flag in flags]
        if not all(type(value) is bool for value in values) or not any(values):
            raise verify.SolverError("inconsistent scalar guard example")
        sites = tuple(site for site, failed in zip(sites, values, strict=True) if failed)
    failed_guards = [
        {"side": site.scalar_guard_side, "node": site.logical_guard_node or site.matched_guard_node,
         "condition": "unprobed_group" if site.matched_guard_node is not None else "producer_count"}
        for site in sites
    ]
    reasons = {site.domain_reason for site in sites}
    reason = "a model-domain exclusion is reachable within the bound"
    if len(reasons) == 1 and None not in reasons:
        reason += " (" + reasons.pop() + ")"
    result = verify.Result("UNKNOWN", bound, in_domain_proof_method=problem.proof_method, reason=reason)
    return {
        **result.to_json(), "observation_kind": probe.observation,
        "guard_example": {"sample_bounds": probe.sample_bounds, "failed_guards": failed_guards, **inputs},
    }
