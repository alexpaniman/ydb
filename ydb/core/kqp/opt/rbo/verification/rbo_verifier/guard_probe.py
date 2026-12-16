"""Find a small failing scalar guard after proving the admitted domain at the requested bound."""

from dataclasses import dataclass, replace

from . import smt, verify
from .analysis import ValidatedPlan
from .bounds import RowBound, bound_json
from .ir import Project, Snapshot
from .logical_proofs import LogicalComparison, guarded_inputs
from .restricted_proof import prove_restricted_pair
from .scalar_lookup import propose_guard_limits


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


def _scalar_sites_only(problem):
    # Text conversions can participate in a read decision. Recheck all
    # reported failures on the same input without fixing any call result.
    replayable = (problem.abstract_text and not problem.list_parameters
                  and not replace(problem, abstract_text=False).requires_replay)
    return ((not problem.requires_replay or replayable)
            and problem.soundness_exclusion is not None
            and any(b.predicate != smt.FALSE for b in problem.soundness_exclusions)
            and all(b.scalar_guard_side in {"before", "after"}
                    and (b.logical_guard_node is not None or b.matched_guard_node is not None
                         or b.page_guard_node is not None)
                    for b in problem.soundness_exclusions))


def _guard_only(problem):
    """Only the timing of a top-level count check can still block this proof."""
    return (problem.proof_method == "logical_guarded_congruence" and _scalar_sites_only(problem)
            and problem.semantic_mismatch is not None and problem.semantic_mismatch.predicate == smt.FALSE)


def at_bound(problem, bound):
    """Reuse the already built small problem without changing its proof obligation."""
    if not _guard_only(problem):
        return None
    return GuardProbe(problem, problem.observation_kind, bound, bound_json(bound))


def prepare_assigned_join(before, after, observation, bound, timeout_ms, boundaries):
    """Diagnose a change of join implementation with the same checked lookup.

    A projection proof of the logical skeleton alone can miss a change of
    evaluation timing. Evaluate the original guard sites and keep the
    exclusion for every unused failing group, even on identical skeletons.
    """
    size = bound if isinstance(bound, int) else bound.default
    if (size < 2 or not applicable(before, after) or not boundaries
            or not all(b.only_scalar_guards for b in boundaries)):
        return None
    sample = 2 if isinstance(bound, int) else replace(bound, default=2)
    problem = verify.build_transformation_pair_problem(
        before, after, sample, timeout_ms, observation_snapshot=observation, explicit_rows=True)
    if not _scalar_sites_only(problem):
        return None
    sites = problem.soundness_exclusions
    if len(sites) != 2 or {s.scalar_guard_side for s in sites} != {"before", "after"}:
        return None
    if any(s.matched_guard_node is None for s in sites):
        return None
    matched = {s.scalar_guard_side: s.matched_guard_node for s in sites}
    for boundary in boundaries:
        side = "before" if boundary.snapshot is before else "after" if boundary.snapshot is after else None
        if side is None or any(limit.guard_project != matched[side] for limit in boundary.group_bounds):
            return None
    return _prove_at_bound(before, after, problem, sample, bound)


def prepare(before, after, observation, bound, timeout_ms):
    # Use the actual evaluator to distinguish complete producer checks from
    # checks of unused groups. A nested check cannot justify a substitution.
    # Preserve every smaller cap and input constraint.
    size = bound if isinstance(bound, int) else bound.default
    if not applicable(before, after) or size <= 2:
        return None
    # A self-join can need several base rows to produce each of the
    # two scalar values. Size the diagnostic for the checked side only.
    from .global_scalar import global_use, unread_bound
    from .keyed_scalar import page_support, unprobed_key_bound
    from .logical_scalar import returned_page
    width = 2
    for snapshot in (before, after):
        if not snapshot.plan.subplans:
            validated = ValidatedPlan(snapshot)
            use = global_use(snapshot, validated.schemas)
            if use is not None and use.guard is not None:
                width = max(width, unread_bound(use) or 2)
            elif (support := unprobed_key_bound(validated)) is not None:
                rows = support[1]
                if page := returned_page(snapshot):
                    rows = page_support(validated, page, rows) or rows
                width = max(width, rows)
    width = min(size, width)
    sample = width if isinstance(bound, int) else replace(bound, default=width)
    problem = verify.build_transformation_pair_problem(before, after, sample, timeout_ms,
                                                       observation_snapshot=observation)
    if not _guard_only(problem):
        return None
    return _prove_at_bound(before, after, problem, sample, bound)


def _prove_at_bound(before, after, problem, sample, bound):
    # The small problem establishes the observation and the guard sites.
    # Its cardinality and arithmetic proofs do not extend to larger inputs.
    # Recheck the entire conditional argument, including COUNT headroom.
    # Use the same comparison of order, start and end as the original proof.
    ordered = problem.observation_kind != "bag"
    pair = LogicalComparison((ValidatedPlan(before), ValidatedPlan(after)), bound, ordered)
    if not pair.can_lift_bag_proof or (ordered and pair.terminals is None):
        return None
    if not guarded_inputs(*pair.inputs, bound, (before, after), problem.soundness_exclusions):
        return None
    return GuardProbe(problem, problem.observation_kind, bound, bound_json(sample))


def restricted_proof(before, after, observation, bound, timeout_ms, solver, boundaries):
    """Use all original guards, including those absent from the sample witness."""
    for candidate in propose_guard_limits((before, after), bound):
        proof = prove_restricted_pair(
            before, after, observation, candidate, timeout_ms, solver, boundaries=boundaries)
        if proof is not None:
            return proof
    return None


def check(probe, solver, bound, timeout_ms):
    # SAT supplies a database in the larger domain. A diagnostic alone
    # cannot lift UNSAT, so fall back to the full check.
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

    def selected_sites(model):
        if not flags:
            return sites
        values = [verify.term_value(flag, model) for flag in flags]
        if not all(type(value) is bool for value in values) or not any(values):
            raise verify.SolverError("inconsistent scalar guard example")
        return tuple(site for site, failed in zip(sites, values, strict=True) if failed)

    def confirm(model):
        return smt.and_(*(site.predicate for site in selected_sites(model)))

    answers = verify.query_diagnostic_obligations(
        problem, branches, solver, timeout_ms, include_inputs=True, extra_values=flags,
        confirm_input=confirm if problem.abstract_text else None)
    answer = next((q for q in answers if q.status == "sat"), None)
    if answer is None:
        return None
    inputs = verify.decode_model_inputs(problem, answer.values)
    failures = selected_sites(answer.values)
    failed_guards = []
    for site in failures:
        if site.page_guard_node is not None:
            node, condition = site.page_guard_node, "unread_page"
        elif site.matched_guard_node is not None:
            node, condition = site.matched_guard_node, "unprobed_group"
        else:
            node, condition = site.logical_guard_node, "producer_count"
        failed_guards.append({"side": site.scalar_guard_side, "node": node, "condition": condition})
    reasons = {site.domain_reason for site in failures}
    reason = "a model-domain exclusion is reachable within the bound"
    if len(reasons) == 1 and None not in reasons:
        reason += " (" + reasons.pop() + ")"
    # The proof comes from guarded_inputs at the requested bound, even
    # when the sample used the explicit evaluator to locate the guards.
    result = verify.Result("UNKNOWN", bound, in_domain_proof_method="logical_guarded_congruence", reason=reason)
    return {
        **result.to_json(), "observation_kind": probe.observation,
        "guard_example": {"sample_bounds": probe.sample_bounds, "failed_guards": failed_guards, **inputs},
    }
