"""Compare complete logical results under a specified scalar demand hypothesis."""

from dataclasses import dataclass, replace

from rbo_verifier import smt, verify
from rbo_verifier.admission import observation_ordered, validate_transformation
from rbo_verifier.arithmetic_proof import Abstraction
from rbo_verifier.bounds import as_table_bounds, at_most_rows, bound_json, table_rows
from rbo_verifier.methods import Method, ReportMethod
from rbo_verifier.ordinal_proof import aligned_bag
from rbo_verifier.problem import Problem, diagnostic_problem
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.global_scalar import global_use, guarded_logical_bags
from rbo_verifier.ir import (
    Expr, Filter, Join, LateralApply, Project, ScalarSubplan, Snapshot, _plan_descendants, query_parameters,
)
from rbo_verifier.keyed_scalar import filter_after_attachment, keyed_scalar_equivalent
from rbo_verifier.logical_congruence import input_cardinality_bound, proven_observation
from rbo_verifier.scalar_coverage import lookup_forces_probe
from rbo_verifier.scalar_inputs import (
    closed_lookup, counted_scalar, guarded_columns, input_subtree,
)
from rbo_verifier.relation import Database, MismatchBranch, bag_equal
from rbo_verifier.returned_scalars import compare_returned
from rbo_verifier.scalar import Encoder
from rbo_verifier.smt_process import SolverBudget
from rbo_verifier.stages import TASKS
from rbo_verifier.subquery_rules import is_scalar_group

from .scalar_demand import (
    RESULT_DEMAND, _bounded, _consumer_inputs, _evaluate, _example, _lookup_tables, _sites,
    confirm_timing_flags, timing_inputs,
)


_CONSUMER = ("A checked COUNT/MIN projection checks cardinality only on input to a filter or inner join "
             "testing the value, after any recognized leading two-valued membership test, or on direct output. "
             "Grouped lookups check groups matched on the parameter keys before any test of the checked "
             "value, even when that test is itself a join key.")
TIMING_ASSUMPTIONS = {
    "producer": "Every checked COUNT/MIN projection checks cardinality at its producer, even without probe rows. "
                + RESULT_DEMAND,
    "consumer": _CONSUMER + " " + RESULT_DEMAND,
    "independent": "Each check in each plan independently runs either at its producer, even without probe "
                   "rows, or at its consumer. The consumer rule is as follows. " + _CONSUMER + " " + RESULT_DEMAND,
}
_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _probe(snapshot, nodes, site):
    """Keep enough input to decide whether a consumer sees any candidate."""
    def singleton(node):
        while isinstance(node, Project):
            node = nodes[node.input]
        return is_scalar_group(node) and bool(node.aggregates)

    consumer = nodes[site]
    if isinstance(consumer, (Filter, Project)):
        node = nodes[consumer.input]
    elif isinstance(consumer, Join) and consumer.kind == "inner":
        # Demand in this diagnostic is defined before testing the join
        # keys or predicate. A global scalar contributes one candidate.
        if singleton(nodes[consumer.right]):
            node = nodes[consumer.left]
        elif singleton(nodes[consumer.left]):
            node = nodes[consumer.right]
        else:
            return None
    else:
        return None
    while True:
        # A map emits one row per input. A left join emits at least one.
        # A keyless aggregate emits one row even on empty input.
        if isinstance(node, Project):
            node = nodes[node.input]
        elif isinstance(node, Join) and node.kind == "left":
            node = nodes[node.left]
        elif isinstance(node, Join) and node.kind == "cross" and not node.keys and node.predicate == _TRUE:
            if singleton(nodes[node.right]):
                node = nodes[node.left]
            elif singleton(nodes[node.left]):
                node = nodes[node.right]
            else:
                break
        else:
            break
    kept = _plan_descendants(nodes, node.id)
    if any(kept.intersection(s.consumers) for s in snapshot.plan.subplans):
        return None
    closed = replace(snapshot, plan=replace(snapshot.plan, subplans=()))
    return input_subtree(closed, nodes, node.id, ())


@dataclass(frozen=True)
class _Demand:
    lookups: tuple[Snapshot, ...]
    probe: Snapshot | None


def _demands(plan, sites, timing, bound):
    """Return all potentially failing lookups and their common demand condition."""
    snapshot = plan.snapshot
    if timing == "consumer":
        use = global_use(snapshot, plan.schemas)
        if use is not None and use.returned:
            maximum = input_cardinality_bound(use.lookup, use.lookup.plan.root, bound, plan.schemas)
            if maximum is None or maximum >= 1 << 64:
                return None
            return _Demand((use.lookup,), use.probe)
    nodes = snapshot.plan.node_map()
    main = _plan_descendants(nodes, snapshot.plan.root)
    if any(isinstance(nodes[k], LateralApply) for k in main):
        return None  # The right input could be skipped on an empty left input.
    consumers = set()
    lookups = []
    for node, column in guarded_columns(snapshot.plan):
        if node.id not in main or sites[node.id].grouped:
            return None
        group, value = counted_scalar(nodes, node, column, plan.schemas)
        lookups.append((group.input, value.input, None))
        if timing == "consumer":
            uses = sites[node.id].uses
            if not uses:
                return None
            consumers.update(uses)
    for sub in snapshot.plan.subplans:
        if not isinstance(sub, ScalarSubplan) or sub.dependencies:
            continue
        consumers.update(sub.consumers)
        lookups.append((sub.root, sub.output.column, sub.consumers))
    if not lookups:
        return None
    probe = None
    if timing == "consumer":
        if len(consumers) != 1 or not consumers <= main:
            return None
        probe = _probe(snapshot, nodes, next(iter(consumers)))
        if probe is None:
            return None
    closed = []
    for root, name, calls in lookups:
        lookup = closed_lookup(snapshot, nodes, root, name, allow_branches=True)
        if lookup is None:
            return None
        maximum = input_cardinality_bound(lookup, root, bound, plan.schemas)
        if maximum is None or maximum >= 1 << 64:
            return None
        # A raw scalar still fails only on invocation. It can stand in for
        # an eager producer if some original call is forced on every failure.
        if timing == "producer" and calls is not None and not any(
                k in main and (source := _probe(snapshot, nodes, k)) is not None
                and lookup_forces_probe(lookup, source, plan.schemas, bound) for k in calls):
            return None
        closed.append(lookup)
    return _Demand(tuple(closed), probe)


def _returned_consumers(left, right, bound):
    """A returned scalar checks only the groups reached by its probe.

    Compare each complete lookup, including successful values. Once a
    probe determines every value, a failed component fails the result
    and successful components can be combined on those same probe fields.
    """
    def compare(sub, a, b):
        if sub.dependencies:
            return keyed_scalar_equivalent(a, b, bound, (a.snapshot, b.snapshot), timing="consumer")
        plans = {"before": a, "after": b}
        return _global_demands(plans, {k: _sites(v) for k, v in plans.items()}, "consumer", bound)

    return compare_returned(left, right, (left.snapshot, right.snapshot), compare)


def _structural(plans, sites, timing, bound):
    if timing == "consumer" and any(len(g) > 1 for g in sites.values()):
        if _returned_consumers(*plans.values(), bound):
            return True
    return _global_demands(plans, sites, timing, bound)


def _global_demands(plans, sites, timing, bound):
    left, right = plans.values()
    demand = "consumer" if timing == "independent" else timing
    a, b = (_demands(plan, sites[side], demand, bound) for side, plan in plans.items())
    if a is None or b is None:
        return False

    def equal(x, y):
        return proven_observation(x, y, before_evaluation=True, row_bound=bound,
                                  schemas=(left.schemas, right.schemas), preserve_scan_order=False) == "bag"

    if demand == "consumer":
        # If both probes reach every failing lookup, they need not be
        # equal. Independent placement also requires this implication
        # on each checked side, even when the probe bags agree.
        common = equal(a.probe, b.probe)
        for (side, plan), view in zip(plans.items(), (a, b), strict=True):
            required = not common or (timing == "independent" and bool(sites[side]))
            if required and not all(lookup_forces_probe(x, view.probe, plan.schemas, bound) for x in view.lookups):
                return False
    # A duplicate check at the same demand site cannot change the OR of
    # cardinality failures. Cover every lookup in both directions.
    if (not all(any(equal(x, y) for y in b.lookups) for x in a.lookups)
            or not all(any(equal(x, y) for x in a.lookups) for y in b.lookups)):
        return False
    # Equal failures are now established. On success a demanded scalar is
    # empty or singleton. When the common probe is empty, the filter sees
    # no rows, so replacing its unused scalar by MIN is also harmless.
    guards = {(side, node) for side in sites for node in sites[side]}
    return guarded_logical_bags(left, right, bound, guards, allow_branches=True)


@dataclass(frozen=True, slots=True)
class _TimingProblem:
    problem: Problem
    branches: tuple[MismatchBranch, ...]
    flags: dict[tuple[str, ...], smt.Term]
    sufficient: MismatchBranch | None

    def try_paired(self, solver, budget: SolverBudget) -> str | None:
        """Only refutation of the stronger mismatch can settle the comparison."""
        if self.sufficient is None:
            return None
        part = budget.share(3, 4000)
        if part is None or not (ms := part.remaining_ms()):
            return None
        answer, = verify.query_diagnostic_obligations(self.problem, (self.sufficient,), solver, ms)
        return self.sufficient.name if answer.status == "unsat" else None


def _problem(plans, sites, bound, timing, timeout_ms, *, errors_only, pair_slots=False):
    script = smt.Script(timeout_ms)
    scalar = Encoder(script, text_size_exclusions={})
    for plan in plans.values():
        scalar.register_parameters(query_parameters(plan.snapshot))
    db = Database(plans["before"].snapshot, bound, script, logical_key_compaction=True)
    flags, results = _evaluate(plans, sites, db, scalar, independent=timing == "independent")
    if any(outcome.enabled != smt.TRUE for outcome in results.values()):
        raise ValueError("timing proof requires unconditionally enabled results")
    before, after = (flags[side, timing] for side in plans)
    errors = smt.not_(smt.eq(before, after))
    branches = [MismatchBranch("different_errors", errors)]
    sufficient = None
    if not errors_only:
        left, right = results["before"].relation, results["after"].relation
        success = smt.and_(smt.not_(before), smt.not_(after))
        different = smt.and_(success, smt.not_(bag_equal(left, right, scalar)))
        branches.append(MismatchBranch("different_successful_bags", different))
        # These are deterministic executions. Equal error bits and equal
        # slots on success suffice even when exact decimal divisions are
        # expensive. Preserve every timing choice in the stronger check.
        if pair_slots and scalar.arithmetic_proof.has_divisions and (aligned := aligned_bag(left, right)) is not None:
            mismatch = smt.or_(errors, smt.and_(success, smt.not_(aligned)))
            abstract = scalar.arithmetic_proof.abstract_mismatch(script, mismatch, Abstraction.INTEGER)
            if abstract is not None:
                sufficient = MismatchBranch("paired_timing_rows", abstract)
    if scalar.uses_abstract_integral_average or scalar.list_parameters or scalar.text_size_exclusions:
        raise ValueError("timing proof requires exact aggregate, parameter and text domains")
    goal = MismatchBranch("scalar_timing", smt.or_(*(b.predicate for b in branches)))
    problem = diagnostic_problem(db, scalar, goal)
    return _TimingProblem(problem, tuple(branches), flags, sufficient)


def explain_timing(before, after, observation, domain, sizes, solver, timeout_ms, construction_ms, *, candidate_rows=2):
    """Keep the small counterexample search separate from the full-domain proof."""
    from .scalar_demand import timing_example

    # Keep automatic diagnostics small. A prior guard witness can justify
    # trying three or four rows after the usual two-row search.
    sample = at_most_rows(domain, min(4, max(2, candidate_rows)))
    example = timing_example(before, after, observation, sample, solver, timeout_ms, construction_ms)
    if example is not None and example["conflict"] == "every_fixed_placement":
        return example, None

    # Neither a conflict nor its absence proves anything about agreement.
    # Without a conflict check every independent placement. Otherwise,
    # the example selects the remaining uniform hypothesis to check.
    alternative = "independent" if example is None else (
        "consumer" if example["conflict"] == "producer" else "producer")
    for size in sorted(sizes, reverse=True):
        bound = at_most_rows(domain, size)
        try:
            # Use row-level SMT for a proof only at a requested two-row bound.
            proof = verify_timing(before, after, observation, bound, solver, min(timeout_ms, 2000),
                                  construction_ms, alternative, structural_only=size != 2)
        except ValueError:
            # A client Take may drain the full input only at smaller bounds.
            continue
        except (ConstructionTimeout, verify.SolverError):
            break
        if proof is not None and proof["status"] == "VERIFIED_BOUNDED_CONDITIONAL":
            return example, proof
    return example, None


def verify_timing(before, after, observation, bound, solver, timeout_ms, construction_ms, timing, *,
                  structural_only=False):
    """A verdict under an explicit timing contract never changes the ordinary verdict."""
    bound = as_table_bounds(bound)
    assumption = TIMING_ASSUMPTIONS[timing]
    report = {"scope": "logical_pair_with_scalar_timing", "timing": timing, "assumption": assumption,
              "assumptions": [{"kind": "scalar_timing", "timing": timing, "premise": assumption}],
              "comparison_scope": "OPTIMIZER_TRANSFORMATION_PAIR", **bound_json(bound), "task_bound": TASKS}
    with construction_deadline(construction_ms):
        if any(s.stage_graph is not None for s in (before, after)):
            raise ValueError("scalar timing requires logical plans in the default scalar mode")
        left, right, anchor = validate_transformation(before, after, observation, bound)
        if any(s.semantic_mode is not None for s in (before, after, observation)):
            raise ValueError("scalar timing requires logical plans in the default scalar mode")
        inputs = timing_inputs(left, right, bound)
        ordered = observation_ordered(anchor)
        report["observation_kind"] = "sequence" if ordered else "bag"
        checks = [(v, guarded_columns(v.snapshot.plan)) for v in (left, right)]
        if not any(columns for _, columns in checks):
            raise ValueError("neither plan has a checked scalar projection")
        # Reuse an ordinary proof only if checks cannot fail, or it
        # explicitly matches the demand at both ends. The membership
        # certificate proves a failing lookup reaches its comparison.
        # The filter certificate pairs the checks and preserves the
        # leading membership gate, left input or checked range.
        strict = verify.build_transformation_pair_problem(
            before, after, bound, timeout_ms, observation_snapshot=observation, structural_only=True)
        fixed_timing = timing != "independent"
        matched = {Method.MEMBERSHIP, Method.CHECKED_FILTER, Method.KEYED_SCALAR, Method.GLOBAL_SCALAR}
        if (strict is not None and strict.unconditional_certificate
                and (fixed_timing and strict.method in matched or all(_bounded(v, columns, bound) for v, columns in checks))):
            return {**report, "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": strict.proof_method}
        if ordered and not inputs.matching_order:
            raise ValueError("scalar timing requires a matching terminal order and limit")
        # Under the stated hypothesis each pre-sort result expression
        # is demanded. No ordinary proof may use these stripped roots.
        left, right = inputs.bags
        demand_roots = left.snapshot, right.snapshot
        # A filtered group can be matched on parameters for the consumer
        # diagnostic. The same form also exposes every original producer
        # with its unchanged count when checking the producer hypothesis.
        normalize = filter_after_attachment if timing == "producer" else _consumer_inputs
        plans = {"before": normalize(left), "after": normalize(right)}
        sites = {k: _sites(v) for k, v in plans.items()}
        if keyed_scalar_equivalent(*plans.values(), bound, demand_roots, timing=timing):
            return {**report, "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": ReportMethod.KEYED_DEMAND.code}
        if _structural(plans, sites, timing, bound):
            return {**report, "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": ReportMethod.SCALAR_DEMAND.code}
    if structural_only:
        return None
    # A small counterexample is valid at every larger cap. Compare successful
    # results too, unless a terminal limit or projection could hide their difference.
    searches = [(bound, False)]
    if any(table_rows(bound, t) > 2 for t in before.tables if not t.derived_from):
        searches.insert(0, (at_most_rows(bound, 2), inputs.proof_only))
    if timing == "producer" or all(sites.values()):
        # A changed lookup can trip just one guard, including when both
        # plans check a count and the consumer reads the lookup table
        # again. Keep the whole plans but start with other tables empty.
        # Only a difference in errors can complete this sample.
        tables = _lookup_tables(plans)
        small, _ = searches[0]
        empty = {t.name: 0 for t in before.tables if not t.derived_from and t.name not in tables
                 and table_rows(small, t)}
        if empty:
            searches.insert(0, (replace(small, caps={**small.caps, **empty}), True))
    for sample, errors_only in searches:
        try:
            with construction_deadline(construction_ms):
                trial = _problem(plans, sites, sample, timing, timeout_ms,
                                 errors_only=errors_only, pair_slots=sample == bound)
        except (ValueError, ConstructionTimeout):
            if sample == bound:
                raise
            continue
        budget = SolverBudget.start(timeout_ms)
        if sample == bound and not errors_only and (check := trial.try_paired(solver, budget)):
            return {**report, "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": ReportMethod.TIMING_SMT.code,
                    "sufficient_check": check}
        remaining = budget.remaining_ms()
        if remaining == 0:
            if sample == bound:
                return {**report, "status": "UNKNOWN", "reason": "scalar timing deadline exceeded"}
            continue
        problem, branches, flags = trial.problem, trial.branches, trial.flags
        replay = confirm_timing_flags(problem, flags, compare_results=True)
        queries = verify.query_diagnostic_obligations(
            problem, branches, solver, remaining, include_inputs=True, extra_values=tuple(flags.values()),
            confirm_input=replay)
        unknown = None
        for branch, query in zip(branches, queries, strict=True):
            if query.status == "unsat":
                continue
            if query.status != "sat":
                unknown = query.reason or "inconclusive scalar timing check"
                continue
            if problem.model.abstract_udf or problem.model.abstract_text and replay is None:
                return {**report, "status": "UNKNOWN", "reason": "candidate uses abstract functions"}
            values = {k: verify.term_value(v, query.values) for k, v in flags.items()}
            if any(type(value) is not bool for value in values.values()):
                raise verify.SolverError("invalid scalar timing flag")
            errors = [s for s in plans if values[s, timing]]
            if len(errors) != int(branch.name == "different_errors"):
                raise verify.SolverError("inconsistent scalar timing witness")
            if not errors and inputs.proof_only:
                return {**report, "status": "UNKNOWN",
                        "reason": "the terminal limit or projection might hide the bag difference"}
            candidate = verify.decode_model_inputs(problem, query.values)
            example = _example(sites, values, candidate)
            if replay is not None:
                report["witness_method"] = "function_independent"
            return {**report, "status": "COUNTEREXAMPLE_CONDITIONAL", "sample_bounds": bound_json(sample),
                    "witness_error_side": errors[0] if errors else None, "outcomes": example["outcomes"][timing],
                    "guards": example["guards"], **candidate}
        if sample == bound and not errors_only:
            if unknown:
                return {**report, "status": "UNKNOWN", "reason": unknown}
            return {**report, "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": ReportMethod.TIMING_SMT.code}
