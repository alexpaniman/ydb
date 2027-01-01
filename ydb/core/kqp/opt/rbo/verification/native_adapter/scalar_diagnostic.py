"""Find concrete replay inputs for scalar cardinality checks in logical rewrites or final captures."""

import argparse
from dataclasses import replace
from functools import partial
import json
from pathlib import Path
import sys

from rbo_verifier.methods import ReportMethod
from rbo_verifier import smt
from rbo_verifier.analysis import source_table_sets
from rbo_verifier.bounds import bound_json, table_rows
from rbo_verifier.admission import admit_bundle, union_catalog
from rbo_verifier.bundle import build_scalar_guard_search
from rbo_verifier.native_pair import load_native_pair
from rbo_verifier.deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from rbo_verifier.input_options import add_input_restrictions, resolve_input_bounds
from rbo_verifier.ir import (
    Expr, Filter, NativeContextBoundary, ResultObservation, ScalarSubplan, Snapshot, _conjuncts, expression_columns,
)
from rbo_verifier.physical_congruence import bounded_scalar_guards, scalar_guards_match_demanded_errors
from rbo_verifier.scalar_inputs import guarded_columns
from rbo_verifier.stages import TASKS
from rbo_verifier.verify import SolverError, VerificationError, decode_model_inputs, query_diagnostic_obligations

from .endpoints import load_capture
from .scalar_demand import find_demand_input


def _prefilter_scalar_comparisons(snapshot):
    """Replay hypothesis for engines that push independent filter conjuncts below a scalar lookup."""
    consumers = {}
    for sub in snapshot.plan.subplans:
        for node in sub.consumers:
            consumers.setdefault(node, []).append(sub)
    if not consumers:
        return snapshot

    def row_predicate(expr):
        return expr.kind in {"column", "literal", "null", "eq", "lt", "lte", "gt", "gte", "exists",
                             "and", "or", "not", "in"} and all(row_predicate(a) for a in expr.args)

    original = snapshot.plan.node_map()
    nodes = []
    for node in snapshot.plan.nodes:
        bindings = consumers.get(node.id, ())
        if (isinstance(node, Filter) and len(bindings) == 1
                and isinstance(bindings[0], ScalarSubplan) and not bindings[0].dependencies):
            binding = bindings[0].binding
            dependent, independent = [], []
            for term in _conjuncts(node.predicate):
                if binding in expression_columns(term):
                    dependent.append(term)
                else:
                    independent.append(term)
            name = "$probe_filter." + node.id
            if (independent and all(row_predicate(p) for p in independent) and len(dependent) == 1 and dependent[0].kind == "eq"
                    and not dependent[0].null_safe and Expr("column", column=binding) in dependent[0].args
                    and all(a.kind == "column" for a in dependent[0].args) and name not in original):
                predicate = independent[0] if len(independent) == 1 else Expr("and", tuple(independent))
                nodes.append(Filter(name, node.input, predicate))
                node = replace(node, input=name, predicate=dependent[0])
        nodes.append(node)
    if len(nodes) == len(original):
        return snapshot
    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes)))


def _search_bounds(pairs, tables, bound):
    guard_tables = set()
    subplan_tables = set()
    for left, right in pairs:
        guard_tables.update(source_table_sets(right, {n.input for n, _ in guarded_columns(right.plan)}))
        subplan_tables.update(source_table_sets(left, (s.root for s in left.plan.subplans if isinstance(s, ScalarSubplan))))
    base = {t.name: table_rows(bound, t) for t in tables if not t.derived_from}
    tried = set()
    # A failing guard needs rows from its own producer. Try those sparse
    # databases before unrelated scalar subqueries, then the full domain.
    ordered = sorted(guard_tables | subplan_tables, key=lambda s: (s not in guard_tables, len(s), s))
    for source_tables in ordered or [tuple(base)]:
        caps = {name: min(2, n) if name in source_tables else 0 for name, n in base.items()}
        key = tuple(caps.values())
        if caps != base and key not in tried:
            yield replace(bound, caps=caps)
            tried.add(key)
    yield bound


def find_inputs(pairs, tables, bound, solver, timeout_ms, construction_ms):
    report = {"scope": "scalar_cardinality_replay_input", **bound_json(bound), "task_bound": TASKS, "attempts": []}
    guarded = {i: guards for i, (_, right) in enumerate(pairs) if (guards := guarded_columns(right.plan))}
    if not guarded:
        return {**report, "status": "NO_FINAL_GUARD"}
    try:
        with construction_deadline(construction_ms):
            validated = admit_bundle(pairs, bound).roots
            method = ReportMethod.GUARD_CARDINALITY.code
            for index, guards in guarded.items():
                before, after = validated[index]
                if bounded_scalar_guards(after.snapshot, guards, bound):
                    continue
                if not scalar_guards_match_demanded_errors(before, after, guards, bound):
                    break
                method = ReportMethod.GUARD_MATCH.code
            else:
                return {**report, "status": "NO_CANDIDATE", "proof_method": method}
    except (ConstructionTimeout, ValueError):
        pass
    variants = [("captured", pairs)]
    prefilter_timeout = None
    try:
        with construction_deadline(construction_ms):
            filtered = tuple((_prefilter_scalar_comparisons(left), right) for left, right in pairs)
            if any(left is not original for (left, _), (original, _) in zip(filtered, pairs)):
                variants.append(("independent_conjuncts_first", filtered))
    except ConstructionTimeout as error:
        prefilter_timeout = str(error)
    for search in _search_bounds(pairs, tables, bound):
        attempts = []
        for order, endpoints in variants:
            attempt = {**bound_json(search), "initial_filter_order": order}
            attempts.append(attempt)
            report["attempts"].append(attempt)
            try:
                with construction_deadline(construction_ms):
                    problem = build_scalar_guard_search(endpoints, search, timeout_ms)
                query, = query_diagnostic_obligations(problem, (problem.semantic_mismatch,), solver, timeout_ms,
                                                      include_inputs=True)
                attempt["status"] = query.status.upper()
                if query.reason:
                    attempt["reason"] = query.reason
                if query.status == "sat":
                    candidate = decode_model_inputs(problem, query.values)
                    return {**report, "status": "CANDIDATE", "candidate": candidate, "initial_filter_order": order}
            except (ConstructionTimeout, VerificationError, smt.SmtError) as error:
                attempt.update(status="UNKNOWN", reason=str(error))
    # The last search covers the full input bound. Both modeled evaluation
    # orders must exclude a candidate before reporting its absence.
    if prefilter_timeout is not None:
        report["attempts"].append({**bound_json(bound), "initial_filter_order": "independent_conjuncts_first",
                                   "status": "UNKNOWN", "reason": prefilter_timeout})
        return {**report, "status": "UNKNOWN"}
    absent = all(a["status"] == "UNSAT" for a in attempts)
    return {**report, "status": "NO_CANDIDATE" if absent else "UNKNOWN"}


def _timing_input(plan):
    """The timing assumption covers only the audited COUNT check on an assigned join."""
    if isinstance(plan, NativeContextBoundary):
        if not plan.only_scalar_guards:
            blocker = next((limit.reason for limit in plan.group_bounds if limit.guard_project is None), plan.reason)
            raise ValueError(blocker)
        return plan.snapshot
    if not isinstance(plan, Snapshot):
        raise ValueError("scalar timing requires a logical snapshot")
    return plan


def main(arguments, load_endpoint, load_logical, *, compare=False):
    parser = argparse.ArgumentParser(description=(
        "Compare logical results assuming one explicit timing for checked scalars." if compare else __doc__))
    if compare:
        parser.set_defaults(capture=None, paired=False)
        from .scalar_timing import TIMING_ASSUMPTIONS
        parser.add_argument("--timing", choices=tuple(TIMING_ASSUMPTIONS), required=True)
    else:
        parser.add_argument("--capture", type=Path, help="buffered Initial/Final capture")
        parser.add_argument("--paired", action="store_true",
                            help="seek two databases with identical scalar inputs that rule out any fixed check timing")
    parser.add_argument("before", nargs="?", type=Path, help="logical archive before the rewrite")
    parser.add_argument("after", nargs="?", type=Path, help="logical archive after the rewrite")
    parser.add_argument("--observation", type=Path, help="original logical archive for a rewrite pair")
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--rows", type=int, default=2)
    parser.add_argument("--timeout-ms", type=int, default=5000, help="solver and model extraction budget per search")
    parser.add_argument("--construction-timeout-ms", type=int, default=10000, help="loading or construction budget per search")
    add_input_restrictions(parser)
    options = parser.parse_args(arguments)
    pair = options.before, options.after, options.observation
    logical = options.capture is None
    if (logical and not all(pair)) or (not logical and any(pair)):
        parser.error("provide BEFORE AFTER --observation INITIAL" if compare else
                     "provide BEFORE AFTER --observation INITIAL or --capture ATTEMPT")
    if options.paired and not logical:
        parser.error("--paired requires BEFORE AFTER --observation INITIAL")
    scope = "logical_scalar_demand" if logical else "scalar_cardinality_replay_input"
    if options.paired:
        scope = "logical_scalar_demand_pair"
    metadata = {}
    if compare:
        scope = "logical_pair_with_scalar_timing"
        metadata["timing"] = options.timing
    try:
        if options.rows < 0 or min(options.timeout_ms, options.construction_timeout_ms) <= 0:
            raise ValueError("row bounds must be nonnegative and time budgets positive")
        with construction_deadline(options.construction_timeout_ms):
            if logical:
                before, after, anchor, digests = load_native_pair(
                    *pair, load_logical, partial(load_logical, observation=True))
                metadata["native_structure_sha256"] = digests
                if not isinstance(anchor, (Snapshot, ResultObservation)):
                    raise ValueError("scalar timing needs an independent logical observation")
                if compare:
                    before, after = _timing_input(before), _timing_input(after)
                elif not isinstance(before, Snapshot) or not isinstance(after, Snapshot):
                    raise ValueError("scalar timing requires logical snapshots")
                tables = before.tables
            else:
                pairs, metadata = load_capture(options.capture, load_endpoint)
                tables = union_catalog(pairs)
            bound = resolve_input_bounds(options, tables)
            metadata.update(bound_json(bound))
        if compare:
            from .scalar_timing import verify_timing
            report = verify_timing(before, after, anchor, bound, options.solver, options.timeout_ms,
                                   options.construction_timeout_ms, options.timing)
        elif logical:
            report = find_demand_input(before, after, anchor, bound, options.solver, options.timeout_ms,
                                       options.construction_timeout_ms, paired=options.paired)
        else:
            report = find_inputs(pairs, tables, bound, options.solver, options.timeout_ms, options.construction_timeout_ms)
        print(json.dumps({**metadata, **report}, sort_keys=True))
        if report["status"] == "COUNTEREXAMPLE_CONDITIONAL":
            return 1
        return 2 if report["status"] == "UNKNOWN" else 0
    except (ValueError, OSError, SolverError, ConstructionTimeout, DeadlineUnavailable) as error:
        print(json.dumps({**metadata, "scope": scope, "status": "UNKNOWN", "reason": str(error)}), file=sys.stderr)
        return 2
