"""Find concrete inputs for comparing a native scalar-cardinality check in both optimizers."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
import sys

from rbo_verifier import smt
from rbo_verifier.bounds import bound_json, resolve_table_bounds, table_rows
from rbo_verifier.bundle import _prepare_bundle, _union_catalog, build_scalar_guard_search
from rbo_verifier.cli import _ConstructionDeadlineUnavailable, _ConstructionTimeout, _construction_deadline, add_input_restrictions
from rbo_verifier.ir import Expr, Filter, PointLookup, Project, ScalarSubplan, Scan, _conjuncts, _plan_descendants, expression_columns
from rbo_verifier.physical_congruence import bounded_scalar_guards, scalar_guards_match_demanded_errors
from rbo_verifier.stages import TASKS
from rbo_verifier.verify import SolverError, VerificationError, decode_model_inputs, query_diagnostic_obligations

from .endpoints import load_capture


def _guarded_columns(plan):
    return [(n, c) for n in plan.nodes if isinstance(n, Project)
            for c in n.columns if c.require_at_most_one is not None]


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
    def sources(plan, roots):
        catalog = plan.table_map()
        nodes = plan.plan.node_map()
        for root in roots:
            subtree = (nodes[k] for k in _plan_descendants(nodes, root))
            names = {catalog[n.table].derived_from or n.table for n in subtree if isinstance(n, (Scan, PointLookup))}
            if names:
                yield tuple(sorted(names))

    guard_tables = set()
    subplan_tables = set()
    for left, right in pairs:
        guard_tables.update(sources(right, {n.input for n, _ in _guarded_columns(right.plan)}))
        subplan_tables.update(sources(left, (s.root for s in left.plan.subplans if isinstance(s, ScalarSubplan))))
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
    guarded = {i: guards for i, (_, right) in enumerate(pairs) if (guards := _guarded_columns(right.plan))}
    if not guarded:
        return {**report, "status": "NO_FINAL_GUARD"}
    try:
        with _construction_deadline(construction_ms):
            _, validated, _, _ = _prepare_bundle(pairs, bound, smt.Script())
            method = "scalar_guard_cardinality"
            for index, guards in guarded.items():
                before, after = validated[index]
                if bounded_scalar_guards(after.snapshot, guards, bound):
                    continue
                if not scalar_guards_match_demanded_errors(before, after, guards, bound):
                    break
                method = "scalar_guard_matches_initial_error"
            else:
                return {**report, "status": "NO_CANDIDATE", "proof_method": method}
    except (_ConstructionTimeout, ValueError):
        pass
    variants = [("captured", pairs)]
    prefilter_timeout = None
    try:
        with _construction_deadline(construction_ms):
            filtered = tuple((_prefilter_scalar_comparisons(left), right) for left, right in pairs)
            if any(left is not original for (left, _), (original, _) in zip(filtered, pairs)):
                variants.append(("independent_conjuncts_first", filtered))
    except _ConstructionTimeout as error:
        prefilter_timeout = str(error)
    for search in _search_bounds(pairs, tables, bound):
        attempts = []
        for order, endpoints in variants:
            attempt = {**bound_json(search), "initial_filter_order": order}
            attempts.append(attempt)
            report["attempts"].append(attempt)
            try:
                with _construction_deadline(construction_ms):
                    problem = build_scalar_guard_search(endpoints, search, timeout_ms)
                query, = query_diagnostic_obligations(problem, (problem.semantic_mismatch,), solver, timeout_ms,
                                                      include_inputs=True)
                attempt["status"] = query.status.upper()
                if query.reason:
                    attempt["reason"] = query.reason
                if query.status == "sat":
                    candidate = decode_model_inputs(problem, query.values)
                    return {**report, "status": "CANDIDATE", "candidate": candidate, "initial_filter_order": order}
            except (_ConstructionTimeout, VerificationError, smt.SmtError) as error:
                attempt.update(status="UNKNOWN", reason=str(error))
    # The last search covers the full input bound. Both modeled evaluation
    # orders must exclude a candidate before reporting its absence.
    if prefilter_timeout is not None:
        report["attempts"].append({**bound_json(bound), "initial_filter_order": "independent_conjuncts_first",
                                   "status": "UNKNOWN", "reason": prefilter_timeout})
        return {**report, "status": "UNKNOWN"}
    absent = all(a["status"] == "UNSAT" for a in attempts)
    return {**report, "status": "NO_CANDIDATE" if absent else "UNKNOWN"}


def main(arguments, load_endpoint):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--rows", type=int, default=2)
    parser.add_argument("--timeout-ms", type=int, default=5000, help="solver and model extraction budget per search")
    parser.add_argument("--construction-timeout-ms", type=int, default=10000, help="loading or construction budget per search")
    add_input_restrictions(parser)
    options = parser.parse_args(arguments)
    try:
        if options.rows < 0 or min(options.timeout_ms, options.construction_timeout_ms) <= 0:
            raise ValueError("row bounds must be nonnegative and time budgets positive")
        with _construction_deadline(options.construction_timeout_ms):
            pairs, metadata = load_capture(options.capture, load_endpoint)
            tables = _union_catalog(pairs)
            bound = resolve_table_bounds(options.rows, options.table_rows, tables, options.integer_range, options.determines,
                                         options.max_text_bytes, options.max_key_rows, options.max_decimal_abs_sum)
        report = find_inputs(pairs, tables, bound, options.solver, options.timeout_ms, options.construction_timeout_ms)
        print(json.dumps({**metadata, **report}, sort_keys=True))
        return 2 if report["status"] == "UNKNOWN" else 0
    except (ValueError, OSError, SolverError, _ConstructionTimeout, _ConstructionDeadlineUnavailable) as error:
        print(json.dumps({"scope": "scalar_cardinality_replay_input", "status": "UNKNOWN", "reason": str(error)}), file=sys.stderr)
        return 2
