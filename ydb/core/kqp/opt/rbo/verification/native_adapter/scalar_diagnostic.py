"""Find concrete inputs for comparing a native scalar-cardinality check in both optimizers."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
import sys

from rbo_verifier import smt
from rbo_verifier.bounds import bound_json, resolve_table_bounds, table_rows
from rbo_verifier.bundle import _union_catalog, build_scalar_guard_search
from rbo_verifier.cli import _ConstructionDeadlineUnavailable, _ConstructionTimeout, _construction_deadline, add_input_restrictions
from rbo_verifier.ir import PointLookup, Project, ScalarSubplan, Scan, _plan_descendants
from rbo_verifier.physical_congruence import bounded_scalar_guards
from rbo_verifier.stages import TASKS
from rbo_verifier.verify import SolverError, VerificationError, decode_model_inputs, query_diagnostic_obligations

from .endpoints import load_capture


def _search_bounds(pairs, tables, bound):
    subplan_tables = set()
    for left, _ in pairs:
        nodes = left.plan.node_map()
        catalog = left.table_map()
        for sub in left.plan.subplans:
            if isinstance(sub, ScalarSubplan):
                sources = set()
                for node_id in _plan_descendants(nodes, sub.root):
                    node = nodes[node_id]
                    if isinstance(node, (Scan, PointLookup)):
                        sources.add(catalog[node.table].derived_from or node.table)
                if sources:
                    subplan_tables.add(tuple(sorted(sources)))
    base = {t.name: table_rows(bound, t) for t in tables if not t.derived_from}
    tried = set()
    for sources in sorted(subplan_tables, key=lambda s: (len(s), s)) or [tuple(base)]:
        caps = {name: min(2, n) if name in sources else 0 for name, n in base.items()}
        key = tuple(caps.values())
        if caps != base and key not in tried:
            yield replace(bound, caps=caps)
            tried.add(key)
    yield bound


def find_inputs(pairs, tables, bound, solver, timeout_ms, construction_ms):
    report = {"scope": "scalar_cardinality_replay_input", **bound_json(bound), "task_bound": TASKS, "attempts": []}
    guarded = [(right, [(n, c) for n in right.plan.nodes if isinstance(n, Project)
                        for c in n.columns if c.require_at_most_one is not None]) for _, right in pairs]
    guarded = [(right, guards) for right, guards in guarded if guards]
    if not guarded:
        return {**report, "status": "NO_FINAL_GUARD"}
    try:
        with _construction_deadline(construction_ms):
            if all(bounded_scalar_guards(plan, guards, bound) for plan, guards in guarded):
                return {**report, "status": "NO_CANDIDATE", "proof_method": "scalar_guard_cardinality"}
    except (_ConstructionTimeout, ValueError):
        pass
    for search in _search_bounds(pairs, tables, bound):
        attempt = bound_json(search)
        report["attempts"].append(attempt)
        try:
            with _construction_deadline(construction_ms):
                problem = build_scalar_guard_search(pairs, search, timeout_ms)
            query, = query_diagnostic_obligations(problem, (problem.semantic_mismatch,), solver, timeout_ms,
                                                  include_inputs=True)
            attempt["status"] = query.status.upper()
            if query.reason:
                attempt["reason"] = query.reason
            if query.status == "sat":
                candidate = decode_model_inputs(problem, query.values)
                return {**report, "status": "CANDIDATE", "candidate": candidate}
        except (_ConstructionTimeout, VerificationError, smt.SmtError) as error:
            attempt.update(status="UNKNOWN", reason=str(error))
    return {**report, "status": "NO_CANDIDATE" if attempt["status"] == "UNSAT" else "UNKNOWN"}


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
            bound = resolve_table_bounds(options.rows, options.table_rows, tables, options.integer_range, options.determines, options.max_text_bytes, options.max_key_rows)
        report = find_inputs(pairs, tables, bound, options.solver, options.timeout_ms, options.construction_timeout_ms)
        print(json.dumps({**metadata, **report}, sort_keys=True))
        return 2 if report["status"] == "UNKNOWN" else 0
    except (ValueError, OSError, SolverError, _ConstructionTimeout, _ConstructionDeadlineUnavailable) as error:
        print(json.dumps({"scope": "scalar_cardinality_replay_input", "status": "UNKNOWN", "reason": str(error)}), file=sys.stderr)
        return 2
