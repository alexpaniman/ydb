"""Replay the three TPC-DS scalar errors on the frozen Initial and Final captures."""

import argparse
from dataclasses import replace
from functools import partial
import json
from pathlib import Path
import subprocess
import sys

from native_adapter.cli import load_for_verification
from native_adapter.endpoints import load_capture
from offline.witness import bind_witness
from rbo_verifier import smt, verify
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.bundle import build_bundle_problem
from rbo_verifier.relation import MismatchBranch


def outcomes(pairs, rows, solver):
    """Pin one database and ask separately about every result slot and status."""
    families = {"before": [], "after": []}
    bounds = TableRowBounds(2, {name: len(values) for name, values in rows.items()})
    problem = build_bundle_problem(pairs, bounds, 60_000,
                                   boundary_observer=lambda side, family: families[side].append(family))
    if problem.proof_method or problem.requires_replay or problem.parameters or problem.list_parameters:
        raise ValueError("expected an explicit parameter-free comparison")
    bind_witness(problem, rows)
    queries = []
    if problem.soundness_exclusion is not None:
        queries.append(MismatchBranch("excluded", problem.soundness_exclusion.predicate))
    for side, slots in families.items():
        for i, family in enumerate(slots):
            for name in ("error", "success"):
                possible = smt.or_(*(smt.exists(tuple(c.term for c in o.choices), smt.and_(
                    o.enabled, o.error if name == "error" else smt.not_(o.error))) for o in family.outcomes))
                queries.append(MismatchBranch(f"{side}_{i}_{name}", possible))
    results = verify.query_diagnostic_obligations(problem, queries, solver, 60_000)
    return {q.name: r.status for q, r in zip(queries, results, strict=True)}


def check(capture, slot, solver):
    pairs, metadata = load_capture(capture, partial(load_for_verification, endpoint=True))
    command = [sys.executable, "-m", "native_adapter", "verify-endpoint", "--capture", capture,
               "--rows", str(10**18), "--solver", solver]
    run = subprocess.run(command, capture_output=True, timeout=120)
    result = json.loads(run.stdout or run.stderr)
    if (run.returncode != 1 or result["status"] != "COUNTEREXAMPLE" or result.get("witness_error_side") != "after"
            or result["row_bound"] != 10**18 or result.get("witness_row_bound") != 2
            or any(result.get(key) != value for key, value in metadata.items())):
        raise ValueError(f"{capture} unexpected comparison result {result}")
    rows = result["witness"]
    populated = [(table, data) for table, data in rows.items() if data]
    if len(populated) != 1 or "/date_dim;" not in populated[0][0] or len(populated[0][1]) != 2:
        raise ValueError(f"{capture} expected two calendar rows and empty probes")
    if len(pairs) != slot + 1:
        raise ValueError(f"{capture} unexpected result count")
    expected = {}
    for i in range(len(pairs)):
        for side in ("before", "after"):
            error = side == "after" and i == slot
            expected[f"{side}_{i}_error"] = "sat" if error else "unsat"
            expected[f"{side}_{i}_success"] = "unsat" if error else "sat"
    actual = outcomes(pairs, rows, solver)
    if actual not in (expected, {**expected, "excluded": "unsat"}):
        raise ValueError(f"{capture} unexpected fixed-input statuses {actual}")
    # Without evidence about the join implementation the same input must
    # reach an unresolved timing exclusion.
    control = tuple((left, replace(right, stage_graph=replace(right.stage_graph, native_block_joins=frozenset())))
                    for left, right in pairs)
    if outcomes(control, rows, solver).get("excluded") != "sat":
        raise ValueError(f"{capture} missing timing exclusion without block join evidence")
    print(capture, actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plans", type=Path, help="extracted rbo-whole-plans directory")
    parser.add_argument("--solver", required=True, type=Path)
    args = parser.parse_args()
    for name, slot in (("tpcds/q6", 0), ("tpcds-spilling/q14", 1), ("tpcds/q54", 0)):
        check(args.plans / "physical" / name / "attempt.json", slot, args.solver)


if __name__ == "__main__":
    main()
