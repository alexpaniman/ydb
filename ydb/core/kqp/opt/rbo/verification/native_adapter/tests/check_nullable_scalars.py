"""Replay nullable scalar captures and check that suppressing a required error is observable."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path

from native_adapter.cli import load_for_verification
from offline.witness import bind_witness
from rbo_verifier import guard_probe, verify
from rbo_verifier.ir import Expr, Filter, decode_table_identity
from tools.regression_inputs import nullable_scalar_cases


BOUND = 10**18
TIMEOUT = 10000


def empty_lookup(snapshot):
    """Deliberately lose all matches, preserving the outer comparison."""
    plan = snapshot.plan
    test, = [n for n in plan.nodes if isinstance(n, Filter) and n.predicate.kind in {"eq", "and"}]
    disabled = replace(test, predicate=Expr("literal", result_type="Bool", nullable=False, value=False))
    nodes = tuple(disabled if node is test else node for node in plan.nodes)
    return replace(snapshot, plan=replace(plan, nodes=nodes))


def duplicate_input(snapshot):
    # One probe and two distinct payloads also fail after GROUP BY. OFFSET 1
    # leaves the page empty but cannot suppress the filter's cardinality error.
    tables = {decode_table_identity(t.name)["path"]: t.name for t in snapshot.tables}
    return {
        tables["/Root/t1"]: [dict(a=0, b=5, c=0, e=5)],
        tables["/Root/t2"]: [dict(a=i, b=5, c=i, e=None) for i in (1, 2)],
    }


def check(path, required, solver):
    before, after = (load_for_verification(path / f"native-structure-{i}.json", explicit_rows=True)[0]
                     for i in (0, 1))

    def problem(left, right, *, explicit=False):
        return verify.build_transformation_pair_problem(
            left, right, 2 if explicit else BOUND, TIMEOUT, observation_snapshot=before,
            structural_only=not explicit, explicit_rows=explicit)

    outcomes = Counter()
    for reverse in (False, True):
        a, b = (after, before) if reverse else (before, after)
        proof = problem(a, b)
        result = verify.solve(problem(a, b, explicit=True), solver, 2, TIMEOUT)
        expected = "VERIFIED_BOUNDED" if required else "UNKNOWN"
        if (proof is not None) != required or result.status != expected:
            raise AssertionError((path, reverse, expected, proof and proof.proof_method, result.status))
        outcomes[expected] += 1
        if not required:
            probe = guard_probe.prepare(a, b, before, BOUND, TIMEOUT)
            report = guard_probe.check(probe, solver, BOUND, TIMEOUT) if probe else None
            if not report or report.get("status") != "UNKNOWN" or not report.get("guard_example"):
                raise AssertionError((path, reverse, report))
            continue

        changed = empty_lookup(after)
        x, y = (changed, before) if reverse else (before, changed)
        if problem(x, y) is not None:
            raise AssertionError((path, reverse, "proved a lost cardinality check"))
        replay = problem(x, y, explicit=True)
        bind_witness(replay, duplicate_input(before))
        result = verify.solve(replay, solver, 2, TIMEOUT)
        if result.status != "COUNTEREXAMPLE" or result.witness_error_side != ("after" if reverse else "before"):
            raise AssertionError((path, reverse, result.status, result.witness_error_side))
        outcomes["mutation_counterexample"] += 1
    return outcomes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--workers", type=int, default=12)
    args = parser.parse_args()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        jobs = [pool.submit(check, args.captures / f"GeneratedNullable-{i:02}.sql", required, args.solver)
                for i, (_, required) in enumerate(nullable_scalar_cases(), 1)]
        print(sum((job.result() for job in jobs), Counter()))
