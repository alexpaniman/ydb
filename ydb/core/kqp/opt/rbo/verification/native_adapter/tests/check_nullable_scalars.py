"""Replay nullable scalar captures and check that suppressing a required error is observable."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path

from native_adapter.cli import load_for_verification
from offline.witness import bind_witness
from rbo_verifier import guard_probe, verify
from rbo_verifier.ir import Aggregate, Expr, Filter, Project, decode_table_identity
from tools.regression_inputs import nullable_scalar_cases, scalar_predicate_cases


BOUND = 10**18
TIMEOUT = 10000


def empty_lookup(snapshot):
    """Drop the input to COUNT/MIN without changing any shared probe scan."""
    plan = snapshot.plan
    checked, = [n for n in plan.nodes if isinstance(n, Project) and any(c.require_at_most_one for c in n.columns)]
    group = plan.node_map()[checked.input]
    if not isinstance(group, Aggregate):
        raise AssertionError("expected a grouped scalar check")
    empty = Filter("empty_lookup", group.input, Expr("literal", result_type="Bool", nullable=False, value=False))
    nodes = tuple(replace(n, input=empty.id) if n is group else n for n in plan.nodes)
    return replace(snapshot, plan=replace(plan, nodes=(*nodes, empty)))


def duplicate_input(snapshot, predicates):
    # One probe and two distinct payloads also fail after GROUP BY. OFFSET 1
    # leaves the page empty but cannot suppress the filter's cardinality error.
    tables = {decode_table_identity(t.name)["path"]: t.name for t in snapshot.tables}
    if predicates:
        # A self lookup reads both probe rows. Keep e NULL on both sides
        # to distinguish a required presence test from a masked comparison.
        pair = [dict(a=i, b=5, c=1, e=None) for i in (1, 2)]
        if "/Root/t2" not in tables:
            return {tables["/Root/t1"]: pair}
        return {tables["/Root/t1"]: pair[:1], tables["/Root/t2"]: pair}
    return {
        tables["/Root/t1"]: [dict(a=0, b=5, c=0, e=5)],
        tables["/Root/t2"]: [dict(a=i, b=5, c=i, e=None) for i in (1, 2)],
    }


def check(path, required, solver, predicates):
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
        if not required and not predicates:
            probe = guard_probe.prepare(a, b, before, BOUND, TIMEOUT)
            report = guard_probe.check(probe, solver, BOUND, TIMEOUT) if probe else None
            if not report or report.get("status") != "UNKNOWN" or not report.get("guard_example"):
                raise AssertionError((path, reverse, report))
            continue

        # Compare the checked form itself for predicate cases. A mandatory
        # error in the original call could otherwise hide a missed read.
        original = after if predicates else before
        changed = empty_lookup(after)
        x, y = (changed, original) if reverse else (original, changed)
        if problem(x, y) is not None:
            raise AssertionError((path, reverse, "proved a lost cardinality check"))
        replay = problem(x, y, explicit=True)
        bind_witness(replay, duplicate_input(before, predicates))
        result = verify.solve(replay, solver, 2, TIMEOUT)
        if not required:
            if result.status != "UNKNOWN":
                raise AssertionError((path, reverse, "potentially masked error", result.status))
            outcomes["mutation_unknown"] += 1
            continue
        if result.status != "COUNTEREXAMPLE" or result.witness_error_side != ("after" if reverse else "before"):
            raise AssertionError((path, reverse, result.status, result.witness_error_side))
        outcomes["mutation_counterexample"] += 1
    return outcomes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--workers", type=int, default=12)
    parser.add_argument("--suite", choices=("nullable-scalars", "scalar-predicates"), default="nullable-scalars")
    args = parser.parse_args()
    predicates = args.suite == "scalar-predicates"
    family, cases = ("Predicate", scalar_predicate_cases) if predicates else ("Nullable", nullable_scalar_cases)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        jobs = [pool.submit(check, args.captures / f"Generated{family}-{i:02}.sql", required, args.solver, predicates)
                for i, (_, required) in enumerate(cases(), 1)]
        print(sum((job.result() for job in jobs), Counter()))
