"""Replay mixed-moments captures and challenge the presence tests with pinned inputs."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path

from native_adapter.cli import load_for_verification
from offline.witness import bind_witness
from rbo_verifier import smt, verify
from rbo_verifier.ir import Expr, Filter, Project
from rbo_verifier.relation import MismatchBranch
from tools.regression_inputs import mixed_moment_examples


def reverse_presence(snapshot):
    def flip(expr):
        if expr.kind == "exists":
            return Expr("not", (expr,))
        return replace(expr, args=tuple(map(flip, expr.args)))

    def change(node):
        if isinstance(node, Project):
            return replace(node, columns=tuple(replace(c, expression=flip(c.expression)) for c in node.columns))
        if isinstance(node, Filter):
            return replace(node, predicate=flip(node.predicate))
        return node

    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(map(change, snapshot.plan.nodes))))


def check_witness(path, left, right, observation, solver, rows):
    def problem(explicit):
        return verify.build_transformation_pair_problem(
            left, right, rows, 10000, observation_snapshot=observation, explicit_rows=explicit)

    result = verify.solve(problem(False), solver, rows, 10000)
    if result.status != "COUNTEREXAMPLE" or result.witness_method != "disjoint_outcomes":
        raise AssertionError((path, rows, result.to_json()))
    # Rebuild from the captures, keeping only the reported database.
    replay = problem(True)
    bind_witness(replay, result.witness)
    checks = [MismatchBranch("feasible", smt.TRUE), MismatchBranch("overlap", replay.disjointness_blocker)]
    if replay.soundness_exclusion is not None:
        checks.append(replay.soundness_exclusion)
    actual = [r.status for r in verify.query_diagnostic_obligations(replay, checks, solver, 10000)]
    if actual != ["sat"] + ["unsat"] * (len(checks) - 1):
        raise AssertionError((path, rows, result.witness, actual))


def check_mutation(path, before, wrong, solver):
    for rows in (1, 2):
        for left, right in ((before, wrong), (wrong, before)):
            check_witness(path, left, right, before, solver, rows)

    # One row and a unique dimension match leave no ties or alternative
    # visits. Both a singleton NaN deviation and a singleton AVG are present.
    for value in (None, 3):
        p = verify.build_transformation_pair_problem(before, wrong, 1, 10000,
                                                     observation_snapshot=before, explicit_rows=True)
        bind_witness(p, {t: [dict(id=1, d=1, x=2, v=value) if "/Root/facts;" in t else dict(id=1, k=1)]
                         for t in p.witness})
        checks = [MismatchBranch("feasible", smt.TRUE), MismatchBranch("same", smt.not_(p.semantic_mismatch.predicate))]
        if p.soundness_exclusion is not None:
            checks.append(p.soundness_exclusion)
        actual = [r.status for r in verify.query_diagnostic_obligations(p, checks, solver, 10000)]
        if actual != ["sat"] + ["unsat"] * (len(checks) - 1):
            raise AssertionError((path, value, actual))


def check(case):
    path, sql, solver = case
    before, after = (load_for_verification(path / f"native-structure-{i}.json", explicit_rows=True)[0]
                     for i in (0, 1))
    # Each fact row has at most one matching dimension. For Int16 the
    # largest absolute sum below the root is (rows - 1) * 2**15.
    last = (1 << 38) + 1
    wide = "small_mean, m FROM" in sql
    narrow = "SELECT k, small_mean," in sql
    wrong = reverse_presence(after)
    mutated = wrong != after
    if mutated != ("m IS" in sql):
        raise AssertionError((path, "missing or unexpected presence test"))
    for rows in (3, 10**9, last, last + 1, 10**18):
        expected = not wide and (not narrow or rows <= last)
        for left, right in ((before, after), (after, before)):
            p = verify.build_transformation_pair_problem(
                left, right, rows, observation_snapshot=before, structural_only=True)
            if p is None:
                if expected:
                    raise AssertionError((path, rows, "missing proof"))
            elif not expected or verify.solve(p, solver, rows, 10000).status != "VERIFIED_BOUNDED":
                raise AssertionError((path, rows, p.proof_method))
        if mutated and verify.build_transformation_pair_problem(
                before, wrong, rows, observation_snapshot=before, structural_only=True) is not None:
            raise AssertionError((path, rows, "proved reversed presence test"))

    # Explicit SMT can assign different results to the two orientations
    # of a Welford update when the sample deviation itself is visible.
    for rows in (1, 2):
        p = verify.build_transformation_pair_problem(
            before, after, rows, 10000, observation_snapshot=before, explicit_rows=True)
        result = verify.solve(p, solver, rows, 10000)
        if (result.status == "UNKNOWN" and rows == 2 and wide and "STDDEV_SAMP" in sql
                and "binary64 primitive abstraction" in (result.reason or "")):
            continue
        if result.status != "VERIFIED_BOUNDED":
            raise AssertionError((path, rows, result.to_json()))
    if mutated:
        check_mutation(path, before, wrong, solver)
    return mutated


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", nargs="+", type=Path)
    parser.add_argument("--solver", required=True)
    args = parser.parse_args()
    cases = ((path / f"GeneratedMixed-{i:02}.sql", sql, args.solver)
             for path in args.captures for i, sql in enumerate(mixed_moment_examples(), 1))
    with ProcessPoolExecutor(12) as pool:
        results = Counter(pool.map(check, cases))
    print(sum(results.values()), "pairs checked,", results[True], "presence mutations distinguished")
