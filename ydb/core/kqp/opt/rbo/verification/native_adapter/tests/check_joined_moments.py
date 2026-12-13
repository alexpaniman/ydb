"""Check joined-moments proofs and replay changed COUNT arguments and NULL tests."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path

from native_adapter.cli import load_for_verification
from native_adapter.tests.check_mixed_moments import check_witness, reverse_presence
from offline.witness import bind_witness
from rbo_verifier import smt, verify
from rbo_verifier.ir import Aggregate
from rbo_verifier.relation import MismatchBranch
from tools.regression_inputs import joined_moment_examples


def change_count(snapshot):
    """The group key is present after the join. The original COUNT input can be NULL."""
    group, = (n for n in snapshot.plan.nodes if isinstance(n, Aggregate))
    key, = group.keys
    changed = replace(group, aggregates=tuple(replace(t, input=key) if t.function == "count" else t
                                              for t in group.aggregates))
    if changed == group:
        raise AssertionError(group)
    nodes = tuple(changed if n is group else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))


def explicit_pair(before, after, solver, value, *, mismatch):
    """Two fact rows and two dimension rows give four copies in the group."""
    p = verify.build_transformation_pair_problem(before, after, 2, 10000,
                                                  observation_snapshot=before, explicit_rows=True)
    inputs = {table: [dict(id=i, d=1, x=None, v=value) if "/Root/facts;" in table else dict(id=i, k=1)
                      for i in (1, 2)] for table in p.witness}
    bind_witness(p, inputs)
    # A disabled schedule is no evidence that the two plans can agree.
    # Ask for an actual shared outcome when testing a deliberate change.
    opposite = p.disjointness_blocker if mismatch else p.semantic_mismatch.predicate
    if opposite is None:
        raise AssertionError("missing outcome comparison")
    checks = [MismatchBranch("feasible", smt.TRUE), MismatchBranch("opposite", opposite)]
    if p.soundness_exclusion is not None:
        checks.append(p.soundness_exclusion)
    actual = [r.status for r in verify.query_diagnostic_obligations(p, checks, solver, 10000)]
    if actual != ["sat"] + ["unsat"] * (len(checks) - 1):
        raise AssertionError((inputs, mismatch, actual))


def check(case):
    path, sql, solver = case
    before, after = (load_for_verification(path / f"native-structure-{i}.json", explicit_rows=True)[0]
                     for i in (0, 1))
    numeric = "SELECT k, n, m FROM" in sql
    presence = "m IS" in sql
    changed = change_count(after)
    opposite = reverse_presence(after)
    if (after != opposite) != presence:
        raise AssertionError((path, "unexpected presence test"))
    mutations = (changed, opposite) if presence else (changed,)
    for rows in (2, 2**32 - 1, 2**32, 10**18):
        # All rows can have key 1. Exactly 2**32 rows on each side
        # can make the AVG denominator zero with every input present.
        wraps = rows * rows >= 2**64
        expected = not numeric and not (presence and wraps and "AVG(" in sql)
        for other in (after, *mutations):
            for left, right in ((before, other), (other, before)):
                proof = verify.build_transformation_pair_problem(
                    left, right, rows, observation_snapshot=before, structural_only=True)
                if (proof is not None) != (other is after and expected):
                    raise AssertionError((path, rows, left is before, other is after, expected))
    for wrong in mutations:
        for left, right in ((before, wrong), (wrong, before)):
            check_witness(path, left, right, before, solver, 1)
    if not numeric:
        for value in (None, 3):
            explicit_pair(before, after, solver, value, mismatch=False)
            # COUNT(x) = 0 whereas COUNT(k) = 4. A filter may discard that group.
            discarded = ("WHERE m IS NULL" in sql and value is not None
                         or "WHERE m IS NOT NULL" in sql and value is None)
            explicit_pair(before, changed, solver, value, mismatch=not discarded)
            if presence:
                explicit_pair(before, opposite, solver, value, mismatch=True)
    return len(mutations)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    args = parser.parse_args()
    cases = ((args.captures / f"GeneratedMany-{i:02}.sql", sql, args.solver)
             for i, sql in enumerate(joined_moment_examples(), 1))
    with ProcessPoolExecutor(12) as pool:
        outcomes = Counter(pool.map(check, cases))
    print(sum(outcomes.values()), "pairs checked,", sum(n * k for n, k in outcomes.items()), "mutations distinguished")
