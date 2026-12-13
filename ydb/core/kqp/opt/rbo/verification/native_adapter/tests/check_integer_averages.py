"""Replay three-row integer AVG checks on the integer-averages Final captures."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations
from pathlib import Path

from native_adapter.cli import load_for_verification
from offline.witness import bind_witness
from rbo_verifier import smt, verify
from rbo_verifier.relation import MismatchBranch
from rbo_verifier.scalar import IntegralAverageCertificate


def examples(kind):
    """One selected group per predicate in tools.regression_inputs."""
    limit = 1 << 53
    yield (limit // 2, limit // 2, 1)
    yield (limit - 2, 2, 1)
    yield (limit, 1, 1)
    if kind == "Int64":
        yield (limit, -1, -1)
        yield (2 - limit, -2, -1)
        yield (-limit, -1, -1)


def check(case):
    path, values, solver = case
    before, after = (load_for_verification(path / f"native-structure-{i}.json", endpoint=True,
                                            explicit_rows=True)[0] for i in (0, 1))
    # Enumerating permutations covers both binary trees for three finite
    # inputs. A difference demonstrates rounding sensitivity, not a bug.
    means = {((float(x) + float(y)) + float(z)) / 3 for x, y, z in permutations(values)}
    unstable = len(means) > 1
    problem = verify.build_problem(before, after, 3, 10000, explicit_rows=True)
    result = verify.solve(problem, solver, 3, 10000)
    if result.status != ("UNKNOWN" if unstable else "VERIFIED_BOUNDED") or problem.proof_method:
        raise AssertionError((path, means, result.to_json()))
    if unstable and "integral AVG may round differently" not in result.reason:
        raise AssertionError((path, result.to_json()))

    def observe(terms):
        def record(scope, node, family):
            for row in family.certain().rows:
                for value in row.values.values():
                    state = value.average_metadata
                    if isinstance(state, IntegralAverageCertificate):
                        terms.append(smt.and_(row.present, smt.eq(state.count, smt.int_value(3))))
        return record

    # Check that all three rows must meet on each side, even when
    # Final routes the inputs to distinct partial aggregation tasks.
    initial, final = [], []
    pinned = verify.build_problem(before, after, 3, 10000, explicit_rows=True,
                                  before_node_observer=observe(initial), after_node_observer=observe(final))
    table, = pinned.witness
    bind_witness(pinned, {table: [dict(id=i, k=1, v=x) for i, x in enumerate(values, 1)]})
    checks = [MismatchBranch("feasible", smt.TRUE)]
    for side, counts in (("before", initial), ("after", final)):
        checks.append(MismatchBranch(side + "_missing", smt.not_(smt.or_(*counts))))
        guards = [b.predicate for b in pinned.soundness_exclusions
                  if b.name.startswith(side + ":integral_avg_count_gt_2:")]
        if not guards:
            raise AssertionError((path, side, "missing AVG exactness obligation"))
        checks.append(MismatchBranch(side + "_excluded", smt.or_(*guards)))
    exclusion = "sat" if unstable else "unsat"
    actual = [v.status for v in verify.query_diagnostic_obligations(pinned, checks, solver, 10000)]
    if actual != ["sat", "unsat", exclusion, "unsat", exclusion]:
        raise AssertionError((path, means, actual))
    return result.status


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    args = parser.parse_args()
    cases = ((args.captures / f"GeneratedAvg{kind}-{2*i+offset:02}.sql", values, args.solver)
             for kind in ("Int64", "Uint64") for i, values in enumerate(examples(kind)) for offset in (1, 2))
    with ProcessPoolExecutor(6) as pool:
        print(dict(Counter(pool.map(check, cases))))
