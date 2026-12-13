"""Replay the three-row deviation proof and both ways to exceed its hypotheses."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations
from math import sqrt
from pathlib import Path

from native_adapter.cli import load_for_verification
from rbo_verifier import average_probe, verify
from rbo_verifier.ir import decode_table_identity
from tools.regression_inputs import repeated_triple_examples


def deviation(order):
    mean, moment = float(order[0]), 0.0
    for n, value in enumerate(order[1:], 2):
        delta = value - mean
        moment += delta * delta * (n - 1) / n
        mean += delta / n
    return sqrt(moment / (len(order) - 1))


def check_arithmetic():
    # There are at most two non-NULL values. A three-element group
    # repeats one of them. Try every pair, permutation and first merge.
    for x in range(1, 101):
        for y in range(1, 101):
            results = set()
            for a, b, c in set(permutations((x, x, y))):
                results.add(deviation((a, b, c)))
                mean = (a + b) / 2
                moment = (a - b) ** 2 / 2 + (mean - c) ** 2 * 2 / 3
                results.add(sqrt(moment / 2))
            if len(results) != 1:
                raise AssertionError((x, y, results))


def check_sample(sample, facts, dims):
    tables = {decode_table_identity(t)["path"]: rows for t, rows in sample["witness"].items()}
    groups = defaultdict(Counter)
    for f in tables["/Root/facts"]:
        for d in tables["/Root/dims"]:
            if (f["d"] == d["id"] and 1 <= f["id"] <= facts and 1 <= d["id"] <= dims
                    and d["k"] is not None and 1 <= d["k"] <= 100):
                groups[f["x"]][d["k"]] += 1
    counts = dict(sample["counts"])
    if sample["group"]["function"] != "stddev_samp" or counts not in groups.values():
        raise AssertionError((sample, groups))
    results = set()
    for order in sample["reductions"]:
        actual = deviation(order["values"])
        if Counter(order["values"]) != counts or actual.hex() != order["result_hex"]:
            raise AssertionError((order, actual))
        results.add(actual)
    if len(results) != 2:
        raise AssertionError(sample)


def check(path, sql, solver):
    before, after = (load_for_verification(path / f"native-structure-{i}.json", explicit_rows=True)[0]
                     for i in (0, 1))
    facts = 4 if "f.id BETWEEN 1l AND 4l" in sql else 3
    dims = 3 if "d.id BETWEEN 1l AND 3l" in sql else 2
    outcomes = Counter()
    for bound in (2, 3, 10**18):
        expected = min(bound, facts) <= 3 and min(bound, dims) <= 2
        for left, right in ((before, after), (after, before)):
            proof = verify.build_transformation_pair_problem(
                left, right, bound, 5000, structural_only=True, observation_snapshot=before)
            if expected != (proof is not None):
                raise AssertionError((path, bound, expected, proof and proof.proof_method))
            if expected:
                outcomes[bound, "proved"] += 1
                continue
            probe = average_probe.prepare(left, right, before, bound, 5000)
            report = average_probe.check(probe, solver, bound, 5000) if probe else None
            if not report or report["status"] != "UNKNOWN" or "witness" in report:
                raise AssertionError((path, bound, report))
            check_sample(report["rounding_example"], facts, dims)
            outcomes[bound, "order-sensitive group"] += 1
    return outcomes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    args = parser.parse_args()
    check_arithmetic()
    with ProcessPoolExecutor(max_workers=12) as pool:
        checks = [pool.submit(check, args.captures / f"GeneratedTriple-{i:02}.sql", sql, args.solver)
                  for i, sql in enumerate(repeated_triple_examples(), 1)]
        print(sum((task.result() for task in checks), Counter()))
