"""Replay Decimal SUM or AVG captures and check changed filters with exact arithmetic."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

from native_adapter.cli import load_for_verification
from rbo_verifier import verify
from rbo_verifier.ir import Filter
from tools.regression_inputs import decimal_boundary_examples


INF = 10**35
NAN = INF + 1


def add(a, b, precision):
    if NAN in (a, b) or {a, b} == {INF, -INF}:
        return NAN
    for special in (INF, -INF):
        if special in (a, b):
            return special
    total = a + b
    if abs(total) >= 10**precision:
        return INF if total > 0 else -INF
    return total


def evaluate(sql, precision, rows, threshold):
    """All groups have at most two rows, so there is at most one addition."""
    groups = defaultdict(list)
    if "GROUP BY" not in sql:
        groups[None] = []
    for row in rows:
        key, value = row["k"], row["v"]
        if key is None or key <= threshold:
            continue
        group = groups[key if "GROUP BY" in sql else None]
        if value is not None:
            if "ABS(v)" in sql:
                value = abs(value)
            elif "v + v" in sql:
                value = add(value, value, precision)
            group.append(value)
    bag = Counter()
    for key, values in groups.items():
        total = None if not values else values[0] if len(values) == 1 else add(*values, 35)
        if "AVG(" in sql and total is not None and abs(total) < INF:
            total = round(Fraction(total, len(values)))
        bag[key, total] += 2 if "UNION ALL" in sql else 1
    return bag


def tighten(node):
    if not isinstance(node, Filter):
        return node
    field, zero = node.predicate.args
    if node.predicate.kind != "gt" or zero.kind != "literal" or zero.value != 0:
        raise ValueError(f"unexpected filter at {node.id}")
    return replace(node, predicate=replace(node.predicate, args=(field, replace(zero, value=1))))


def check(case):
    path, sql, precision, solver, endpoints = case
    raw, after = (load_for_verification(path / f"native-structure-{i}.json", explicit_rows=True,
                                        endpoint=endpoints)[0]
                  for i in (0, 1))
    # Physical plans push the predicate into a read. Change the explicit
    # Filter in Initial so the same independent SQL oracle applies.
    target = raw if endpoints else after
    changed = replace(target, plan=replace(target.plan, nodes=tuple(map(tighten, target.plan.nodes))))
    controls = ((changed, after),) if endpoints else ((raw, changed), (changed, raw))
    for explicit in (False, True):
        for left, right in ((raw, after), *controls):
            if endpoints:
                problem = verify.build_problem(left, right, 2, 10000, explicit_rows=explicit,
                                               use_physical_congruence=True)
            else:
                problem = verify.build_transformation_pair_problem(
                    left, right, 2, 10000, observation_snapshot=raw, explicit_rows=explicit)
            result = verify.solve(problem, solver, 2, 10000)
            if left is raw and right is after:
                if result.status != "VERIFIED_BOUNDED":
                    raise AssertionError((path, explicit, result.to_json()))
                continue
            if result.status != "COUNTEREXAMPLE" or result.witness_error_side:
                raise AssertionError((path, explicit, result.to_json()))
            rows, = result.witness.values()
            if len(rows) > 2 or evaluate(sql, precision, rows, 0) == evaluate(sql, precision, rows, 1):
                raise AssertionError((path, explicit, rows))
    return path


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", nargs="+", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--function", choices=("SUM", "AVG"), default="SUM")
    parser.add_argument("--endpoints", action="store_true", help="compare Initial with routed Final")
    args = parser.parse_args()
    cases = ((path / f"Generated{args.function.title()}{p}-{i:02}.sql", sql, p, args.solver, args.endpoints)
             for path in args.captures for p in (34, 35)
             for i, sql in enumerate(decimal_boundary_examples(p, args.function), 1))
    with ProcessPoolExecutor(12) as pool:
        count = len(list(pool.map(check, cases)))
    witnesses = (2 if args.endpoints else 4) * count
    print(f"{2 * count} proofs and {witnesses} independently checked counterexamples to changed filters")
