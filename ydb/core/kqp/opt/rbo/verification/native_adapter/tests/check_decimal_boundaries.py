"""Replay Decimal SUM or AVG captures and check changed filters with exact arithmetic."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from fractions import Fraction
import json
from pathlib import Path
import subprocess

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


def check_average_limits(binary, path, sql, precision, solver):
    """Replay each reported restriction on the same captured physical endpoint."""
    command = [binary, "--native-endpoint", path / "native-structure-0.json",
               path / "native-structure-1.json", "--solver", solver]

    def run(*options):
        process = subprocess.run([*command, *options], capture_output=True, timeout=60)
        if process.returncode not in (0, 2):
            raise AssertionError((path, options, process.stdout, process.stderr))
        return json.loads(process.stdout or process.stderr)

    # At most this many rows can contribute while every proper subtotal fits.
    limit = (INF - 1) // (10**precision - 1) + 1
    for bound in (2, 3, 11, 12, 10**18):
        result = run(f"--rows={bound}")
        if "ABS(v)" in sql or bound <= limit:
            if result["status"] != "VERIFIED_BOUNDED":
                raise AssertionError((path, bound, result))
            continue
        proofs = result.get("restricted_proofs", {})
        if result["status"] != "UNKNOWN" or set(proofs) != {"decimal_abs_sums", "uniform_rows"}:
            raise AssertionError((path, bound, result))
        if proofs["uniform_rows"]["row_bound"] != limit or proofs["decimal_abs_sums"]["row_bound"] != bound:
            raise AssertionError((path, bound, proofs))
        for proof in proofs.values():
            replay = run(*proof["replay_bounds"])
            if replay["status"] != "VERIFIED_BOUNDED" or replay["row_bound"] != proof["row_bound"]:
                raise AssertionError((path, proof, replay))


def check(case):
    path, sql, precision, solver, endpoints, binary = case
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
    if binary:
        check_average_limits(binary, path, sql, precision, solver)
    return path


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", nargs="+", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--function", choices=("SUM", "AVG"), default="SUM")
    parser.add_argument("--endpoints", action="store_true", help="compare Initial with routed Final")
    parser.add_argument("--replay-avg-limits", type=Path, metavar="BINARY",
                        help="also check large AVG bounds and replay restrictions with kqp_rbo_verify")
    args = parser.parse_args()
    if args.replay_avg_limits and not (args.endpoints and args.function == "AVG"):
        parser.error("--replay-avg-limits requires --endpoints --function AVG")
    cases = ((path / f"Generated{args.function.title()}{p}-{i:02}.sql", sql, p, args.solver,
              args.endpoints, args.replay_avg_limits)
             for path in args.captures for p in (34, 35)
             for i, sql in enumerate(decimal_boundary_examples(p, args.function), 1))
    with ProcessPoolExecutor(12) as pool:
        count = len(list(pool.map(check, cases)))
    witnesses = (2 if args.endpoints else 4) * count
    print(f"{2 * count} proofs and {witnesses} independently checked counterexamples to changed filters")
    if args.replay_avg_limits:
        print(f"Checked five bounds and replayed all reported restrictions on {count} AVG endpoints")
