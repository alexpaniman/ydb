"""Replay global-scalars or filtered-scalars and challenge the scalar demand proof.

Pass one or more prefix capture directories containing the generated SQL cases.
The expected demand follows from the SQL, independently of the lowered plan shape.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path

from native_adapter.cli import load_for_verification
from native_adapter.scalar_timing import verify_timing
from rbo_verifier import verify
from rbo_verifier.ir import Aggregate
from tools.regression_inputs import filtered_scalar_examples, global_scalar_examples


def deduplicate(snapshot):
    """Keep both the value and the constant COUNT argument, but discard equal rows."""
    plan = snapshot.plan
    group, = (n for n in plan.nodes if isinstance(n, Aggregate))
    keys = tuple(t.input for t in group.aggregates)
    unique = Aggregate("dedup", group.input, keys, (), "undefined", False)
    nodes = list(plan.nodes)
    index = nodes.index(group)
    nodes[index:index + 1] = [unique, replace(group, input=unique.id)]
    return replace(snapshot, plan=replace(plan, nodes=tuple(nodes)))


def check_witness(result, side, sql):
    if result.status != "COUNTEREXAMPLE" or result.witness_error_side != side:
        return False
    lookup, = (rows for table, rows in result.witness.items() if "/Root/rhs;" in table)
    if len(lookup) != 2 or lookup[0]["x"] != lookup[1]["x"]:
        return False
    if "/Root/lhs" in sql:
        probe, = (rows for table, rows in result.witness.items() if "/Root/lhs;" in table)
        if not probe:
            return False
    else:
        probe = lookup
    return "WHERE x " not in sql or any(row["x"] is not None for row in probe)


def check_filtered(case):
    directory, sql, solver = case
    raw, checked = (load_for_verification(directory / f"native-structure-{i}.json", explicit_rows=True)[0]
                    for i in (0, 1))
    # A probe may skip at most one key. For nullable comparisons, a
    # lookup filter on x can guarantee a present operand on the same row.
    if " AS v " in sql:
        required = "WHERE id != 7l" in sql and "AND" not in sql
    else:
        required = "WHERE x IS NOT NULL" in sql or "WHERE x > 0l" in sql
    expected = "VERIFIED_BOUNDED" if required else "UNKNOWN"
    for left, right in ((raw, checked), (checked, raw)):
        for bound, explicit in ((2, True), (3, True), (10**18, False)):
            p = verify.build_transformation_pair_problem(
                left, right, bound, 10000, observation_snapshot=raw, explicit_rows=explicit)
            result = verify.solve(p, solver, bound, 10000)
            if result.status != expected or p.solver_row_bound != (None if explicit else 2):
                raise AssertionError((directory, left is raw, bound, p.solver_row_bound, result.to_json()))
    return expected


def check(case):
    directory, sql, solver = case
    raw, checked = (load_for_verification(directory / f"native-structure-{i}.json", explicit_rows=True)[0]
                    for i in (0, 1))

    def compare(left, right, bound, explicit):
        problem = verify.build_transformation_pair_problem(
            left, right, bound, 10000, observation_snapshot=raw, explicit_rows=explicit,
            structural_only=bound > 2)
        if problem is None:
            return None
        return verify.solve(problem, solver, bound, 10000)

    # A lookup with more than one row guarantees an outer row for the
    # self scan. That row could still have NULL as its comparison operand.
    independent = "/Root/lhs" in sql
    required = not independent and "WHERE x " not in sql
    expected = "VERIFIED_BOUNDED" if required else "UNKNOWN"
    for explicit in (False, True):
        result = compare(raw, checked, 2, explicit)
        if result.status != expected:
            raise AssertionError((directory, explicit, result.to_json()))
    large = compare(raw, checked, 10**18, False)
    if (large is not None) != required or (large is not None and large.status != expected):
        raise AssertionError((directory, "structural proof", large))

    for timing in ("producer", "consumer"):
        result = verify_timing(raw, checked, raw, 2, solver, 10000, 10000, timing)
        differs = independent and timing == "producer"
        if result["status"] != ("COUNTEREXAMPLE_CONDITIONAL" if differs else "VERIFIED_BOUNDED_CONDITIONAL"):
            raise AssertionError((directory, timing, result))
        if differs:
            for name, count in (("lhs", 0), ("rhs", 2)):
                table, = (data for key, data in result["witness"].items() if f"/Root/{name};" in key)
                if len(table) != count:
                    raise AssertionError((directory, timing, result))

    mutation = "(SELECT x FROM" in sql
    if mutation:
        wrong = deduplicate(checked)
        for left, right, side in ((checked, wrong, "before"), (wrong, checked, "after")):
            for explicit in (False, True):
                result = compare(left, right, 2, explicit)
                if not check_witness(result, side, sql):
                    raise AssertionError((directory, explicit, side, result.to_json()))
    return expected, mutation


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", nargs="+", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--filtered", action="store_true", help="replay the filtered-scalars suite")
    args = parser.parse_args()
    if args.filtered:
        cases = ((path / f"GeneratedFiltered-{i:02}.sql", sql, args.solver)
                 for path in args.captures for i, sql in enumerate(filtered_scalar_examples(), 1))
        with ProcessPoolExecutor(12) as pool:
            print(Counter(pool.map(check_filtered, cases)))
        raise SystemExit(0)
    cases = ((path / f"GeneratedGlobal-{i:02}.sql", sql, args.solver)
             for path in args.captures for i, sql in enumerate(global_scalar_examples(), 1))
    with ProcessPoolExecutor(12) as pool:
        outcomes = list(pool.map(check, cases))
    print(Counter(status for status, _ in outcomes))
    print(sum(changed for _, changed in outcomes), "mutations distinguished in both directions and modes")
