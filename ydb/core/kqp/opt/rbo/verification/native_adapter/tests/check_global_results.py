"""Replay global, filtered or distinct scalars and challenge the scalar demand proof.

Pass one or more prefix capture directories containing the generated SQL cases.
The expected demand follows from the SQL, independently of the lowered plan shape.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from itertools import combinations, product
from pathlib import Path

from native_adapter.cli import load_for_verification
from native_adapter.scalar_timing import verify_timing
from rbo_verifier import verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.global_scalar import global_use
from rbo_verifier.ir import Aggregate, Expr, Project, Projection
from tools.regression_inputs import filtered_scalar_cases, global_scalar_examples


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


def passes(gate, row):
    key, x = row["id"], row["x"]
    return {
        "": True,
        "id != 7l": key != 7,
        "id != 7l AND id != 8l": key not in (7, 8),
        "id > 0l": key > 0,
        "x > 0l": x is not None and x > 0,
        "x IS NOT NULL": x is not None,
        "x IS NULL": x is None,
        "x != 7l": x is not None and x != 7,
        "x != 7l OR x IS NULL": x != 7,
    }[gate]


def reads(spec, row):
    # Returned scalars are required on surviving rows. A comparison
    # against NULL can skip reading its other operand.
    return passes(spec.probe_filter, row) if spec.probe_filter else row["x"] is not None


def unread(spec, distinct, rows):
    values = [row[spec.field] for row in rows if passes(spec.lookup_filter, row)]
    return len(set(values) if distinct else values) > 1 and not any(reads(spec, row) for row in rows)


def can_miss(spec, distinct):
    # Representatives of every predicate region, including two distinct
    # values in each nonsingleton region. The primary key cannot repeat.
    values = (-1, 0, 1, 2, 7, 8)
    candidates = [dict(id=i, x=x) for i, x in product(values, (None, *values))]
    return any(a["id"] != b["id"] and unread(spec, distinct, (a, b)) for a, b in combinations(candidates, 2))


def remove_distinct(snapshot):
    use = global_use(snapshot, ValidatedPlan(snapshot).schemas)
    unique, = (n for n in use.lookup.plan.nodes if isinstance(n, Aggregate) and n.distinct_all)
    copies = tuple(Projection(t.output, Expr("column", column=t.input)) for t in unique.aggregates)
    changed = Project(unique.id, unique.input, copies, False)
    nodes = tuple(changed if n.id == unique.id else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))


def check_filtered(case):
    directory, spec, solver, distinct = case
    raw, checked = (load_for_verification(directory / f"native-structure-{i}.json", explicit_rows=True)[0]
                    for i in (0, 1))
    expected = "UNKNOWN" if can_miss(spec, distinct) else "VERIFIED_BOUNDED"
    for left, right in ((raw, checked), (checked, raw)):
        for bound, explicit in ((2, True), (3, True), (10**18, False)):
            p = verify.build_transformation_pair_problem(
                left, right, bound, 10000, observation_snapshot=raw, explicit_rows=explicit)
            result = verify.solve(p, solver, bound, 10000)
            singleton = distinct and spec.lookup_filter == "x IS NULL"
            if result.status != expected or p.solver_row_bound != (None if explicit or singleton else 2):
                raise AssertionError((directory, left is raw, bound, p.solver_row_bound, result.to_json()))
            if not explicit and expected == "UNKNOWN":
                query, = verify.query_diagnostic_obligations(
                    p, [p.soundness_exclusion], solver, 10000, include_inputs=True)
                if query.status != "sat":
                    raise AssertionError((directory, query.status))
                rows, = verify.decode_model_inputs(p, query.values)["witness"].values()
                if not unread(spec, distinct, rows):
                    raise AssertionError((directory, rows))

    # A repeated non-key value, even NULL, can distinguish counting
    # source rows from counting distinct values. Require an actual read.
    mutate = distinct and spec.field == "x" and spec.lookup_filter != "x IS NULL"
    if mutate:
        wrong = remove_distinct(checked)
        for left, right, side in ((raw, wrong, "after"), (wrong, raw, "before")):
            for explicit in (False, True):
                p = verify.build_transformation_pair_problem(
                    left, right, 2, 10000, observation_snapshot=raw, explicit_rows=explicit)
                result = verify.solve(p, solver, 2, 10000)
                if result.status != "COUNTEREXAMPLE" or result.witness_error_side != side:
                    raise AssertionError((directory, explicit, side, result.to_json()))
                rows, = result.witness.values()
                values = [r["x"] for r in rows if passes(spec.lookup_filter, r)]
                if len(values) != 2 or values[0] != values[1] or not any(reads(spec, r) for r in rows):
                    raise AssertionError((directory, rows))
    return expected, mutate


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
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--filtered", action="store_true", help="replay the filtered-scalars suite")
    group.add_argument("--distinct", action="store_true", help="replay the distinct-scalars suite")
    args = parser.parse_args()
    if args.filtered or args.distinct:
        run_case = check_filtered
        cases = ((path / f"GeneratedFiltered-{i:02}.sql", spec, args.solver, args.distinct)
                 for path in args.captures for i, spec in enumerate(filtered_scalar_cases(distinct=args.distinct), 1))
    else:
        run_case = check
        cases = ((path / f"GeneratedGlobal-{i:02}.sql", sql, args.solver)
                 for path in args.captures for i, sql in enumerate(global_scalar_examples(), 1))
    with ProcessPoolExecutor(12) as pool:
        outcomes = list(pool.map(run_case, cases))
    print(Counter(status for status, _ in outcomes))
    print(sum(changed for _, changed in outcomes), "mutations distinguished in both directions and modes")
