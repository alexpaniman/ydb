"""Verify the scalar-casts corpus and guard against proofs of two invalid edits."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from functools import partial
from pathlib import Path

from native_adapter.cli import load_for_verification
from rbo_verifier import verify
from rbo_verifier.ir import Expr, Filter, Project, Scan
from tools.regression_inputs import scalar_cast_examples


def null_input(snapshot):
    """Replace nullable operands only in computed output columns."""
    table, = snapshot.tables
    scan, = [node for node in snapshot.plan.nodes if isinstance(node, Scan)]
    optional = {c.name: c.type for c in table.columns if c.nullable}
    inputs = {c.output: optional[c.source] for c in scan.columns if c.source in optional}

    def substitute(expr):
        if expr.kind == "column" and expr.column in inputs:
            return Expr("null", result_type=inputs[expr.column], nullable=True)
        return replace(expr, args=tuple(map(substitute, expr.args)))

    def edit(node):
        if not isinstance(node, Project):
            return node
        columns = tuple(c if c.expression.kind == "column" else replace(c, expression=substitute(c.expression))
                        for c in node.columns)
        return replace(node, columns=columns)

    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(map(edit, snapshot.plan.nodes))))


def check(path, solver):
    before, after = [load_for_verification(path / f"native-structure-{i}.json", allow_native_context=True)[0]
                     for i in range(2)]

    def compare(other, *, equivalent=False):
        structural = verify.build_transformation_pair_problem(
            before, other, 10**18, 10000, observation_snapshot=before, structural_only=True)
        if (structural is not None) != equivalent:
            raise AssertionError((path, "unexpected structural proof outcome", equivalent))
        problem = verify.build_transformation_pair_problem(
            before, other, 2, 10000, observation_snapshot=before, explicit_rows=True)
        return verify.solve(problem, solver, 2, 10000).status

    rejected = Expr("literal", result_type="Bool", value=False, nullable=False)
    nodes = tuple(replace(n, predicate=rejected) if isinstance(n, Filter) else n for n in before.plan.nodes)
    empty = replace(before, plan=replace(before.plan, nodes=nodes))
    changed = null_input(before)
    if compare(after, equivalent=True) != "VERIFIED_BOUNDED":
        raise AssertionError((path, "original rewrite"))
    if compare(empty) != "COUNTEREXAMPLE":
        raise AssertionError((path, "discarded all output"))
    counts = Counter(proved=1, detected_empty=1)
    if changed != before:
        status = compare(changed)
        if status not in {"COUNTEREXAMPLE", "UNKNOWN"}:
            raise AssertionError((path, "replaced input with NULL", status))
        counts["null_input_" + status] += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--workers", type=int, default=12)
    args = parser.parse_args()
    paths = [args.captures / f"GeneratedCast-{i:02}.sql" for i, _ in enumerate(scalar_cast_examples(), 1)]
    with ProcessPoolExecutor(args.workers) as pool:
        totals = sum(pool.map(partial(check, solver=args.solver), paths), Counter())
    if totals["null_input_UNKNOWN"] + totals["null_input_COUNTEREXAMPLE"] != len(paths) // 3:
        raise AssertionError("Expected one nullable projection per conversion")
    print(dict(totals))
