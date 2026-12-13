"""Check when a logical rewrite preserves every input to AVG and STDDEV_SAMP.

Run with python3 -m native_adapter.tests.check_scan_reductions. The independent
reference computes the complete tuple supplied by each surviving scan row.
It checks the hypothesis of the scan proof, without simulating rounding.
"""

from itertools import permutations, product

from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table, VarianceStateType,
)
from rbo_verifier.logical_congruence import _matching_scan_reductions


def positive(value):
    return value is not None and value > 0


def filters():
    """Each sequence of SQL filters comes with a Python row selection test."""
    def above_zero(name, dtype):
        return Expr("gt", (Expr("column", column=name), Expr("literal", result_type=dtype, value=0, nullable=False)))

    key = above_zero("k", "Int32")
    v, w = (above_zero(name, "Int64") for name in ("v", "w"))
    same = Expr("eq", (Expr("column", column="v"), Expr("column", column="w")))
    yield (key, v), lambda k, a, b: k > 0 and positive(a)
    yield (Expr("and", (v, key)),), lambda k, a, b: positive(a) and k > 0
    yield (key, v, key), lambda k, a, b: k > 0 and positive(a)
    yield (key, w), lambda k, a, b: k > 0 and positive(b)
    yield (Expr("or", (v, w)),), lambda k, a, b: positive(a) or positive(b)
    yield (Expr("or", (w, v)),), lambda k, a, b: positive(b) or positive(a)
    yield (Expr("and", (key, Expr("or", (v, w)))),), lambda k, a, b: k > 0 and (positive(a) or positive(b))
    distributed = Expr("or", (Expr("and", (key, v)), Expr("and", (key, w))))
    yield (distributed,), lambda k, a, b: (k > 0 and positive(a)) or (k > 0 and positive(b))
    yield (same,), lambda k, a, b: a is not None and a == b
    yield (same, v), lambda k, a, b: positive(a) and a == b
    yield (w, same), lambda k, a, b: positive(b) and a == b
    yield (), lambda k, a, b: True


def plan(predicates, mean, deviation, rename):
    table = Table("T", (Column("k", "Int32", False), Column("v", "Int64", True), Column("w", "Int64", True)), ())
    nodes = [Scan("scan", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)]
    for i, predicate in enumerate(predicates):
        nodes.append(Filter(f"select{i}", nodes[-1].id, predicate))
    if rename:
        columns = tuple(Projection(name, Expr("column", column=source))
                        for name, source in (("k", "k"), ("x", mean), ("y", deviation)))
        nodes.append(Project("rename", nodes[-1].id, columns, True))
        mean, deviation = "x", "y"
    traits = (
        AggregateTrait(mean, "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE),
        AggregateTrait(deviation, "stddev_samp", "sd", "Double", True, False, False, VarianceStateType("Int64", True)),
    )
    nodes.append(Aggregate("result", nodes[-1].id, ("k",), traits, "undefined", False))
    logical = Plan(tuple(nodes), "result", ("k", "mean", "sd"), ())
    return ValidatedPlan(Snapshot((table,), logical, semantic_mode=BINARY64_SEMANTIC_MODE))


def main():
    values = (None, -2**63, -1, 0, 1, 7, 9, 10, 2**53 + 1, 2**63 - 1)
    rows = list(product((-1, 0, 1), values, values))
    cases = []
    for i, (predicates, keep) in enumerate(filters()):
        for mean, deviation, rename in product(("v", "w"), ("v", "w"), (False, True)):
            expected = tuple((k, a if mean == "v" else b, a if deviation == "v" else b) if keep(k, a, b) else None
                             for k, a, b in rows)
            cases.append(((i, mean, deviation, rename), plan(predicates, mean, deviation, rename), expected))
    accepted = checked = 0
    for (i, left, a), (j, right, b) in permutations(cases, 2):
        ids = {}
        proof = _matching_scan_reductions(left.snapshot, right.snapshot, (left.schemas, right.schemas),
                                          10**18, lambda key: ids.setdefault(key, len(ids)))
        if proof != (a == b):
            example = next((row for row, x, y in zip(rows, a, b) if x != y), None)
            raise AssertionError((i, j, proof, example))
        accepted += proof
        checked += 1
    print(f"{len(rows)} rows, {len(cases)} plans, {checked} ordered pairs, {accepted} matched, {checked-accepted} declined")


if __name__ == "__main__":
    main()
