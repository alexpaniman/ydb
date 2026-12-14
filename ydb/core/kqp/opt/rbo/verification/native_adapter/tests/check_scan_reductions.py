"""Check when a logical rewrite preserves the inputs to AVG, STDDEV_SAMP or Decimal SUM and AVG.

Run with python3 -m native_adapter.tests.check_scan_reductions. The independent
reference computes the complete tuple supplied by each surviving scan row.
It checks the hypothesis of the scan proof, without simulating rounding.
"""

from itertools import permutations, product

from rbo_verifier import decimal
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table, VarianceStateType,
)
from rbo_verifier.logical_congruence import _matching_scan_reductions


def positive(value):
    return value is not None and value > 0


def filters(decimal_only):
    """Each sequence of SQL filters comes with a Python row selection test."""
    def above_zero(name, dtype):
        return Expr("gt", (Expr("column", column=name), Expr("literal", result_type=dtype, value=0, nullable=False)))

    key = above_zero("k", "Int32")
    if decimal_only:
        v, w = (Expr("exists", (Expr("column", column=name),)) for name in ("v", "w"))
        yield (), lambda k, a, b: True
        yield (v,), lambda k, a, b: a is not None
        yield (key, v), lambda k, a, b: k > 0 and a is not None
        yield (Expr("and", (v, key)),), lambda k, a, b: a is not None and k > 0
        yield (key, w), lambda k, a, b: k > 0 and b is not None
        yield (Expr("or", (v, w)),), lambda k, a, b: a is not None or b is not None
        return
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


def plan(predicates, first, second, rename, decimal_only, mean):
    dtype = "Decimal(34,2)" if decimal_only else "Int64"
    table = Table("T", (Column("k", "Int32", False), Column("v", dtype, True), Column("w", dtype, True)), ())
    nodes = [Scan("scan", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)]
    for i, predicate in enumerate(predicates):
        nodes.append(Filter(f"select{i}", nodes[-1].id, predicate))
    if rename:
        columns = tuple(Projection(name, Expr("column", column=source))
                        for name, source in (("k", "k"), ("x", first), ("y", second)))
        nodes.append(Project("rename", nodes[-1].id, columns, True))
        first, second = "x", "y"
    if decimal_only:
        traits = (AggregateTrait(first, "sum", "s1", "Decimal(35,2)", True, False, False),
                  AggregateTrait(second, "sum", "s2", "Decimal(35,2)", True, False, False))
        if mean:
            traits = (traits[0], AggregateTrait(second, "avg", "mean", dtype, True, False, False,
                                                AverageStateType("Decimal(35,2)", "Uint64", True)))
    else:
        traits = (
            AggregateTrait(first, "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE),
            AggregateTrait(second, "stddev_samp", "sd", "Double", True, False, False, VarianceStateType("Int64", True)),
        )
    nodes.append(Aggregate("result", nodes[-1].id, ("k",), traits, "undefined", False))
    logical = Plan(tuple(nodes), "result", ("k", traits[0].output, traits[1].output), ())
    return ValidatedPlan(Snapshot((table,), logical, semantic_mode=None if decimal_only else BINARY64_SEMANTIC_MODE))


def check(values, *, decimal_only, mean=False):
    rows = list(product((-1, 0, 1), values, values))
    cases = []
    for i, (predicates, keep) in enumerate(filters(decimal_only)):
        for first, second, rename in product(("v", "w"), ("v", "w"), (False, True)):
            expected = tuple((k, a if first == "v" else b, a if second == "v" else b) if keep(k, a, b) else None
                             for k, a, b in rows)
            cases.append(((i, first, second, rename), plan(predicates, first, second, rename, decimal_only, mean), expected))
    accepted = checked = 0
    for (i, left, a), (j, right, b) in permutations(cases, 2):
        ids = {}
        proof = _matching_scan_reductions(left.snapshot, right.snapshot, (left.schemas, right.schemas),
                                          10**18, lambda key: ids.setdefault(key, len(ids)), decimal_only=decimal_only)
        if proof != (a == b):
            example = next((row for row, x, y in zip(rows, a, b) if x != y), None)
            raise AssertionError((i, j, proof, example))
        accepted += proof
        checked += 1
    print(f"{len(rows)} rows, {len(cases)} plans, {checked} ordered pairs, {accepted} matched, {checked-accepted} declined")


def main():
    check((None, -2**63, -1, 0, 1, 7, 9, 10, 2**53 + 1, 2**63 - 1), decimal_only=False)
    maximum = 10**34 - 1
    for mean in (False, True):
        check((None, -maximum, -1, 0, 1, maximum, -decimal.INF, decimal.INF, decimal.NAN),
              decimal_only=True, mean=mean)


if __name__ == "__main__":
    main()
