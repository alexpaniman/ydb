"""Check the per-invocation meaning of GROUP BY and global aggregation."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, LateralApply, Limit, OuterBind, Plan,
    Project, Projection, Scan, ScanColumn, Snapshot, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lateral_expansion import expand_lateral_joins
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


def col(name):
    return Expr("column", column=name)


def number(n):
    return Expr("literal", result_type="Uint64", value=n, nullable=False)


def correlated_count(*, grouped=True, distinct=True, drop_key=False, limit=False):
    """Two left rows can bind the same value of a but still differ on b."""
    tables = tuple(Table(name, tuple(Column(k, "Int64", True) for k in fields), ())
                   for name, fields in (("L", ("a", "b")), ("S", ("x", "y"))))
    nodes = [Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None)
             for t in tables]
    outer = "L"
    if distinct:
        nodes.append(Aggregate("domain", outer, ("a", "b"), (), "undefined", False))
        outer = "domain"
    names = ("a",) if drop_key else ("a", "b")
    nodes.append(Project("params", outer, tuple(Projection(k, col(k)) for k in names), False))
    binding = OuterBind("bound", "S", "a", "Int64", True, "local")
    match = Expr("eq", (col("x"), col("local")), null_safe=True)
    nodes.extend((binding, Filter("match", binding.id, match)))
    if limit:
        nodes.append(Limit("first", "match", number(1), None, "undefined"))
    row = Projection("row", Expr("void", result_type="Void", nullable=False))
    nodes.append(Project("input", nodes[-1].id, (Projection("y", col("y")), row), False))
    count = AggregateTrait("row", "count", "n", "Uint64", False, False, False)
    nodes.append(Aggregate("group", "input", ("y",) if grouped else (), (count,), "undefined", False))
    output = (*names, "n")
    if grouped:
        nodes.append(Filter("having", "group", Expr("gt", (col("n"), number(0)))))
        # Shadow an outer field. The final row must still expose L.a.
        nodes.append(Project("mapped", "having", (
            Projection("a", col("y")), Projection("v", col("y")), Projection("n", col("n")),
        ), False))
        output = (*output, "v")
    nodes.append(LateralApply("lookup", "params", nodes[-1].id, ((binding.id, "a"),)))
    return Snapshot(tables, Plan(tuple(nodes), "lookup", output, ()), unordered_result=True)


def explicit(before, after):
    problem = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
    assert problem.proof_method is None
    return solve(problem, SOLVER, 2, 10000).status


class LateralExpansionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_count_and_having_keep_invocations_separate(self):
        before = correlated_count()
        after = expand_lateral_joins(ValidatedPlan(before)).snapshot
        self.assertIsNot(before, after)
        problem = build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before,
                                                    structural_only=True)
        self.assertEqual(problem.proof_method, "logical_bag_congruence")
        self.assertEqual(explicit(before, after), "VERIFIED_BOUNDED")

        # Change HAVING from COUNT(*) > 0 to COUNT(*) > 1.
        nodes = tuple(replace(n, predicate=Expr("gt", (col("n"), number(1))))
                      if isinstance(n, Filter) and n.predicate.kind == "gt" else n for n in after.plan.nodes)
        wrong = replace(after, plan=replace(after.plan, nodes=nodes))
        self.assertIsNone(build_transformation_pair_problem(before, wrong, 10**18, observation_snapshot=before,
                                                             structural_only=True))
        self.assertEqual(explicit(before, wrong), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_nonunique_invocations_cannot_be_merged(self):
        original = correlated_count()
        expanded = expand_lateral_joins(ValidatedPlan(original)).snapshot
        duplicate = correlated_count(distinct=False)
        # Replacing the DISTINCT domain with an unrestricted read counts
        # input rows from duplicate invocations in the same group.
        nodes = tuple(replace(n, input="L") if n.id == "params" else n
                      for n in expanded.plan.nodes if n.id != "domain")
        wrong = replace(expanded, plan=replace(expanded.plan, nodes=nodes))
        self.assertEqual(explicit(duplicate, wrong), "COUNTEREXAMPLE")
        for before in (duplicate, correlated_count(drop_key=True), correlated_count(limit=True)):
            validated = ValidatedPlan(before)
            self.assertIs(expand_lateral_joins(validated), validated)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_global_void_count_restores_zero_for_empty_invocations(self):
        before = correlated_count(grouped=False, distinct=False)
        after = expand_lateral_joins(ValidatedPlan(before)).snapshot
        self.assertIsNot(before, after)
        self.assertEqual(explicit(before, after), "VERIFIED_BOUNDED")
