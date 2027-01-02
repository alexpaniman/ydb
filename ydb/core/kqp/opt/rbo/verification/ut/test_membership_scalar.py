"""Logical scalar demand while building a membership relation."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, InSubplan, Join, JoinKey, Limit, Plan, Project, Projection,
    ScalarSubplan, Scan, ScanColumn, Snapshot, SubplanOutput, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.membership_scalar import logical_membership_observation
from .test_join import SOLVER


class MembershipScalarTest(unittest.TestCase):
    def test_logical_membership_requires_the_same_scalar_error_and_success_domains(self):
        def col(name):
            return Expr("column", column=name)

        tables = tuple(Table(t, (Column("k", "Int64", False), Column("v", "Int64", True)), ()) for t in ("A", "B"))
        values = Scan("values", "A", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        probe = Scan("probe", "A", (ScanColumn("k", "pk"), ScanColumn("v", "pv")), None, None)
        outer = Scan("outer", "B", (ScanColumn("k", "lookup"),), None, None)
        use = Filter("equal", probe.id, Expr("eq", (col("pv"), col("scalar"))))
        keep = Filter("keep", outer.id, col("member"))
        scalar = ScalarSubplan("scalar", values.id, SubplanOutput("v", "Int64", True), (use.id,))
        member = InSubplan("member", use.id, SubplanOutput("lookup", "Int64", False),
                           SubplanOutput("pk", "Int64", False), (keep.id,), False)

        def snapshot(nodes, subplans=()):
            return Snapshot(tables, Plan(nodes, nodes[-1].id, ("lookup",), subplans))

        original = snapshot((values, probe, use, outer, keep), (scalar, member))
        count = AggregateTrait("k", "count", "n", "Uint64", False, False, False)
        minimum = AggregateTrait("v", "min", "m", "Int64", True, False, False)
        total = Aggregate("total", values.id, (), (count, minimum), "undefined", False)
        checked = Project("checked", total.id, (Projection("out", col("m"), require_at_most_one="n"),), False)
        alias = Project("copy", checked.id, (Projection("scalar", col("out")),), False)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        cross = Join("cross", probe.id, alias.id, "cross", (), true)
        equal = replace(use, input=cross.id)
        matched = Join("matched", checked.id, probe.id, "inner", (JoinKey("out", "pv"),), true)
        semi = Join("semi", outer.id, equal.id, "left_semi", (JoinKey("lookup", "pk"),), true)
        final = replace(semi, right=matched.id)
        prefix = (values, total, checked, probe, outer)
        inlined = snapshot((*prefix, alias, cross, equal, keep), (member,))
        joined = snapshot((*prefix, alias, cross, equal, semi))
        result = snapshot((*prefix, matched, final))

        def proof(a, b, bound=2**64 - 1):
            lhs, rhs = ValidatedPlan(a), ValidatedPlan(b)
            return logical_membership_observation(lhs, rhs, bound, (a, b))

        for a, b in ((original, inlined), (inlined, joined), (joined, result), (original, result), (result, original)):
            problem = verify.build_transformation_pair_problem(a, b, 10**18, observation_snapshot=original)
            self.assertEqual((problem.proof_method, problem.observation_kind), ("logical_membership_scalar_congruence", "bag"))
            self.assertEqual(verify.solve(problem, SOLVER, 10**18, 2000).status, "VERIFIED_BOUNDED")
        self.assertEqual(proof(original, result), "bag")
        self.assertIsNone(proof(original, result, 2**64))

        def change(plan, node):
            return replace(plan, plan=replace(plan.plan, nodes=tuple(node if n.id == node.id else n for n in plan.plan.nodes)))

        # COUNT(v) can miss two NULLs. A guard over different rows, a dead
        # guarded field, or a different result key cannot establish equality.
        for mutation in (replace(total, aggregates=(replace(count, input="v"), minimum)),
                         replace(values, predicate=Expr("exists", (col("v"),))),
                         replace(final, keys=(JoinKey("lookup", "pv"),))):
            self.assertIsNone(proof(original, change(result, mutation)))
        unchecked = replace(checked, columns=(*checked.columns, Projection("raw", col("m"))))
        bypass = change(change(result, unchecked), replace(matched, keys=(JoinKey("raw", "pv"),)))
        self.assertIsNone(proof(original, bypass))
        for other in (replace(probe, table="B"), replace(probe, predicate=Expr("exists", (col("pv"),)))):
            self.assertIsNone(proof(change(original, other), change(result, other)))
        masked = replace(equal, predicate=Expr("and", (Expr("exists", (col("pv"),)), equal.predicate)))
        self.assertIsNone(proof(inlined, change(joined, masked)))
        zero = Limit("zero", final.id, Expr("literal", result_type="Uint64", nullable=False, value=0), None, "undefined")
        self.assertIsNone(proof(original, snapshot((*result.plan.nodes, zero))))

        # Independently express the failure as a checked two-row prefix.
        # Even with an empty outer table the membership producer can fail.
        guard = replace(zero, input=values.id, count=replace(zero.count, value=2), ensure_at_most_one=True)
        output = replace(checked, columns=(Projection("out", col("m")),))
        reference = snapshot((values, guard, replace(total, input=guard.id), output, probe, outer, matched, final))
        for plan, bound, expected in ((reference, 2, "VERIFIED_BOUNDED"),
                                      (change(result, output), TableRowBounds(2, {"B": 0}), "COUNTEREXAMPLE")):
            raw = verify.build_logical_kernel_problem_for_tests(original, plan, bound, 5000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(verify.solve(raw, SOLVER, bound, 5000).status, expected)
