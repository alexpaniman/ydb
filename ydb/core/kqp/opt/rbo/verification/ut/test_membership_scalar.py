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


def repeated_membership(first=False, second=False, *, optional=False, separate=False, global_group=False,
                        distinct="", explicit=False, hidden=False):
    """Two membership sets, each using its own occurrence of a scalar lookup."""
    table = Table("A", (Column("k", "Int64", False), Column("v", "Int64", True)), ())
    tables = (table, replace(table, name="B")) if separate else (table,)
    true = Expr("literal", result_type="Bool", nullable=False, value=True)
    nodes = []

    def branch(prefix, source, null_safe):
        read = Scan(prefix + "_values", source, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        nodes.append(read)
        if explicit:
            two = Expr("literal", result_type="Uint64", nullable=False, value=2)
            nodes.append(Limit(prefix + "_limit", read.id, two, None, "undefined", ensure_at_most_one=True))
        count = AggregateTrait("k", "count", "n", "Uint64", False, prefix in distinct, False)
        minimum = AggregateTrait("v", "min", "m", "Int64", True, False, False)
        group = Aggregate(prefix + "_total", nodes[-1].id, (), (count, minimum), "undefined", False)
        output = Projection("out", Expr("column", column="m"), require_at_most_one=None if explicit else "n")
        checked = Project(prefix + "_scalar", group.id, (output,), False)
        probe = Scan(prefix + "_probe", source, (ScanColumn("k", "pk"), ScanColumn("v", "pv")), None, None)
        if hidden and prefix == "y":
            probe = replace(probe, predicate=replace(true, value=False))
        key = JoinKey("out", "pv", equal_nulls=null_safe)
        matched = Join(prefix + "_matched", checked.id, probe.id, "inner", (key,), true)
        outer = Scan(prefix + "_outer", source, (ScanColumn("k", prefix),), None, None)
        semi = Join(prefix, outer.id, matched.id, "left_semi", (JoinKey(prefix, "pk"),), true)
        nodes.extend((group, checked, probe, matched, outer, semi))

    branch("x", "A", first)
    branch("y", "B" if separate else "A", second)
    if global_group:
        count = AggregateTrait("y", "count", "size", "Uint64", False, False, False)
        nodes.append(Aggregate("always", "y", (), (count,), "undefined", False))
    combined = Join("both", "x", nodes[-1].id, "left" if optional else "cross", (), true)
    return Snapshot(tables, Plan((*nodes, combined), combined.id, ("x",), ()))


class MembershipScalarTest(unittest.TestCase):
    def test_count_distinct_needs_an_independent_full_guard_on_the_same_bag(self):
        def proof(a, b):
            return logical_membership_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18, (a, b))

        source = repeated_membership()
        first = repeated_membership(distinct="x")
        self.assertEqual(proof(source, first), "bag")
        self.assertEqual(proof(first, repeated_membership(distinct="y")), "bag")
        both = repeated_membership(distinct="xy")
        self.assertIsNone(proof(source, both))
        self.assertIsNone(proof(repeated_membership(separate=True), repeated_membership(separate=True, distinct="x")))
        self.assertIsNone(proof(repeated_membership(hidden=True), repeated_membership(hidden=True, distinct="x")))
        if SOLVER:
            # Explicit two-row prefixes on the full checks raise the
            # cardinality error even with two equal values. Both distinct
            # guards can instead pass on the same pair of stored rows.
            reference = repeated_membership(explicit=True)
            raw = verify.build_logical_kernel_problem_for_tests(reference, both, 2, 5000)
            self.assertEqual(verify.solve(raw, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    def test_strict_peer_must_be_mandatory_and_read_the_same_lookup(self):
        for options in ({}, dict(optional=True), dict(separate=True), dict(global_group=True), dict(second=True)):
            with self.subTest(**options):
                left, right = (repeated_membership(flag, **options) for flag in (False, True))
                for pair in ((left, right), (right, left)):
                    proof = logical_membership_observation(*map(ValidatedPlan, pair), 10**18, pair)
                    self.assertEqual(proof, None if options else "bag")
                if SOLVER:
                    problem = verify.build_logical_kernel_problem_for_tests(left, right, 1, 5000)
                    self.assertIsNone(problem.proof_method)
                    self.assertEqual(verify.solve(problem, SOLVER, 1, 5000).status,
                                     "COUNTEREXAMPLE" if options else "VERIFIED_BOUNDED")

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

        maximum = replace(total, aggregates=(count, replace(minimum, function="max")))
        self.assertEqual(proof(result, change(result, maximum)), "bag")
        self.assertEqual(proof(original, change(result, maximum)), "bag")
        self.assertIsNone(proof(result, change(result, maximum), 2**64))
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
