"""Cross-check FULL JOIN pair reattachment against explicit row semantics."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.full_join import restore_full_join
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def column(name):
    return Expr("column", column=name)


def constant_keys(value, x, y):
    a, b = (Scan(t, t, (ScanColumn("id", t),), None, None) for t in ("a", "b"))
    tables = tuple(Table(t, (Column("id", "Int64", False),), ()) for t in ("a", "b"))
    join = Join("full", a.id, b.id, "full", (), replace(TRUE, value=value))
    before = Plan((a, b, join), join.id, ("a", "b"), ())

    def keyed(scan, name, key, kind):
        expr = Expr("literal", result_type=kind, nullable=False, value=key)
        fields = (Projection(scan.id, column(scan.id)), Projection(name, expr))
        return Project(name, scan.id, fields, False)

    left, right = keyed(a, "x", x, "Int64"), keyed(b, "y", y, "Uint64")
    on = replace(join, left=left.id, right=right.id, keys=(JoinKey("x", "y"),), predicate=TRUE)
    after = replace(before, nodes=(a, b, left, right, on))
    return tuple(Snapshot(tables, plan, unordered_result=True) for plan in (before, after))


def pair(*, key=("id",), nullable=False, equal_nulls=False, substitute_default=False):
    """Match A and B on k, then find the participants again by id."""
    fields = (Column("id", "Int64", nullable), Column("k", "Int64", True))
    tables = tuple(Table(t, fields, (UniqueKey(key, False),)) for t in ("a", "b"))

    def scan(name, table):
        return Scan(name, table, tuple(ScanColumn(c.name, name + c.name) for c in fields), None, None)

    def positive(k, default):
        number = Expr("literal", result_type="Int64", nullable=False, value=default)
        value = Expr("if_present", (column(k), Expr("bound", depth=0), number), result_type="Int64", nullable=False)
        return Expr("gt", (value, replace(number, value=0)))

    a, b = scan("a", "a"), scan("b", "b")
    left, right = scan("x", "a"), scan("y", "b")
    output = ("aid", "bid")
    join = Join("full", a.id, b.id, "full", (JoinKey("ak", "bk", equal_nulls),), positive("bk", 1))
    original = Snapshot(tables, Plan((a, b, join), join.id, output, ()), unordered_result=True)

    select = Filter("selected", right.id, positive("yk", -1 if substitute_default else 1))
    matches = Join("pairs", left.id, select.id, "inner", (JoinKey("xk", "yk", equal_nulls),), TRUE)
    attach = Join("attach", a.id, matches.id, "left", (JoinKey("aid", "xid"),), TRUE)
    restore = Join("full", attach.id, b.id, "full", (JoinKey("yid", "bid"),), TRUE)
    nodes = (a, b, left, right, select, matches, attach, restore)
    return original, replace(original, plan=Plan(nodes, restore.id, output, ()))


class FullJoinTest(unittest.TestCase):
    def check(self, before, after, expected):
        for left, right in ((before, after), (after, before)):
            proof = build_transformation_pair_problem(
                left, right, 10**18, observation_snapshot=before, structural_only=True,
            )
            if expected == "VERIFIED_BOUNDED":
                self.assertEqual(proof.proof_method, "logical_bag_congruence")
            else:
                self.assertIsNone(proof)
        problem = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
        self.assertIsNone(problem.proof_method)
        self.assertEqual(solve(problem, SOLVER, 2, 10000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_constant_keys_preserve_padded_rows_including_empty_inputs(self):
        for value in (True, False):
            for x, y in ((0, 0), (0, 1), (-1, 2**64 - 1)):
                with self.subTest(value=value, x=x, y=y):
                    self.check(*constant_keys(value, x, y),
                               "VERIFIED_BOUNDED" if value == (x == y) else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_matched_pairs_can_use_equality_facts(self):
        self.check(*pair(), "VERIFIED_BOUNDED")
        self.check(*pair(substitute_default=True), "VERIFIED_BOUNDED")
        self.check(*pair(equal_nulls=True, substitute_default=True), "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_every_pair_must_reattach_to_exactly_its_own_rows(self):
        # A partial key duplicates matches. A nullable id can lose a match.
        for options in (dict(key=("id", "k")), dict(nullable=True)):
            with self.subTest(**options):
                before, after = pair(**options)
                self.assertIsNone(restore_full_join(ValidatedPlan(after)))
                self.check(before, after, "COUNTEREXAMPLE")

        before, after = pair()
        nodes = after.plan.nodes
        for wrong in (replace(nodes[-1], keys=(JoinKey("xid", "bid"),)),
                      replace(nodes[-1], predicate=replace(TRUE, value=False))):
            candidate = replace(after, plan=replace(after.plan, nodes=(*nodes[:-1], wrong)))
            self.assertIsNone(restore_full_join(ValidatedPlan(candidate)))
            self.check(before, candidate, "COUNTEREXAMPLE")

    def test_a_consumer_can_still_observe_the_matching_pair(self):
        _, after = pair()
        visible = Project("result", after.plan.root, (Projection("aid", column("xid")),), False)
        plan = replace(after.plan, nodes=(*after.plan.nodes, visible), root=visible.id, output=("aid",))
        self.assertIsNone(restore_full_join(ValidatedPlan(replace(after, plan=plan))))
