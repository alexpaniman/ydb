"""An ordered pick and all of its uses share one selected occurrence."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, EmptySource, Expr, Join, Limit, Plan, Project, Projection,
    ScalarSubplan, Scan, ScanColumn, Snapshot, Sort, SortOrder, SubplanOutput, Table, UnionAll, UnionInput,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


TABLE = Table("A", tuple(Column(k, "Int32", True) for k in ("x", "y")), ())
READ = Scan("read", "A", tuple(ScanColumn(k, k) for k in ("x", "y")), None, None)
ONE = Expr("literal", result_type="Uint64", nullable=False, value=1)
TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
KEY = SortOrder("x", True, False)


def col(name):
    return Expr("column", column=name)


def scalar(order, *, counted=False, select="y", offset=None, count=1, resort=False):
    unit = EmptySource("unit")
    body = [READ]
    cap = replace(ONE, value=count)
    if counted and order and offset is None:
        body.append(Sort("top", READ.id, order, cap, "undefined"))
    else:
        if order:
            body.append(Sort("sort", READ.id, order, None, "undefined"))
        fields = tuple(Projection(name, col(name)) for name in ("x", "y"))
        body.append(Project("copy", body[-1].id, fields, False))
        body.append(Limit("limit", body[-1].id, cap, offset, "undefined"))
    if resort:
        body.append(Sort("again", body[-1].id, (SortOrder("y", False, False),), None, "undefined"))
    if counted:
        fields = (Projection("v", col(select)), Projection("one", ONE))
        args = Project("args", body[-1].id, fields, False)
        size = AggregateTrait("one", "count", "n", "Uint64", False, False, False)
        minimum = AggregateTrait("v", "min", "m", "Int32", True, False, False)
        group = Aggregate("g", args.id, (), (size, minimum), "undefined", False)
        value = Projection("s", col("m"), require_at_most_one="n")
        checked = Project("guard", group.id, (value,), False)
        source = Join("attach", unit.id, checked.id, "cross", (), TRUE)
        body.extend((args, group, checked, source))
        calls = ()
    else:
        source = unit
        calls = (ScalarSubplan("s", body[-1].id, SubplanOutput(select, "Int32", True), ("use",)),)
    result = Project("use", source.id, (Projection("result", col("s")),), False)
    plan = Plan((unit, *body, result), result.id, ("result",), calls)
    return Snapshot((TABLE,), plan, unordered_result=True)


def repeated(*, sorted_arms, independent):
    left = Limit("left", READ.id, ONE, None, "undefined")
    nodes = [READ, left]
    if independent:
        nodes.extend((replace(READ, id="other"), replace(left, id="right", input="other")))
    arms = [left.id, nodes[-1].id]
    if sorted_arms:
        for i, key in enumerate((KEY, replace(KEY, ascending=False))):
            nodes.append(Sort(f"sort{i}", arms[i], (key,), None, "undefined"))
            arms[i] = nodes[-1].id
    union = UnionAll("union", tuple(UnionInput(a, ("x",)) for a in arms), ("x",), False)
    result = Sort("root", union.id, (KEY,), None, "undefined")
    return Snapshot((TABLE,), Plan((*nodes, union, result), result.id, ("x",), ()))


@unittest.skipUnless(SOLVER, "requires Z3")
class ScalarChoiceTest(unittest.TestCase):
    def compare(self, before, after, *, equal):
        proof = build_transformation_pair_problem(
            before, after, 10**18, observation_snapshot=before, structural_only=True)
        self.assertEqual(proof is not None, equal)
        raw = build_logical_kernel_problem_for_tests(before, after, 2, 5000)
        self.assertEqual(solve(raw, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED" if equal else "COUNTEREXAMPLE")

    def test_single_choice_preserves_hidden_order_and_peers(self):
        before = scalar((KEY,))
        self.compare(before, scalar((KEY,), counted=True), equal=True)
        for other in ((), (replace(KEY, ascending=False),), (replace(KEY, nulls_first=True),),
                      (replace(KEY, column="y"),), (KEY, SortOrder("y", True, False))):
            with self.subTest(order=other):
                self.compare(before, scalar(other, counted=True), equal=False)
        self.compare(before, scalar((KEY,), counted=True, select="x"), equal=False)
        self.compare(before, scalar((KEY,), counted=True, offset=ONE), equal=False)
        self.assertIsNone(build_transformation_pair_problem(
            before, scalar((KEY,), counted=True, count=2), 10**18, observation_snapshot=before, structural_only=True))

    def test_sorting_the_chosen_singleton_cannot_change_the_selection(self):
        for order in ((), (KEY,)):
            self.compare(scalar(order, resort=True), scalar(order, counted=True), equal=True)

    def test_sort_removal_preserves_one_shared_pick_across_union_arms(self):
        before = repeated(sorted_arms=True, independent=False)
        for independent in (False, True):
            self.compare(before, repeated(sorted_arms=False, independent=independent), equal=not independent)
