"""An empty rank self-join needs a bound on peers in the same partition."""

from dataclasses import replace
from itertools import product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn,
    Snapshot, SortOrder, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_empty import total_empty_results
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, replay_transformation_input, solve,
)
from .test_join import SOLVER


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
_DATA = {"X": [{"n": 1}, {"n": 2}], "Y": [{"n": 1}, {"n": 2}]}


def _col(name):
    return Expr("column", column=name)


def _plans(*, rank="window_rank", split=False, tail=True, partition=False,
           offsets=(1, -1), reverse=False, outer=False, fanout=True):
    """Two order values, each optionally copied to other rows or partitions."""
    tables = tuple(Table(t, (Column("n", "Int64", False),), ()) for t in ("X", "Y"))
    nodes = [Scan("points", "X", (ScanColumn("n", "x"),), None, None)]
    if fanout:
        table = "X" if split else "Y"
        nodes.append(Scan("copies", table, (ScanColumn("n", "y"),), None, None))
        nodes.append(Join("product", "points", "copies", "cross", (), _TRUE))
    if partition:
        # Partition 1 has ranks 1 and 2. Partition 2 has 1, 1, 3 and 3.
        nodes.append(Scan("teams", "Y", (ScanColumn("n", "team"),), None, None))
        nodes.append(Join("teams_join", "product", "teams", "inner", (), Expr("gte", (_col("team"), _col("y")))))
    keys = ("team",) if partition else ()
    order = ("x", "y") if split else ("x",)
    call = Expr(rank, result_type="Uint64", nullable=False, window_name="w", execution_order=0,
                partition_by=keys, order_by=tuple(SortOrder(k, True, True) for k in order),
                window_frame="rows_unbounded_preceding_current_row")
    fields = ("x", "y", *keys) if fanout else ("x",)
    copies = tuple(Projection(k, _col(k)) for k in fields)
    nodes.append(Project("ranked", nodes[-1].id, (*copies, Projection("r", call)), False, logical_window=True))
    for label, amount in zip(("prior", "next"), offsets):
        literal = Expr("literal", result_type="Int32", value=abs(amount), nullable=False)
        distance = Expr("wrap_integral", (literal,), result_type="Uint64", nullable=False)
        value = Expr("add" if amount >= 0 else "sub", (_col("r"), distance), result_type="Uint64", nullable=False)
        fields = tuple(Projection(label + k, _col(k)) for k in keys)
        nodes.append(Project(label, "ranked", (*fields, Projection(label + "r", value)), False))

    def link(name, root, label, match_partition, kind):
        keys = [JoinKey("r", label + "r")]
        if partition and match_partition:
            keys.append(JoinKey("team", label + "team"))
        if reverse:
            root, label = label, root
            keys = [JoinKey(k.right, k.left) for k in keys]
        return Join(name, root, label, kind, tuple(keys), _TRUE)

    nodes.append(link("pair", "ranked", "prior", True, "inner"))
    nodes.append(link("triple", "pair", "next", tail, "left" if outer else "inner"))
    a = Snapshot(tables, Plan(tuple(nodes), nodes[-1].id, ("r",), ()))
    empty = Filter("none", nodes[-1].id, replace(_TRUE, value=False))
    b = replace(a, plan=replace(a.plan, nodes=(*nodes, empty), root=empty.id))
    return a, b


class RankCardinalityTest(unittest.TestCase):
    def assert_empty(self, bound, expected, **options):
        pair = _plans(**options)
        roots = tuple(ValidatedPlan(s) for s in pair)
        check = total_empty_results(roots, bound)
        self.assertEqual(check is not None, expected)
        if expected:
            self.assertEqual(check.rule, "total_empty_results")
            self.assertEqual([dict(s.facts)["side"] for s in check.children], ["before", "after"])
            reason, = check.children[0].children
            self.assertEqual(reason.rule, "insufficient_rank_peers")
            self.assertEqual(dict(reason.facts)["required_ranks"], 3)
            self.assertEqual(dict(reason.facts)["maximum_peer_groups"], 2)
        return pair

    def test_only_the_order_tuple_needs_to_fit_the_row_cap(self):
        for rank, reverse in product(("window_rank", "window_dense_rank"), (False, True)):
            with self.subTest(rank=rank, reverse=reverse):
                a, b = self.assert_empty(2, True, rank=rank, reverse=reverse)
                self.assert_empty(TableRowBounds(5, {"X": 2}), True, rank=rank, reverse=reverse)
                if SOLVER:
                    problem = build_logical_kernel_problem_for_tests(a, b, 2, 5000)
                    self.assertIsNone(problem.proof_method)
                    self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
        self.assert_empty(2, True, partition=True)
        self.assert_empty(3, False)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_explicit_rows_refute_weaker_checks(self):
        # A rank gap of two needs only two ordered values. Joining two
        # aliases of X can produce four ordered pairs from two X rows.
        for change in (dict(offsets=(-2, -2)), dict(split=True), dict(outer=True, offsets=(2, -1)),
                       dict(partition=True, tail=False), dict(rank="window_row_number")):
            with self.subTest(**change):
                a, b = self.assert_empty(2, False, **change)
                result = replay_transformation_input(a, b, 2, SOLVER, _DATA, observation_snapshot=a)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        a, b = self.assert_empty(3, False, fanout=False)
        data = {**_DATA, "X": [*_DATA["X"], {"n": 3}]}
        result = replay_transformation_input(a, b, 3, SOLVER, data, observation_snapshot=a)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
