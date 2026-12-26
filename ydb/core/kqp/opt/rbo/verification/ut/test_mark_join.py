"""Cross-check DQ mark joins with independent SQL three-valued examples."""

from dataclasses import replace
from itertools import product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, JoinKey, MarkJoin, Plan, Scan, ScanColumn, Snapshot, SnapshotError, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Relation, Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value

from .test_join import SOLVER, _evaluator


def snapshot(*, equal_nulls=False, fields="xy"):
    names = "gxy"
    tables = tuple(Table(t, tuple(Column(k, "Int64", True) for k in names), ()) for t in "LR")
    scans = tuple(Scan(t, t, tuple(ScanColumn(k, t + k) for k in names), None, None) for t in "LR")
    join = MarkJoin("join", "L", "R", (JoinKey("Lg", "Rg", equal_nulls),),
                    tuple(JoinKey("L" + k, "R" + k) for k in fields), "hit")
    return Snapshot(tables, Plan((*scans, join), "join", ("Lg", "Lx", "Ly", "hit"), ()))


def relation(side, rows):
    columns = tuple(Column(side + name, "Int64", True) for name in "gxy")
    result = []
    for row in rows:
        values = {column.name: Value("Int64", smt.bool_value(number is None), smt.int_value(number or 0))
                  for column, number in zip(columns, row or (None,) * 3)}
        result.append(Row(smt.bool_value(row is not None), values))
    return Relation(columns, tuple(result))


def sql_in(probe, candidates):
    unknown = False
    for candidate in candidates:
        pairs = tuple(zip(probe, candidate))
        if any(a != b for a, b in pairs if a is not None and b is not None):
            continue
        if not any(a is None or b is None for a, b in pairs):
            return True
        unknown = True
    return None if unknown else False


class MarkJoinTest(unittest.TestCase):
    def test_row_equality_and_null_precedence(self):
        _, _, evaluator, node = _evaluator(snapshot())
        pairs = tuple(product((None, 0, 1), repeat=2))
        left = relation("L", [(0, *pair) for pair in pairs] * 2 + [None])
        for a, b in product((None, *pairs), repeat=2):
            candidates = [p for p in (a, b) if p]
            # A different group supplies neither a match nor UNKNOWN.
            right = relation("R", [(0, *p) if p else None for p in (a, b)] + [(1, None, None), (1, 0, 0)])
            result = evaluator._mark_join(node, left, right)
            actual = []
            for row in result.rows:
                if row.present == smt.FALSE:
                    continue
                self.assertEqual(row.present, smt.TRUE)
                mark = row.values["hit"]
                self.assertIn(mark.is_null, (smt.TRUE, smt.FALSE))
                if mark.is_null == smt.FALSE:
                    self.assertIn(mark.value, (smt.TRUE, smt.FALSE))
                actual.append(None if mark.is_null == smt.TRUE else mark.value == smt.TRUE)
            self.assertEqual(actual, [sql_in(p, candidates) for p in pairs] * 2, (a, b))

    def test_exists_only_tests_eligible_rows(self):
        left = relation("L", [(None, 1, None), (0, None, None), (1, 2, 1)])
        for null_safe in (False, True):
            _, _, evaluator, node = _evaluator(snapshot(equal_nulls=null_safe, fields=""))
            for right, expected in (([], [False] * 3), ([(None, None, None), (0, 1, 2)], [null_safe, True, False])):
                result = evaluator._mark_join(node, left, relation("R", right))
                self.assertEqual([r.values["hit"] for r in result.rows],
                                 [Value("Bool", smt.FALSE, smt.bool_value(v)) for v in expected])

    def test_requires_fresh_output_and_separate_valid_key_lists(self):
        good = snapshot()
        left, right, node = good.plan.nodes
        for bad in (replace(node, output="Lg"), replace(node, keys=(), mark_keys=()),
                    replace(node, mark_keys=node.mark_keys * 17),
                    replace(node, mark_keys=(JoinKey("Lx", "Ry", True),)),
                    replace(node, keys=(JoinKey("absent", "Rg"),))):
            with self.subTest(bad=bad), self.assertRaises(SnapshotError):
                ValidatedPlan(replace(good, plan=replace(good.plan, nodes=(left, right, bad))))

    @unittest.skipUnless(SOLVER, "Z3 is required")
    def test_group_lookup_and_mark_comparisons_are_not_interchangeable(self):
        before = snapshot(fields="x")
        left, right, node = before.plan.nodes
        for change in (replace(node, keys=node.mark_keys, mark_keys=node.keys),
                       replace(node, mark_keys=()), replace(node, keys=()),
                       replace(node, keys=(JoinKey("Lg", "Rg", True),))):
            with self.subTest(change=change):
                after = replace(before, plan=replace(before.plan, nodes=(left, right, change)))
                problem = verify.build_logical_kernel_problem_for_tests(before, after, 2)
                self.assertEqual(verify.query_solver(problem, SOLVER, timeout_ms=4000).status, "sat")
