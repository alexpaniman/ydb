"""Cross-check compact counterexamples against full input replay."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import VerificationError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Plan, Project, Projection, Scan,
    ScanColumn, Snapshot, Sort, SortOrder, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.repeated_input import repeated_presence
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import replay_transformation_input
from .test_join import SOLVER


def _column(k):
    return Expr("column", column=k)


def _literal(n):
    return Expr("literal", result_type="Uint64", nullable=False, value=n)


def _grouped(*, threshold=2, remove=False, read_id=False, extra_key=False, global_group=False,
             distinct=False, limit=1, key_type="Uint64", minimum=False, guard=False, observe_min=False):
    keys = (UniqueKey(("id", "k"), False),)
    if extra_key:
        keys += (UniqueKey(("k",), False),)
    table = Table("items", (Column("id", key_type, False), Column("k", "Uint64", False),
                            Column("x", "Uint64", True)), keys)
    names = ("k", "x", "id") if read_id else ("k", "x")
    scan = Scan("read", table.name, tuple(ScanColumn(k, k) for k in names), None, None)
    where = Filter("where", scan.id, Expr("literal", result_type="Bool", nullable=False, value=remove))
    count = AggregateTrait("x", "count", "n", "Uint64", False, distinct, False)
    traits = (count,)
    if minimum:
        traits += (AggregateTrait("x", "min", "m", "Uint64", True, False, False),)
    group = Aggregate("group", where.id, () if global_group else ("k",), traits, "undefined", False)
    f = Filter("having", group.id, Expr("gt", (_column("m" if observe_min else "n"), _literal(threshold))))
    sort = Sort("rank", f.id, (SortOrder("n", False, False),), _literal(limit), "undefined")
    value = Projection("v", _column("n"), require_at_most_one="n" if guard else None)
    project = Project("result", sort.id, (value,), True)
    nodes = (scan, where, group, f, sort, project)
    return Snapshot((table,), Plan(nodes, project.id, ("v",), ()))


def _check(left, right, n, row=None):
    return repeated_presence(left, right, n, SOLVER, observation_snapshot=left, row=row, timeout_ms=5000)


class RepeatedInputTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_expanded_inputs_agree_with_the_presence_test(self):
        for copies in (1, 2, 3):
            for distinct in (False, True):
                for value in (None, 5):
                    with self.subTest(copies=copies, distinct=distinct, value=value):
                        a = _grouped(threshold=1, distinct=distinct, minimum=True)
                        b = _grouped(threshold=1, distinct=distinct, minimum=True, remove=True)
                        row = {"k": 3, "id": 0, "x": value}
                        expected = value is not None and copies > 1 and not distinct
                        data = [{"k": 3, "id": i, "x": value} for i in range(copies)]
                        raw = replay_transformation_input(a, b, copies, SOLVER, {"items": data}, observation_snapshot=a)
                        self.assertEqual(raw.status, "COUNTEREXAMPLE" if expected else "WITNESS_NOT_REPRODUCED")
                        compact = _check(a, b, copies, row)
                        self.assertEqual(compact is not None, expected)
                        if compact:
                            self.assertEqual(list(compact.rows()), data)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_search_boundary_and_checked_replay(self):
        a = _grouped(threshold=100000)
        b = _grouped(threshold=100000, remove=True)
        self.assertIsNone(_check(a, b, 100000))
        sample = _check(a, b, 100001)
        self.assertEqual(sample.sequence_column, "id")
        self.assertEqual(sample.copies, 100001)
        self.assertEqual(sample, _check(a, b, 100001, sample.row))
        self.assertIsNone(_check(a, b, 100001, dict(sample.row, x=None)))
        self.assertIsNone(_check(a, a, 100001))
        for bad in (dict(sample.row, id=1), dict(sample.row, k=-1), {"id": 0}):
            with self.assertRaises(VerificationError):
                _check(a, b, 100001, bad)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_different_presence_qualifies(self):
        a = _grouped(threshold=0, remove=True, distinct=True)
        b = _grouped(threshold=0, remove=True)
        row = {"id": 0, "k": 3, "x": 4}
        self.assertIsNone(_check(a, b, 4, row))
        raw = replay_transformation_input(
            a, b, 4, SOLVER, {"items": [dict(row, id=i) for i in range(4)]}, observation_snapshot=a)
        self.assertEqual(raw.status, "COUNTEREXAMPLE")

    def test_admission_checks_every_key_and_both_plans(self):
        for options in (dict(extra_key=True), dict(key_type="Int8"), dict(global_group=True),
                        dict(limit=0), dict(guard=True), dict(minimum=True, observe_min=True)):
            with self.subTest(options=options), self.assertRaises(ValueError):
                _check(_grouped(**options), _grouped(**options, remove=True), 129)
        for a, b in ((_grouped(), _grouped(read_id=True)), (_grouped(read_id=True), _grouped())):
            with self.assertRaisesRegex(VerificationError, "unread integer"):
                _check(a, b, 3)
        for copies in (False, 0, 1 << 64):
            with self.assertRaisesRegex(VerificationError, "positive Uint64"):
                _check(_grouped(), _grouped(), copies)

    def test_private_scan_predicate_cannot_see_the_sequence(self):
        a = _grouped()
        scan, *rest = a.plan.nodes
        scan = replace(scan, predicate_columns=(ScanColumn("id", "seq"),),
                       predicate=Expr("gt", (_column("seq"), _literal(0))))
        b = replace(a, plan=replace(a.plan, nodes=(scan, *rest)))
        with self.assertRaisesRegex(VerificationError, "unread integer"):
            _check(a, b, 3)
