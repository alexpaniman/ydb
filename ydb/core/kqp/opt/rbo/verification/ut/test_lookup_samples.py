"""An example covers the requested comparison only after concrete replay."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_samples import lookup_difference, lookup_samples
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import replay_transformation_input
from .test_join import SOLVER


_TRUE = Expr("literal", result_type="Bool", value=True, nullable=False)


def _equal(field, number):
    value = Expr("literal", result_type="Int32", value=number, nullable=False)
    return Expr("eq", (value, Expr("column", column=field)))


def _pair(*, partial=False):
    key = Column("id", "Int32", False)
    unique = (UniqueKey(("id",), False),)
    tables = (
        Table("regions", (key, Column("zone", "Int32", True), Column("band", "Int32", True)), unique,
              primary_key=("id",)),
        Table("quotes", (key, Column("region", "Int32", False), Column("amount", "Int32", True)), unique,
              primary_key=("id",)),
    )
    nodes, roots, outputs = [], [], []
    for side, zone in zip("abc", (6, 8, 7)):
        region = Scan(side, "regions", tuple(ScanColumn(k, side + k) for k in ("id", "zone", "band")), None, None)
        value = Scan(side + "q", "quotes", tuple(ScanColumn(k, side + k) for k in ("region", "amount")), None, None)
        z, b = side + "zone", side + "band"
        if partial:
            low = Expr("and", (_equal(z, 8), _equal(b, 5)))
            high = Expr("and", (_equal(z, 2), _equal(b, 15)))
            pred = Expr("or", (_equal(z, 4), Expr("or", (low, high))))
        else:
            pred = _equal(z, zone)
        filtered = Filter(side + "f", side, pred)
        link = Join(side + "j", value.id, filtered.id, "inner", (JoinKey(side + "region", side + "id"),), _TRUE)
        total = AggregateTrait(side + "amount", "sum", side + "sum", "Int64", True, False, False)
        group = Aggregate(side + "g", link.id, (z, b), (total,), "undefined", False)
        nodes.extend((region, value, filtered, link, group))
        roots.append(group.id)
        outputs.append(total.output)
    nodes.append(Join("ab", roots[0], roots[1], "cross", (), _TRUE))
    nodes.append(Join("all", "ab", roots[2], "cross", (), _TRUE))
    changed = [replace(n, predicate=_TRUE) if n.id == "af" else n for n in nodes]
    return tuple(Snapshot(tables, Plan(tuple(chain), "all", tuple(outputs), ())) for chain in (nodes, changed))


class LookupSamplesTest(unittest.TestCase):
    def test_partial_alternatives_visit_a_boundary(self):
        pair = _pair(partial=True)
        a, b, adjacent = lookup_samples(pair, 4)
        self.assertIn({"id": 4, "zone": 8, "band": None}, a.tables["regions"] + b.tables["regions"])
        self.assertIn({"id": 4, "zone": 2, "band": 16}, a.tables["regions"] + b.tables["regions"])
        self.assertEqual(adjacent.tables["regions"], [
            {"id": 1, "zone": 4, "band": 5}, {"id": 2, "zone": 4, "band": 6},
        ])
        for rows in (2, 3):
            self.assertEqual(list(lookup_samples(pair, rows)), [adjacent])
        self.assertFalse(list(lookup_samples(pair, 1)))
        self.assertFalse(list(lookup_samples(pair, TableRowBounds(4, {"quotes": 1}))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_replay_preserves_limits_and_the_exact_input(self):
        pair = _pair()
        limits = TableRowBounds(9, {"regions": 3}, {("quotes", "amount"): (0, 5)})
        sample, = lookup_samples(pair, limits)
        self.assertEqual(sample.bound.integer_ranges, limits.integer_ranges)
        self.assertEqual([r["amount"] for r in sample.tables["quotes"]], [1, 3, 5])
        self.assertFalse(list(lookup_samples(pair, replace(limits, caps={"quotes": 2}))))
        self.assertFalse(list(lookup_samples(pair, 2)))
        result = lookup_difference(pair, limits, SOLVER, pair[0], 5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness, sample.tables)
        different = replace(limits, integer_ranges={("quotes", "amount"): (2, 4)})
        self.assertIsNone(lookup_difference(pair, different, SOLVER, pair[0], 5000))
        self.assertIsNone(lookup_difference((pair[0], pair[0]), limits, SOLVER, pair[0], 5000))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_cli_separates_probe_size_from_requested_bound(self):
        a, b = _pair()
        options = ["a", "b", "--observation", "o", "--diagnostic-transformation-pair",
                   "--solver", str(SOLVER), "--rows", str(10**18)]
        code, result = cli.run(options, native_loader=lambda path: (b if path.name == "b" else a, path.name))
        self.assertEqual((code, result["status"]), (1, "COUNTEREXAMPLE"))
        self.assertEqual(result["observation_kind"], "bag")
        self.assertEqual(result["row_bound"], 10**18)
        self.assertEqual(result["witness_row_bound"], 3)
        check = replay_transformation_input(a, b, 3, SOLVER, result["witness"], observation_snapshot=a)
        self.assertEqual(check.status, "COUNTEREXAMPLE")
