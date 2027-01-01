"""An example covers the requested comparison only after concrete replay."""

from dataclasses import replace
import unittest
from unittest import mock

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli, smt_process
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, Column, Expr, Filter, Join, JoinKey, Plan, Scan, ScanColumn,
    Snapshot, Table, UniqueKey,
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


def _means(metric):
    key = Column("id", "Int32", False)
    amount = Column("amount", "Decimal(7,2)", True)
    unique = (UniqueKey(("id",), False),)
    tables = (
        Table("regions", (key, Column("zone", "Int32", True), amount), unique, primary_key=("id",)),
        Table("quotes", (key, Column("region", "Int32", False), amount), unique, primary_key=("id",)),
    )
    regions = Scan("r", "regions", (ScanColumn("id", "id"), ScanColumn("zone", "zone"),
                                     ScanColumn("amount", "price")), None, None)
    quotes = Scan("q", "quotes", (ScanColumn("region", "region"), ScanColumn("amount", "bid")), None, None)
    values = tuple(Expr("literal", result_type="Int32", value=v, nullable=False) for v in (8, 9))
    allowed = Filter("allowed", regions.id, Expr("in", (Expr("column", column="zone"), *values)))
    link = Join("link", quotes.id, allowed.id, "inner", (JoinKey("region", "id"),), _TRUE)

    def snapshot(distinct):
        state = AverageStateType("Decimal(35,2)", "Uint64", True)
        mean = AggregateTrait(metric, "avg", "mean", amount.type, True, distinct, False, state)
        group = Aggregate("g", link.id, (), (mean,), "undefined", False)
        return Snapshot(tables, Plan((regions, quotes, allowed, link, group), group.id, ("mean",), ()))

    return snapshot(False), snapshot(True)


class LookupSamplesTest(unittest.TestCase):
    def test_repeat_quotes_or_references_with_unequal_frequency(self):
        for field in ("price", "bid"):
            with self.subTest(field=field):
                pair = _means(field)
                self.assertFalse(list(lookup_samples(pair, 2)))
                self.assertFalse(list(lookup_samples(pair, TableRowBounds(9, {"quotes": 2}))))
                hit, = lookup_samples(pair, 3)
                self.assertEqual(list(lookup_samples(pair[::-1], 10**18)), [hit])
                self.assertEqual([r["id"] for r in hit.tables["quotes"]], [1, 2, 3])
                prices = {r["id"]: r["amount"] for r in hit.tables["regions"]}
                self.assertTrue(all(r["zone"] == 8 for r in hit.tables["regions"]))
                self.assertEqual(len(prices), 2 if field == "price" else 1)
                values = [prices[q["region"]] if field == "price" else q["amount"] for q in hit.tables["quotes"]]
                self.assertEqual(values, [100, 100, 400])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_mean_replays_when_there_is_no_smaller_join_sample(self):
        for field in ("price", "bid"):
            with self.subTest(field=field):
                a, b = _means(field)
                options = ["a", "b", "--observation", "o", "--diagnostic-transformation-pair",
                           "--solver", str(SOLVER), "--rows", str(10**18)]
                code, result = cli.run(options, native_loader=lambda path: (b if path.name == "b" else a, path.name))
                self.assertEqual((code, result["status"]), (1, "COUNTEREXAMPLE"), result)
                self.assertEqual(result["row_bound"], 10**18)
                self.assertEqual(result["witness_row_bound"], 3)
                sample, = lookup_samples((a, b), 3)
                self.assertEqual(result["witness"], sample.tables)
                with mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls:
                    check = replay_transformation_input(a, b, 3, SOLVER, result["witness"], observation_snapshot=a)
                self.assertEqual(check.status, "COUNTEREXAMPLE")
                names = [call.args[4].name for call in calls.call_args_list]
                self.assertIn("restricted_input", names)
                self.assertNotIn("joined_group", names)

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
