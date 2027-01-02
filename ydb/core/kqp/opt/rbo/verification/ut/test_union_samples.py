"""Cross-branch witnesses must pass the complete pair and all row caps."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn,
    Snapshot, Sort, SortOrder, Table, UnionAll, UnionInput, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_samples import lookup_difference, lookup_samples
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import replay_transformation_input
from .test_join import SOLVER


_TRUE = Expr("literal", result_type="Bool", value=True, nullable=False)


def _eq(name, value):
    literal = Expr("literal", result_type="Int32", value=value, nullable=False)
    return Expr("eq", (Expr("column", column=name), literal))


def _table(name, key, *columns):
    fields = tuple(Column(k, "Int32", False) for k in (*key, *columns))
    return Table(name, fields, (UniqueKey(key, False),), primary_key=key)


def _pair(change):
    facts = tuple(_table(n, ("site", "ticket"), "slot", "units", "bill") for n in ("A", "B"))
    periods = _table("periods", ("id",), "period")
    sites = _table("sites", ("code",), "enabled")
    sites = replace(sites, columns=(*sites.columns, Column("region", "Int32", True)))
    adjustments = _table("adjustments", ("ref", "number"), "discount")
    tables = (*facts, periods, sites, adjustments)
    nodes, arms = [], []
    for fact in facts:
        tag = fact.name

        def scan(table):
            columns = tuple(ScanColumn(c.name, tag + c.name) for c in table.columns)
            return Scan(tag + table.name, table.name, columns, None, None)

        sales, period, site, detail = map(scan, (fact, periods, sites, adjustments))
        enabled = Filter(tag + "active", site.id, _eq(tag + "enabled", 7))
        linked = Join(tag + "linked", sales.id, enabled.id, "inner", (JoinKey(tag + "site", tag + "code"),), _TRUE)
        dated = Join(tag + "dated", linked.id, period.id, "inner", (JoinKey(tag + "slot", tag + "id"),), _TRUE)
        keys = JoinKey(tag + "site", tag + "ref"), JoinKey(tag + "ticket", tag + "number")
        attached = Join(tag + "adjusted", dated.id, detail.id, "left", keys, _TRUE)
        nodes.extend((sales, period, site, detail, enabled, linked, dated, attached))
        ports = tuple(tag + c for c in ("period", "region", "bill", "units", "discount"))
        arms.append(UnionInput(attached.id, ports))

    combined = UnionAll("both", tuple(arms), ("p", "r", "b", "u", "d"), False)
    aliases = tuple(AggregateTrait(c, "distinct", c.upper(), "Int32", c in {"r", "d"}, False, False)
                    for c in reversed(combined.output))
    unique = Aggregate("unique", combined.id, combined.output, aliases, "undefined", True)
    selected = Filter("selected", unique.id, Expr("or", (_eq("P", 40), _eq("P", 20))))
    totals = (AggregateTrait("U", "sum", "items", "Int64", False, False, False),
              AggregateTrait("D", "sum", "discount", "Int64", True, False, False))
    rollup = Aggregate("rollup", selected.id, ("R",), totals, "undefined", False)
    result = Sort("ranked", rollup.id, (SortOrder("items", True, True),), None, "undefined")
    nodes.extend((combined, unique, selected, rollup, result))
    plan = Plan(tuple(nodes), result.id, ("R", "items", "discount"), ())
    before = Snapshot(tables, plan)
    edits = {
        "Bactive": lambda n: replace(n, predicate=_TRUE),
        "Blinked": lambda n: replace(n, keys=()),
        "Badjusted": lambda n: replace(n, keys=n.keys[:1]),
        "selected": lambda n: replace(n, predicate=_TRUE),
        "ranked": lambda n: replace(n, order=(replace(n.order[0], ascending=False),)),
        "rollup": lambda n: replace(n, aggregates=(replace(totals[0], distinct=True), totals[1])),
    }
    altered = tuple(edits[change](n) if n.id == change else n for n in nodes)
    return before, replace(before, plan=replace(plan, nodes=altered))


def _period_groups():
    """Compare two measures of the same entity across two periods."""
    facts = tuple(_table(n, ("ticket",), "slot", "owner", "price", "cost") for n in ("A", "B"))
    periods = _table("periods", ("id",), "period")
    owners = _table("owners", ("id",), "label")
    nodes = []

    def col(name):
        return Expr("column", column=name)

    for side, period in (("x", 40), ("y", 20)):
        arms = []
        for fact in facts:
            tag = side + fact.name
            fields = tuple(ScanColumn(name, tag + name) for name in ("slot", "owner", "price", "cost"))
            read = Scan(tag, fact.name, fields, None, None)
            dates = Scan(tag + "d", periods.name, (ScanColumn("id", "i"), ScanColumn("period", "p")), None, None)
            labels = Scan(tag + "l", owners.name, (ScanColumn("id", "j"), ScanColumn("label", "v")), None, None)
            dated = Join(tag + "join", read.id, dates.id, "inner", (JoinKey(tag + "slot", "i"),), _TRUE)
            linked = Join(tag + "link", dated.id, labels.id, "inner", (JoinKey(tag + "owner", "j"),), _TRUE)
            net = Expr("sub", (col(tag + "price"), col(tag + "cost")), result_type="Int32", nullable=False)
            amounts = Project(tag + "map", linked.id, (Projection("p", col("p")), Projection("v", col("v")),
                                                      Projection("n", net)), False)
            trait = AggregateTrait("n", "max", "m", "Int32", False, False, False)
            group = Aggregate(tag + "g", amounts.id, ("p", "v"), (trait,), "undefined", False)
            nodes.extend((read, dates, labels, dated, linked, amounts, group))
            arms.append(UnionInput(group.id, ("p", "v", "m")))
        union = UnionAll(side + "u", tuple(arms), (side + "p", side + "v", side + "m"), False)
        nodes.extend((union, Filter(side, union.id, _eq(side + "p", period))))
    grows = Expr("gt", (col("xm"), col("ym")))
    compare = Join("grow", "x", "y", "inner", (JoinKey("xv", "yv"),), grows)
    order = Sort("rank", compare.id, (SortOrder("xv", True, True),), None, "undefined")
    plan = Plan((*nodes, compare, order), order.id, ("xv", "xm", "ym"), ())
    return Snapshot((*facts, periods, owners), plan)


class UnionSamplesTest(unittest.TestCase):
    def test_change_an_extremum_or_the_order_of_two_complete_groups(self):
        before = _period_groups()
        nodes = before.plan.node_map()
        group, sort = nodes["xAg"], nodes["rank"]
        low = replace(group, aggregates=(replace(group.aggregates[0], function="min"),))
        reverse = replace(sort, order=(replace(sort.order[0], ascending=False),))
        for change, needed in ((low, 3), (reverse, 4)):
            with self.subTest(change=change.id):
                altered = tuple(change if n.id == change.id else n for n in before.plan.nodes)
                after = replace(before, plan=replace(before.plan, nodes=altered))
                pair = before, after
                samples = list(lookup_samples(pair, 10**18))
                sample = next(s for s in samples if len(s.tables["A"]) == needed)
                self.assertEqual(len({r["ticket"] for r in sample.tables["A"]}), needed)
                self.assertTrue(all(r["price"] != r["cost"] for r in sample.tables["A"]))
                cap = TableRowBounds(10**18, {"A": needed - 1})
                self.assertTrue(all(len(s.tables["A"]) < needed for s in lookup_samples(pair, cap)))
                if SOLVER:
                    hit = lookup_difference(pair, 10**18, SOLVER, before, 10000)
                    self.assertIsNotNone(hit)
                    self.assertEqual(hit.status, "COUNTEREXAMPLE")
                    self.assertEqual(len(hit.witness["A"]), needed)
                    replay = replay_transformation_input(after, before, needed, SOLVER, hit.witness,
                                                         observation_snapshot=before)
                    self.assertEqual(replay.status, "COUNTEREXAMPLE", replay.reason)

    def test_change_in_one_of_two_repeated_union_branches(self):
        periods = _table("periods", ("id",), "p")
        facts = tuple(_table(n, ("ticket",), "slot", "amount") for n in ("A", "B"))
        nodes = []
        for side, period in (("x", 40), ("y", 20)):
            arms = []
            for fact in facts:
                tag = side + fact.name
                amounts = Scan(tag, fact.name, (ScanColumn("slot", tag + "s"), ScanColumn("amount", tag + "a")),
                               None, None)
                dates = Scan(tag + "d", "periods", (ScanColumn("id", tag + "i"), ScanColumn("p", tag + "p")),
                             None, None)
                dated = Join(tag + "j", tag, dates.id, "inner", (JoinKey(tag + "s", tag + "i"),), _TRUE)
                nodes.extend((amounts, dates, dated))
                arms.append(UnionInput(dated.id, (tag + "a", tag + "p")))
            both = UnionAll(side + "u", tuple(arms), (side + "a", side + "p"), False)
            nodes.extend((both, Filter(side, both.id, _eq(side + "p", period))))
        grows = Expr("gt", (Expr("column", column="xa"), Expr("column", column="ya")))
        nodes.append(Join("grow", "x", "y", "inner", (), grows))
        plan = Plan(tuple(nodes), "grow", ("xa", "ya"), ())
        before = Snapshot((*facts, periods), plan)
        changed = tuple(replace(n, keys=()) if n.id == "xBj" else n for n in nodes)
        after = replace(before, plan=replace(plan, nodes=changed))
        sample = next(lookup_samples((before, after), 2))
        self.assertEqual([r["amount"] for r in sample.tables["A"]], [1, 3])
        self.assertEqual([r["amount"] for r in sample.tables["B"]], [3, 1])
        self.assertEqual([r["slot"] for r in sample.tables["B"]], [3, 2])
        if SOLVER:
            hit = replay_transformation_input(before, after, sample.bound, SOLVER, sample.tables,
                                              observation_snapshot=before)
            self.assertEqual(hit.status, "COUNTEREXAMPLE", hit.reason)

    def test_literal_constraints_above_distinct_and_table_caps(self):
        pair = _pair("Badjusted")
        sample = next(lookup_samples(pair, 2))
        self.assertEqual(sample.tables["A"], [])
        self.assertEqual([r["period"] for r in sample.tables["periods"]], [40, 20])
        self.assertEqual([r["slot"] for r in sample.tables["B"]], [1, 2])
        for table in ("periods", "B"):
            self.assertFalse(list(lookup_samples(pair, TableRowBounds(2, {table: 1}))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_null_group_changes_only_the_null_safe_join(self):
        source, _ = _pair("rollup")
        peer = Scan("peer", "sites", (ScanColumn("region", "s"),), None, None)

        def reattach(nulls):
            join = Join("attach", "rollup", peer.id, "inner", (JoinKey("R", "s", equal_nulls=nulls),), _TRUE)
            plan = replace(source.plan, nodes=(*source.plan.nodes[:-1], peer, join), root=join.id)
            return replace(source, plan=plan)

        a, b = reattach(False), reattach(True)
        sample = next(lookup_samples((a, b), 2))
        self.assertIsNone(sample.tables["sites"][0]["region"])
        hit = lookup_difference((a, b), 2, SOLVER, a, 5000)
        self.assertEqual(hit.status, "COUNTEREXAMPLE")
        self.assertEqual(hit.witness, sample.tables)
        required = TableRowBounds(2, {}, not_null_columns=frozenset({("sites", "region")}))
        self.assertIsNone(lookup_difference((a, b), required, SOLVER, a, 5000))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_local_and_cross_branch_differences(self):
        for change in ("Bactive", "Blinked", "Badjusted", "ranked", "rollup", "selected"):
            with self.subTest(change=change):
                a, b = _pair(change)
                hit = lookup_difference((a, b), 10**18, SOLVER, a, 5000)
                self.assertIsNotNone(hit)
                self.assertEqual(hit.status, "COUNTEREXAMPLE")
                self.assertEqual(len(hit.witness["A"]), 0 if change.startswith("B") else 2)
                self.assertEqual(len(hit.witness["B"]), 0 if change == "selected" else 2)
                check = replay_transformation_input(b, a, 2, SOLVER, hit.witness, observation_snapshot=a)
                self.assertEqual(check.status, "COUNTEREXAMPLE")
                capped = TableRowBounds(2, {"A" if change == "selected" else "B": 1})
                self.assertIsNone(lookup_difference((a, b), capped, SOLVER, a, 5000))
        self.assertIsNone(lookup_difference((a, a), 2, SOLVER, a, 5000))
