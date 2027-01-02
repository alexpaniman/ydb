"""An example covers the requested comparison only after concrete replay."""

from dataclasses import replace
import unittest
from unittest import mock

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli, decimal, smt_process
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE, Column, Expr, Filter,
    INTEGRAL_DOUBLE_AVERAGE_STATE, Join, JoinKey, MarkJoin, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Sort,
    SortOrder, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_samples import lookup_difference, lookup_samples
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import replay_transformation_input
from .test_join import SOLVER


_TRUE = Expr("literal", result_type="Bool", value=True, nullable=False)


def _equal(field, number):
    value = Expr("literal", result_type="Int32", value=number, nullable=False)
    return Expr("eq", (value, Expr("column", column=field)))


def _pair(*, partial=False, secondary=None):
    key = Column("id", "Int32", False)
    unique = (UniqueKey(("id",), False),)
    tables = (
        Table("regions", (key, Column("zone", "Int32", True), Column("band", "Int32", True)), unique,
              primary_key=("id",)),
        Table("quotes", (key, Column("region", "Int32", False), Column("amount", "Int32", True)), unique,
              primary_key=("id",)),
    )
    if secondary:
        quotes = replace(tables[1], columns=(*tables[1].columns, Column("unit", "Int32", False)))
        units = Table("units", (key, Column("name", "Utf8", False)), unique, primary_key=("id",))
        tables = (tables[0], quotes, units)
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
        keys = (z, b)
        if secondary:
            value = replace(value, columns=(*value.columns, ScanColumn("unit", side + "unit")))
        nodes.extend((region, value, filtered, link))
        if secondary:
            units = Scan(side + "u", "units", (ScanColumn("id", side + "uid"), ScanColumn("name", side + "name")),
                         None, None)
            link = Join(side + "label", link.id, units.id, "inner", (JoinKey(side + "unit", side + "uid"),), _TRUE)
            nodes.extend((units, link))
            keys += (side + "name",)
        group = Aggregate(side + "g", link.id, keys, (total,), "undefined", False)
        nodes.append(group)
        roots.append(group.id)
        outputs.append(total.output)
    if secondary:
        nodes.append(Join("ab", roots[0], roots[1], "inner", (JoinKey("aname", "bname"),), _TRUE))
    else:
        nodes.append(Join("ab", roots[0], roots[1], "cross", (), _TRUE))
    nodes.append(Join("all", "ab", roots[2], "cross", (), _TRUE))
    if secondary:
        changed = [replace(n, keys=()) if n.id == secondary else n for n in nodes]
    else:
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


def _calendar():
    source, _ = _means("bid")
    r, q, allowed, link, group = source.plan.nodes
    regions, quotes = source.tables
    key, zone, price = regions.columns
    regions = replace(regions, columns=(key, replace(zone, type="Utf8"), price))
    date = Expr("text_call", (Expr("column", column="zone"),), result_type="Date",
                nullable=True, fingerprint="ParseDate")

    def lifted(dtype, value):
        point = Expr("literal", result_type=dtype, value=value, nullable=False)
        missing = Expr("null", result_type=dtype, nullable=True)
        return Expr("if", (_TRUE, point, missing), result_type=dtype, nullable=True)

    low = Expr("lte", (lifted("Date", 1), date))
    high = Expr("lt", (date, lifted("Date", 4)))
    cutoff = lifted("Decimal(35,2)", decimal.Literal(decimal.FINITE, 99))
    paid = Expr("gte", (Expr("column", column="price"), cutoff))
    dates = Expr("and", (low, high))
    count = AggregateTrait("bid", "count", "n", "Uint64", False, False, False)
    total = replace(group, aggregates=(count,))

    def plan(test):
        nodes = (r, q, replace(allowed, predicate=test), link, total)
        return Snapshot((regions, quotes), Plan(nodes, total.id, ("n",), ()))

    return plan(Expr("and", (dates, paid))), plan(paid), plan(dates), date


class LookupSamplesTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_change_one_of_two_adjacent_growth_tests(self):
        periods, sales = _pair()[0].tables
        tables = (periods, sales, replace(sales, name="orders"))
        nodes, totals = [], []
        for fact in tables[1:]:
            for i in range(3):
                p = fact.name + str(i)
                period = Scan(p, periods.name, (ScanColumn("id", p + "id"), ScanColumn("zone", p + "zone")),
                              None, None)
                scan = Scan(p + "f", fact.name, (ScanColumn("region", p + "fk"), ScanColumn("amount", p + "v")),
                            None, None)
                joined = Join(p + "j", scan.id, period.id, "inner", (JoinKey(p + "fk", p + "id"),), _TRUE)
                total = AggregateTrait(p + "v", "sum", p + "sum", "Int64", True, False, False)
                group = Aggregate(p + "g", joined.id, (p + "zone",), (total,), "undefined", False)
                selected = Filter(p + "s", group.id, _equal(p + "zone", i + 1))
                nodes.extend((period, scan, joined, group, selected))
                if totals:
                    nodes.append(Join(p + "pair", last, selected.id, "cross", (), _TRUE))
                last = nodes[-1].id
                totals.append(Expr("column", column=total.output))

        def growth(i):
            return Expr("div", (totals[i + 1], totals[i]), result_type="Int64", nullable=True)

        def example(change):
            plan = list(nodes)
            for i in (0, 1):
                condition = Expr("gte" if i == change else "gt", (growth(i), growth(i + 3)))
                plan.append(Filter(f"compare{i}", plan[-1].id, condition))
            return Snapshot(tables, Plan(tuple(plan), plan[-1].id, (totals[0].column,), ()))

        original = example(None)
        for period in (0, 1):
            with self.subTest(period=period):
                pair = original, example(period)
                self.assertFalse(list(lookup_samples(pair, 2)))
                result = lookup_difference(pair, 3, SOLVER, original, 5000)
                self.assertIsNotNone(result)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                amounts = [row["amount"] for row in result.witness["orders"]]
                self.assertEqual(amounts[period], amounts[period + 1])
                self.assertGreater(amounts[0], amounts[2])

    def test_two_totals_can_each_match_a_third_and_disagree_with_each_other(self):
        amount = "Decimal(35,2)"
        table = Table("money", tuple(Column(k, "Decimal(7,2)", True) for k in "abc"), ())
        scan = Scan("s", table.name, tuple(ScanColumn(k, k) for k in "abc"), None, None)
        sums = tuple(AggregateTrait(k, "sum", k.upper(), amount, True, False, False) for k in "abc")
        group = Aggregate("g", scan.id, (), sums, "undefined", False)

        def close(x, y):
            lhs = Expr("column", column=x)
            rhs = Expr("column", column=y)
            for op, value in (("gte", 90), ("lte", 110)):
                k = Expr("literal", result_type=amount, value=decimal.Literal(decimal.FINITE, value), nullable=False)
                missing = Expr("null", result_type=amount, nullable=True)
                scale = Expr("if", (_TRUE, k, missing), result_type=amount, nullable=True)
                limit = Expr("mul", (scale, rhs), result_type=amount, nullable=True)
                yield Expr(op, (lhs, limit))

        def compare(pairs):
            where = Filter("cut", group.id, Expr("and", tuple(test for x, y in pairs for test in close(x, y))))
            return Snapshot((table,), Plan((scan, group, where), where.id, ("A", "B", "C"), ()))

        common = ("AC", "CA", "BC", "CB")
        left, right = compare((*common, "AB", "BA")), compare(common)
        self.assertFalse(list(lookup_samples((left, left), 1)))
        for a, b in ((left, right), (right, left)):
            self.assertFalse(list(lookup_samples((a, b), TableRowBounds(2, {"money": 0}))))
            example = next(lookup_samples((a, b), 1))
            self.assertEqual(example.tables, {"money": [{"a": 91, "b": 110, "c": 100}]})
            if SOLVER:
                hit = lookup_difference((a, b), 1, SOLVER, a, 3000)
                self.assertIsNotNone(hit)
                self.assertEqual(hit.status, "COUNTEREXAMPLE")
                self.assertEqual(hit.witness, example.tables)

    def test_reverse_a_computed_sum_across_two_levels_of_lookups(self):
        base, _ = _means("bid")
        regions, quotes = base.tables
        r, _, _, link, _ = base.plan.nodes
        quotes = replace(quotes, columns=(*quotes.columns[:2], Column("day", "Date", False)))
        q = Scan("q", "quotes", (ScanColumn("region", "region"), ScanColumn("id", "qid"),
                                 ScanColumn("day", "day")), None, None)
        first = Expr("literal", result_type="Date", value=123, nullable=False)
        active = Filter("recent", "q", Expr("gte", (Expr("column", column="day"), first)))
        link = replace(link, left="recent", right="r")
        lines = Table("lines", (Column("ref", "Int32", False), Column("amount", "Int64", False)), ())
        costs = Scan("costs", "lines", (ScanColumn("ref", "ref"), ScanColumn("amount", "amount")), None, None)
        match = Join("items", link.id, costs.id, "inner", (JoinKey("qid", "ref"),), _TRUE)
        unit = Expr("literal", result_type="Int64", value=1, nullable=False)
        net = Expr("sub", (Expr("column", column="amount"), unit), result_type="Int64", nullable=False)
        price = Project("p", match.id, (Projection("id", Expr("column", column="id")),
                                        Projection("net", net)), False)
        total = AggregateTrait("net", "sum", "total", "Int64", False, False, False)
        group = Aggregate("g", price.id, ("id",), (total,), "undefined", False)

        def ordered(ascending):
            order = Sort("sorted", group.id, (SortOrder("total", ascending, False),), None, "undefined")
            nodes = (r, q, active, link, costs, match, price, group, order)
            return Snapshot((regions, quotes, lines), Plan(nodes, order.id, ("id", "total"), ()))

        a, b = map(ordered, (False, True))
        sample = next(lookup_samples((a, b), 2))
        self.assertEqual([x["id"] for x in sample.tables["regions"]], [1, 2])
        self.assertEqual([(x["day"], x["region"], x["id"]) for x in sample.tables["quotes"]],
                         [(123, 1, 1), (123, 2, 2)])
        self.assertEqual([(x["ref"], x["amount"]) for x in sample.tables["lines"]], [(1, 2), (2, 3)])
        self.assertFalse(list(lookup_samples((a, b), TableRowBounds(2, {"quotes": 1}))))
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_compare_two_references_at_an_exact_day_offset(self):
        base, _, _, day = _calendar()
        regions, quotes = base.tables
        r, q, _, link, group = base.plan.nodes
        fields = ("until", "high", "low")
        quotes = replace(quotes, columns=(*quotes.columns, *(Column(k, "Int32", False) for k in fields)))
        q = replace(q, columns=(*q.columns, *(ScanColumn(k, k) for k in fields)))
        end = replace(r, id="end", columns=(ScanColumn("id", "stop"), ScanColumn("zone", "finish")))
        start = replace(link, right=r.id)
        pair = Join("pair", start.id, end.id, "inner", (JoinKey("until", "stop"),), _TRUE)
        cheaper = Expr("lt", (Expr("column", column="low"), Expr("column", column="high")))
        later = replace(day, args=(Expr("column", column="finish"),))
        interval = Expr("literal", result_type="Interval", value=2 * 86_400_000_000, nullable=False)
        offset = Expr("if", (_TRUE, interval, Expr("null", result_type="Interval", nullable=True)),
                      result_type="Interval", nullable=True)
        boundary = Expr("add", (day, offset), result_type="Date", nullable=True)

        def plan(test):
            where = Filter("cut", pair.id, Expr("and", (cheaper, test)))
            nodes = (q, r, end, start, pair, where, replace(group, input=where.id))
            return Snapshot((regions, quotes), replace(base.plan, nodes=nodes))

        for left, right in ((later, boundary), (boundary, later)):
            a, b = (plan(Expr(k, (left, right))) for k in ("gt", "gte"))
            self.assertFalse(list(lookup_samples((a, b), TableRowBounds(2, {"regions": 1}))))
            samples = list(lookup_samples((a, b), 2))
            self.assertEqual(len(samples), 2)
            self.assertEqual([x["zone"] for x in samples[0].tables["regions"]], ["1970-01-01", "1970-01-03"])
            for sample in samples:
                row, = sample.tables["quotes"]
                self.assertLess(row["low"], row["high"])
                self.assertNotEqual(row["region"], row["until"])
            if SOLVER:
                result = lookup_difference((a, b), 10**18, SOLVER, a, 5000)
                self.assertIsNotNone(result)
                self.assertEqual(result.status, "COUNTEREXAMPLE")

    def test_compare_two_complete_groups_over_the_same_dates(self):
        source, _, _, _ = _calendar()
        regions, quotes = source.tables
        quotes = replace(quotes, columns=(*quotes.columns, Column("salesperson", "Int32", False)))
        staff = Table("staff", (Column("code", "Int32", False), Column("name", "Utf8", False)),
                      (UniqueKey(("code",), False),), primary_key=("code",))
        r, q, allowed, link, group = source.plan.nodes
        q = replace(q, columns=(*q.columns, ScanColumn("salesperson", "agent")))
        names = Scan("s", "staff", (ScanColumn("code", "code"), ScanColumn("name", "name")), None, None)
        who = Join("who", link.id, names.id, "inner", (JoinKey("agent", "code"),), _TRUE)
        group = replace(group, input=who.id, keys=("name",))

        def plan(ascending):
            by_name = Sort("sorted", group.id, (SortOrder("name", ascending, True),), None, "undefined")
            nodes = (r, q, names, allowed, link, who, group, by_name)
            return Snapshot((regions, quotes, staff), Plan(nodes, by_name.id, ("name", "n"), ()))

        a, b = map(plan, (False, True))
        sample = next(lookup_samples((a, b), 4))
        pairs = [(r["region"], r["salesperson"]) for r in sample.tables["quotes"]]
        self.assertEqual(pairs, [(1, 1), (2, 1), (1, 2), (2, 2)])
        self.assertFalse(list(lookup_samples((a, b), TableRowBounds(4, {"quotes": 3}))))
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_missing_date_key_reuses_one_fact_across_periods(self):
        a, _, _, _ = _calendar()
        *prefix, link, group = a.plan.nodes
        b = replace(a, plan=replace(a.plan, nodes=(*prefix, replace(link, keys=()), group)))
        sample = next(lookup_samples((a, b), 2))
        self.assertEqual(len(sample.tables["regions"]), 2)
        self.assertEqual(len(sample.tables["quotes"]), 1)
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_two_equal_facts_can_balance_one_on_a_later_date(self):
        base, _, _, date = _calendar()
        regions, quotes = base.tables
        quotes = replace(quotes, columns=(*quotes.columns[:-1], Column("amount", "Int32", False)))
        *prefix, link, count = base.plan.nodes
        end = Expr("literal", result_type="Date", value=3, nullable=False)
        zero = Expr("literal", result_type="Int32", value=0, nullable=False)
        early = Expr("if", (Expr("lt", (date, end)), Expr("column", column="bid"), zero),
                     result_type="Int32", nullable=True)
        project = Project("split", link.id, (Projection("early", early),), False)

        def plan(distinct):
            total = AggregateTrait("early", "sum", "n", "Int64", True, distinct, False)
            group = replace(count, input=project.id, aggregates=(total,))
            return Snapshot((regions, quotes), replace(base.plan, nodes=(*prefix, link, project, group)))

        a, b = map(plan, (False, True))
        sample = next(lookup_samples((a, b), 3))
        self.assertEqual([r["amount"] for r in sample.tables["quotes"]], [1, 1, 2])
        self.assertEqual([r["zone"] for r in sample.tables["regions"]],
                         ["1970-01-02", "1970-01-03", "1970-01-04"])
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_straddle_a_lifted_date_or_price_filter_with_two_related_facts(self):
        a, paid, dates, _ = _calendar()
        for b, days, amount in ((paid, ["1970-01-01", "1970-01-04"], 100),
                                        (dates, ["1970-01-02", "1970-01-04"], 98)):
            sample = next(lookup_samples((a, b), 2))
            self.assertEqual([r["zone"] for r in sample.tables["regions"]], days)
            self.assertEqual([r["amount"] for r in sample.tables["regions"]], [amount, amount])
            self.assertEqual([r["region"] for r in sample.tables["quotes"]], [1, 2])
            self.assertFalse(list(lookup_samples((a, b), TableRowBounds(2, {"quotes": 1}))))
            self.assertFalse(list(lookup_samples((a, a), 2)))
            if SOLVER:
                check = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
                self.assertEqual(check.status, "COUNTEREXAMPLE", check.reason)

    def test_scaled_filters_and_nullable_amount_at_a_duplicate_sensitive_group(self):
        def guarded(snapshot):
            r, q, allowed, link, group = snapshot.plan.nodes
            price = Expr("column", column="price")
            dtype = "Decimal(7,2)"

            def number(value):
                return Expr("literal", result_type=dtype, value=decimal.Literal(decimal.FINITE, value), nullable=False)

            # Only one stored price satisfies both filters.
            low = Expr("lt", (number(1000000), price))
            high = Expr("lte", (price, number(1000001)))
            active = replace(allowed, predicate=Expr("and", (low, high)))
            bid = Expr("if_present", (Expr("column", column="bid"), Expr("bound", depth=0), number(0)),
                       result_type=dtype, nullable=False)
            fill = Project("fill", link.id, (Projection("value", bid),), False)
            mean, = group.aggregates
            mean = replace(mean, input="value", state=replace(mean.state, nullable=False))
            group = replace(group, input=fill.id, aggregates=(mean,))
            return replace(snapshot, plan=replace(snapshot.plan, nodes=(r, q, active, link, fill, group)))

        a, b = map(guarded, _means("bid"))
        sample = next(lookup_samples((a, b), 3))
        self.assertEqual(sample.tables["regions"][0]["amount"], 1000001)
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_repeated_facts_linked_by_a_visible_composite_key(self):
        def linked(snapshot):
            regions, quotes = snapshot.tables
            keys = ("region", "id")
            quotes = replace(quotes, unique_keys=(UniqueKey(keys, False),), primary_key=keys)
            orders = replace(quotes, name="orders", columns=quotes.columns[:2])
            r, q, allowed, link, group = snapshot.plan.nodes
            q = replace(q, columns=(*q.columns, ScanColumn("id", "qid")))
            records = Scan("o", "orders", (ScanColumn("id", "oid"), ScanColumn("region", "rid")), None, None)
            paired = Join("pairs", link.id, records.id, "inner",
                          (JoinKey("region", "rid"), JoinKey("qid", "oid")), _TRUE)
            nodes = (r, q, allowed, link, records, paired, replace(group, input=paired.id, keys=("region",)))
            return Snapshot((regions, quotes, orders), replace(snapshot.plan, nodes=nodes))

        a, b = map(linked, _means("bid"))
        sample = next(lookup_samples((a, b), 3))
        for name in ("orders", "quotes"):
            self.assertEqual([(r["region"], r["id"]) for r in sample.tables[name]], [(1, 1), (1, 2), (1, 3)])
        self.assertEqual([r["amount"] for r in sample.tables["quotes"]], [100, 100, 400])
        self.assertEqual(len(sample.tables["regions"]), 1)
        self.assertFalse(list(lookup_samples((a, b), TableRowBounds(3, {"orders": 2}))))
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_repeat_a_single_lookup_value_behind_an_existence_test(self):
        def keyed(snapshot):
            regions, quotes = snapshot.tables
            regions = replace(regions, columns=(*regions.columns[:-1], Column("amount", "Int64", True)))
            seen = Table("seen", (Column("ref", "Int32", False),), ())
            r, q, allowed, link, group = snapshot.plan.nodes
            q = replace(q, columns=(*q.columns, ScanColumn("id", "qid")))
            records = Scan("refs", "seen", (ScanColumn("ref", "ref"),), None, None)
            mark = MarkJoin("m", link.id, records.id, (JoinKey("qid", "ref"),), (), "found")
            keep = Filter("present", mark.id, Expr("column", column="found"))
            mean, = group.aggregates
            trait = replace(mean, state=INTEGRAL_DOUBLE_AVERAGE_STATE, output_type="Double")
            group = replace(group, input=keep.id, keys=("price",), aggregates=(trait,))
            nodes = (r, q, allowed, link, records, mark, keep, group)
            return Snapshot((regions, quotes, seen), replace(snapshot.plan, nodes=nodes), semantic_mode=BINARY64_SEMANTIC_MODE)

        a, b = map(keyed, _means("price"))
        sample = next(lookup_samples((a, b), 3))
        self.assertEqual(len(sample.tables["regions"]), 1)
        self.assertEqual([r["id"] for r in sample.tables["quotes"]], [1, 2, 3])
        self.assertEqual([r["ref"] for r in sample.tables["seen"]], [1, 2, 3])
        self.assertFalse(list(lookup_samples((a, b), TableRowBounds(3, {"seen": 2}))))
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_null_placement_can_separate_two_lookup_groups(self):
        def sorted_group(key, first):
            snapshot, _ = _means("bid")
            r, q, allowed, link, group = snapshot.plan.nodes
            order = (SortOrder("mean", True, first),)
            sort = Sort("sorted", group.id, order, None, "undefined")
            nodes = (r, q, replace(allowed, predicate=_TRUE), link, replace(group, keys=(key,)), sort)
            return replace(snapshot, plan=Plan(nodes, sort.id, (key, "mean"), ()))

        for field in ("id", "zone"):
            a, b = (sorted_group(field, first) for first in (True, False))
            example, = lookup_samples((a, b), 2)
            self.assertFalse(list(lookup_samples((a, a), 2)))
            self.assertFalse(list(lookup_samples((a, b), TableRowBounds(2, {"quotes": 1}))))
            self.assertEqual([r["amount"] for r in example.tables["quotes"]], [None, 100])
            self.assertEqual([r["region"] for r in example.tables["quotes"]], [1, 2])
            self.assertEqual([r[field] for r in example.tables["regions"]], [1, 2])
            if SOLVER:
                replayed = replay_transformation_input(a, b, 2, SOLVER, example.tables, observation_snapshot=a)
                self.assertEqual(replayed.status, "COUNTEREXAMPLE", replayed.reason)

    def test_integer_mean_behind_a_range_and_a_lookup(self):
        def ranged(snapshot, low=7):
            regions, quotes = snapshot.tables
            quotes = replace(quotes, columns=(*quotes.columns[:-1], Column("amount", "Int64", True)))
            r, q, allowed, link, group = snapshot.plan.nodes
            zone, eight, nine = allowed.predicate.args
            test = Expr("and", (Expr("lt", (replace(eight, value=low), zone)), Expr("lte", (zone, nine))))
            mean, = group.aggregates
            trait = replace(mean, state=INTEGRAL_DOUBLE_AVERAGE_STATE, output_type="Double")
            nodes = (r, q, replace(allowed, predicate=test), link, replace(group, aggregates=(trait,)))
            return Snapshot((regions, quotes), replace(snapshot.plan, nodes=nodes), semantic_mode=BINARY64_SEMANTIC_MODE)

        a, b = map(ranged, _means("bid"))
        sample, = lookup_samples((a, b), 3)
        self.assertEqual(sample.tables["regions"][0]["zone"], 8)
        self.assertEqual([r["amount"] for r in sample.tables["quotes"]], [1, 1, 4])
        if SOLVER:
            result = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
            # A guess about the range cannot bypass either predicate.
            outside = dict(sample.tables, regions=[dict(sample.tables["regions"][0], zone=10)])
            result = replay_transformation_input(a, b, sample.bound, SOLVER, outside, observation_snapshot=a)
            self.assertEqual(result.status, "WITNESS_NOT_REPRODUCED", result.reason)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_repeat_a_qualifying_value_behind_a_date_filter(self):
        events = Table("events", (Column("id", "Uint64", False), Column("v", "Int32", True),
                                  Column("day", "Utf8", False)), (UniqueKey(("id",), False),), primary_key=("id",))
        scan = Scan("s", "events", (ScanColumn("day", "day"), ScanColumn("v", "v")), None, None)
        parsed = Expr("text_call", (Expr("column", column="day"),), result_type="Date",
                      nullable=True, fingerprint="ParseDate")
        allowed = tuple(Expr("literal", result_type="Date", value=v, nullable=False) for v in (1, 2))
        filtered = Filter("f", "s", Expr("in", (parsed, *allowed)))

        def plan(function, distinct):
            output = "Int64" if function == "sum" else "Uint64"
            trait = AggregateTrait("v", function, "y", output, function == "sum", distinct, False)
            group = Aggregate("g", "f", (), (trait,), "undefined", False)
            return Snapshot((events,), Plan((scan, filtered, group), "g", ("y",), ()))

        for function in ("sum", "count"):
            pair = plan(function, False), plan(function, True)
            self.assertFalse(list(lookup_samples(pair, TableRowBounds(2, {"events": 1}))))
            sample, = lookup_samples(pair, 2)
            self.assertEqual(sample.tables["events"], [
                {"id": 1, "day": "1970-01-02", "v": 1}, {"id": 2, "day": "1970-01-02", "v": 1},
            ])
            for sides in (pair, pair[::-1]):
                check = lookup_difference(sides, 10**18, SOLVER, pair[0], 5000)
                self.assertEqual(check.status, "COUNTEREXAMPLE")
                self.assertEqual(check.witness, sample.tables)
            fixed = TableRowBounds(2, {}, integer_ranges={("events", "v"): (0, 0)})
            self.assertIsNone(lookup_difference(pair, fixed, SOLVER, pair[0], 5000))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinct_count_can_repeat_a_reference_to_one_key(self):
        def count(snapshot):
            group = snapshot.plan.nodes[-1]
            trait, = group.aggregates
            trait = replace(trait, function="count", output_type="Uint64", output_nullable=False, state=None)
            plan = replace(snapshot.plan, nodes=(*snapshot.plan.nodes[:-1], replace(group, aggregates=(trait,))))
            return replace(snapshot, plan=plan)

        pair = tuple(count(s) for s in _means("price"))
        sample, = lookup_samples(pair, 2)
        self.assertEqual(len(sample.tables["regions"]), 1)
        self.assertEqual([r["region"] for r in sample.tables["quotes"]], [1, 1])
        self.assertEqual(lookup_difference(pair, 2, SOLVER, pair[0], 5000).status, "COUNTEREXAMPLE")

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

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_unreferenced_lookup_row_or_extra_group_exposes_a_missing_key(self):
        for join, count, label in (("alabel", 3, "a"), ("ab", 4, "b")):
            with self.subTest(join=join):
                pair = _pair(secondary=join)
                sample = next(lookup_samples(pair, count))
                self.assertEqual(len(sample.tables["quotes"]), count)
                self.assertEqual(sample.tables["units"], [{"id": 1, "name": "a"}, {"id": 2, "name": label}])
                check = lookup_difference(pair, 10**18, SOLVER, pair[0], 5000)
                self.assertEqual(check.status, "COUNTEREXAMPLE")
                self.assertEqual(check.witness, sample.tables)
                limited = TableRowBounds(8, {"units": 1})
                self.assertIsNone(lookup_difference(pair, limited, SOLVER, pair[0], 5000))

    def test_partial_alternatives_visit_a_boundary(self):
        pair = _pair(partial=True)
        a, b, adjacent, triple = lookup_samples(pair, 4)
        self.assertIn({"id": 4, "zone": 8, "band": None}, a.tables["regions"] + b.tables["regions"])
        self.assertIn({"id": 4, "zone": 2, "band": 16}, a.tables["regions"] + b.tables["regions"])
        self.assertEqual(adjacent.tables["regions"], [
            {"id": 1, "zone": 4, "band": 5}, {"id": 2, "zone": 4, "band": 6},
        ])
        self.assertEqual(len(triple.tables["regions"]), 3)
        self.assertEqual(list(lookup_samples(pair, 3)), [adjacent, triple])
        self.assertEqual(list(lookup_samples(pair, 2)), [adjacent])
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
