"""Look up two groups of measurements and replay the resulting examples."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli, floating
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds, resolve_table_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.floating_replay import DEVIATION_PAIR, UNIT_COEFFICIENT_PAIR
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.group_padding import grouped_padding_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Join, JoinKey, Limit, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Sort, SortOrder, Table, UniqueKey,
    VarianceStateType,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_empty import total_empty_results
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_samples import lookup_samples
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_transformation_pair_problem, replay_transformation_input,
)
from .test_join import SOLVER


_TRUE = Expr("literal", result_type="Bool", value=True, nullable=False)


def _col(name):
    return Expr("column", column=name)


def _pair(change):
    def keyed(name, key, *columns):
        fields = tuple(Column(k, "Int32", False) for k in (key, *columns))
        return Table(name, fields, (UniqueKey((key,), False),), primary_key=(key,))

    readings = keyed("readings", "point", "device")
    keys = ("point", "device")
    readings = replace(readings, columns=(*readings.columns, Column("v", "Int64", True)),
                       unique_keys=(UniqueKey(keys, False),), primary_key=keys)
    tables = (readings, keyed("points", "id", "period", "year"), keyed("devices", "unit"))
    nodes = [Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None) for t in tables]

    def equal(name, value):
        literal = Expr("literal", result_type="Int32", value=value, nullable=False)
        return Expr("eq", (_col(name), literal))

    nodes.extend((
        Filter("where", "points", equal("year", 2001)),
        Join("time", "readings", "where", "inner", (JoinKey("point", "id"),), _TRUE),
        Join("source", "time", "devices", "inner", (JoinKey("device", "unit"),), _TRUE),
    ))
    deviation = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
    mean = AggregateTrait("v", "avg", "m", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE)
    nodes.append(Aggregate("stats", "source", ("period", "unit"), (deviation, mean), "undefined", False))
    ratio = Expr("div", (_col("s"), _col("m")), result_type="Double", nullable=True)
    one = Expr("literal", result_type="Double", value=floating.exact_bits(1.).atom, nullable=False)
    nodes.append(Filter("cut", "stats", Expr("gt", (ratio, one))))
    for side, period in (("l", 8), ("r", 13)):
        columns = tuple(Projection(side + k, _col(k)) for k in ("period", "unit", "m"))
        nodes.append(Project(side, "cut", columns, False))
        nodes.append(Filter(side + "f", side, equal(side + "period", period)))
    nodes.append(Join("pair", "lf", "rf", "inner", (JoinKey("lunit", "runit"),), _TRUE))
    if change == "order":
        nodes.append(Sort("order", "pair", (SortOrder("lunit", True, True),), None, "undefined"))
    plan = Plan(tuple(nodes), nodes[-1].id, ("lunit", "lm", "rm"), ())
    base = Snapshot(tables, plan, semantic_mode=BINARY64_SEMANTIC_MODE)

    def edit(n):
        if n.id != change:
            return n
        if n.id == "cut":
            return replace(n, predicate=replace(n.predicate, kind="gte"))
        if n.id == "stats":
            return replace(n, aggregates=(deviation, replace(mean, distinct=True)))
        if n.id == "order":
            return replace(n, order=(SortOrder("lunit", False, False),))
        return replace(n, predicate=_TRUE) if isinstance(n, Filter) else replace(n, keys=())

    return base, replace(base, plan=replace(plan, nodes=tuple(map(edit, nodes))))


def _padding_pair(*, reverse=False, both=True, optional=True, barrier=False):
    """The grouping key comes from the unpreserved side of the final lookup."""
    base, _ = _pair("time")
    readings, points, devices = base.tables
    fields = tuple(replace(c, nullable=optional) if c.name == "period" else c for c in points.columns)
    tables = (readings, replace(points, columns=fields), devices)
    raw = base.plan.node_map()
    source = replace(raw["source"], left="readings")
    link = replace(raw["time"], left="source")
    if reverse:
        link = replace(link, left="where", right="source", keys=(JoinKey("id", "point"),))
    for kind in ("inner", "right" if reverse else "left"):
        nodes = [raw[k] for k in ("readings", "points", "devices", "where")]
        nodes.extend((source, replace(link, kind=kind), replace(raw["stats"], input="time"), raw["cut"], raw["l"]))
        left = raw["lf"]
        if not both:
            left = replace(left, predicate=_TRUE)
        if barrier:
            take = Expr("literal", result_type="Uint64", value=1, nullable=False)
            nodes.append(Limit("pick", "l", take, None, "undefined"))
            left = replace(left, input="pick")
        nodes.extend((left, raw["r"], raw["rf"], raw["pair"]))
        yield replace(base, tables=tables, plan=replace(base.plan, nodes=tuple(nodes)))


def _before_group(*, reverse=False, null_safe=False, shared=False, checked=False, field="year"):
    base, _ = _pair("time")
    raw = base.plan.node_map()
    tables = (*base.tables[:2], Table("devices", (Column("unit", "Int32", True),), ()))
    for kind in ("inner", "right" if reverse else "left"):
        nodes = [raw[k] for k in ("readings", "points", "devices", "where")]
        link = replace(raw["time"], kind=kind)
        if reverse:
            link = replace(link, left="where", right="readings", keys=(JoinKey("id", "point"),))
        aux = Project("aux", "time" if shared else "readings",
                      (Projection("copy", _col("v"), error_on_null=checked, require_total=checked),), False)
        cross = Join("pairs", "time", "aux", "cross", (), _TRUE)
        key = JoinKey(field, "unit", equal_nulls=null_safe)
        guard = Join("keep", "pairs", "devices", "inner", (key,), _TRUE)
        if reverse:
            guard = replace(guard, left="devices", right="pairs",
                            keys=(replace(key, left=key.right, right=key.left),))
        group = replace(raw["stats"], input="keep", keys=("device",))
        nodes.extend((link, aux, cross, guard, group))
        yield replace(base, tables=tables, plan=Plan(tuple(nodes), group.id, ("device", "s", "m"), ()))


def _filtered_average(*, reverse=False, both_unique=False, direct=False, accept_padding=False):
    """Select matched rows before a mean requiring the original traversal."""
    base, _ = _pair("time")
    raw = base.plan.node_map()
    data, points = base.tables[:2]
    if both_unique:
        data = replace(data, primary_key=("point",), unique_keys=(UniqueKey(("point",), False),))
    for kind in ("inner", "right" if reverse else "left"):
        nodes = [raw["readings"], raw["points"]]
        if not direct:
            nodes.append(raw["where"])
        lookup = nodes[-1].id
        if reverse:
            link = Join("time", lookup, "readings", kind, (JoinKey("id", "point"),), _TRUE)
        else:
            link = Join("time", "readings", lookup, kind, (JoinKey("point", "id"),), _TRUE)
        one = Expr("literal", result_type="Int32", value=1, nullable=False)
        test = Expr("in", (_col("period"), one, replace(one, value=2)))
        if accept_padding:
            test = Expr("or", (test, Expr("exists", (_col("device"),))))
        keep = Filter("keep", "time", test)
        group = replace(raw["stats"], input=keep.id, keys=("device",), aggregates=(raw["stats"].aggregates[1],))
        nodes.extend((link, keep, group))
        yield replace(base, tables=(data, points), plan=Plan(tuple(nodes), group.id, ("device", "m"), ()))


class GroupPaddingTest(unittest.TestCase):
    def test_strict_filter_discards_interleaved_padding_without_reordering_the_matches(self):
        for reverse in (False, True):
            for direct in (False, True):
                a, b = map(ValidatedPlan, _filtered_average(reverse=reverse, direct=direct))
                for pair in ((a, b), (b, a)):
                    result = grouped_padding_match(*pair, 10**18)
                    self.assertIsNotNone(result)
                    check, _ = result.check.children
                    self.assertEqual(dict(check.facts)["null_keys"], ("period",))
                    self.assertEqual(dict(check.facts)["order"], "matched visits")

    def test_discarding_misses_is_insufficient_when_the_probe_side_changes(self):
        # The RIGHT join looks up the left key. The INNER join prefers
        # the right key when both ports are unique.
        a, b = map(ValidatedPlan, _filtered_average(reverse=True, both_unique=True))
        self.assertIsNone(grouped_padding_match(a, b, 10**18))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_a_filter_with_an_accepting_disjunct_exposes_padding(self):
        data = {"readings": [{"point": 1, "device": 1, "v": 1}], "points": []}
        for reverse in (False, True):
            a, b = _filtered_average(reverse=reverse, accept_padding=True)
            self.assertIsNone(grouped_padding_match(ValidatedPlan(a), ValidatedPlan(b), 10**18))
            checked = replay_transformation_input(a, b, 1, SOLVER, data, observation_snapshot=a)
            self.assertEqual(checked.status, "COUNTEREXAMPLE", checked.reason)

    def test_strict_inner_reader_discards_every_extra_pair_before_reduction(self):
        for reverse in (False, True):
            a, b = map(ValidatedPlan, _before_group(reverse=reverse))
            for pair in ((a, b), (b, a)):
                proof = grouped_padding_match(*pair, 10**18)
                self.assertEqual(proof.observation, "bag")
                check, _ = proof.check.children
                self.assertEqual(check.rule, "padding_rejected_before_group")
                self.assertEqual(dict(check.facts)["null_keys"], ("year",))
                self.assertEqual(dict(check.facts)["order"], "any permutation")

    def test_rejection_requires_private_total_path_and_strict_padded_key(self):
        for change in ({"shared": True}, {"checked": True}, {"null_safe": True}, {"field": "device"}):
            with self.subTest(**change):
                a, b = map(ValidatedPlan, _before_group(**change))
                self.assertIsNone(grouped_padding_match(a, b, 2))
        a, b = _before_group()
        nodes = tuple(replace(n, keys=(JoinKey("id", "unit"),)) if n.id == "keep" else n
                      for n in b.plan.nodes)
        changed = replace(b, plan=replace(b.plan, nodes=nodes))
        self.assertIsNone(grouped_padding_match(ValidatedPlan(a), ValidatedPlan(changed), 2))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_null_safe_reader_keeps_the_unmatched_row(self):
        data = {"readings": [{"point": 1, "device": 1, "v": 1}], "points": [], "devices": [{"unit": None}]}
        for reverse in (False, True):
            a, b = _before_group(reverse=reverse, null_safe=True)
            proof = build_transformation_pair_problem(a, b, 1, observation_snapshot=a, structural_only=True)
            self.assertFalse(proof and proof.unconditional_certificate)
            check = replay_transformation_input(a, b, 1, SOLVER, data, observation_snapshot=a, timeout_ms=10000)
            self.assertEqual(check.status, "COUNTEREXAMPLE", check.reason)

    def test_every_consumer_rejects_the_padded_group(self):
        for reverse in (True, False):
            a, b = map(ValidatedPlan, _padding_pair(reverse=reverse))
            for pair in ((a, b), (b, a)):
                result = grouped_padding_match(*pair, 10**18)
                self.assertEqual(result.observation, "bag")
                check, _ = result.check.children
                self.assertEqual(check.rule, "unobserved_padded_groups")
                self.assertEqual(dict(check.facts)["null_keys"], ("period",))
                self.assertIsNone(grouped_padding_match(*pair, 1 << 64))

    def test_unfiltered_use_early_selection_and_changed_carrier_block_the_proof(self):
        for option in ({"both": False}, {"barrier": True}, {"optional": False}):
            with self.subTest(**option):
                a, b = map(ValidatedPlan, _padding_pair(**option))
                self.assertIsNone(grouped_padding_match(a, b, 100))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_one_unfiltered_branch_exposes_the_padded_group(self):
        data = {
            "points": [{"id": i, "period": 13, "year": 2001} for i in (1, 2)],
            "readings": [{"point": i, "device": 1, "v": v} for i, v in enumerate(DEVIATION_PAIR * 2, 1)],
            "devices": [{"unit": 1}],
        }
        for reverse in (True, False):
            a, b = _padding_pair(both=False, reverse=reverse)
            proof = build_transformation_pair_problem(a, b, 4, observation_snapshot=a, structural_only=True)
            self.assertFalse(proof and proof.unconditional_certificate)
            check = replay_transformation_input(a, b, 4, SOLVER, data, observation_snapshot=a, timeout_ms=10000)
            self.assertEqual(check.status, "COUNTEREXAMPLE", check.reason)


class DeviationSamplesTest(unittest.TestCase):
    def test_singleton_cut_applies_even_when_one_group_can_supply_both_arms(self):
        for removed in ("lf", "rf"):
            roots = tuple(map(ValidatedPlan, _pair(removed)))
            proof = total_empty_results(roots, 1)
            reason, = proof.children[1].children
            self.assertEqual(reason.rule, "singleton_group_rejected")
            self.assertEqual(dict(reason.facts), {"filter": "cut", "group": "stats", "maximum_rows": 1})
            self.assertIsNone(total_empty_results(roots, 2))
            one = resolve_table_bounds(10**12, [], roots[0].snapshot.tables, key_row_bounds=["readings:device=1"])
            self.assertIsNotNone(total_empty_results(roots, one))

    def test_a_conditional_can_accept_a_single_measurement(self):
        a, b = _pair("lf")
        zero = Expr("literal", result_type="Double", value=0, nullable=False)
        ratio = b.plan.node_map()["cut"].predicate.args[0]
        value = Expr("if", (_TRUE, zero, ratio), result_type="Double", nullable=True)

        def threshold(kind):
            nodes = tuple(replace(n, predicate=Expr(kind, (value, zero))) if n.id == "cut" else n
                          for n in b.plan.nodes)
            return replace(b, plan=replace(b.plan, nodes=nodes))

        self.assertIsNotNone(total_empty_results((ValidatedPlan(a), ValidatedPlan(threshold("gt"))), 1))
        admitted = threshold("gte")
        self.assertIsNone(total_empty_results((ValidatedPlan(a), ValidatedPlan(admitted)), 1))
        if SOLVER:
            data = {"readings": [{"point": 1, "device": 1, "v": 2}], "devices": [{"unit": 1}],
                    "points": [{"id": 1, "year": 2001, "period": 13}]}
            result = replay_transformation_input(a, admitted, 1, SOLVER, data, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_unequal_frequency_and_reversed_group_order(self):
        for change, needed in (("stats", 5), ("order", 8)):
            with self.subTest(change=change):
                pair = _pair(change)
                sample = next(lookup_samples(pair, 10**18))
                self.assertEqual(len(sample.tables["readings"]), needed)
                smaller = TableRowBounds(10**18, {"readings": needed - 1})
                self.assertNotIn(sample, lookup_samples(pair, smaller))
                for a, b in (pair, pair[::-1]):
                    checked = replay_transformation_input(a, b, sample.bound, SOLVER, sample.tables,
                                                          observation_snapshot=pair[0], timeout_ms=10000)
                    self.assertEqual(checked.status, "COUNTEREXAMPLE", checked.reason)
                    self.assertEqual(checked.witness, sample.tables)

    def test_each_observable_mean_has_only_two_contributors(self):
        a, b = _pair("stats")
        for bound in (4, 5):
            proof = build_transformation_pair_problem(a, b, bound, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof is not None and proof.unconditional_certificate, bound == 4)

    def test_group_labels_do_not_need_repeated_scans(self):
        for change, labels in (("lf", [13, 13]), ("rf", [8, 8]), ("time", [8, 13])):
            with self.subTest(change=change):
                pair = _pair(change)
                self.assertFalse(list(lookup_samples(pair, TableRowBounds(2, {"points": 1}))))
                sample = next(lookup_samples(pair, 2))
                self.assertEqual([r["period"] for r in sample.tables["points"]], labels)
                self.assertEqual([r["v"] for r in sample.tables["readings"]], list(DEVIATION_PAIR))
                if SOLVER:
                    checked = replay_transformation_input(*pair, sample.bound, SOLVER, sample.tables,
                                                          observation_snapshot=pair[0], timeout_ms=10000)
                    self.assertEqual(checked.status, "COUNTEREXAMPLE", checked.reason)

    def test_changed_keys_select_distinct_inputs(self):
        for change, expected in (("pair", [1, 1, 2, 2]), ("source", [2] * 4), ("where", [1] * 4)):
            with self.subTest(change=change):
                pair = _pair(change)
                sample = next(lookup_samples(pair, 4))
                self.assertEqual([r["device"] for r in sample.tables["readings"]], expected)
                self.assertEqual([r["unit"] for r in sample.tables["devices"]], [1, 2] if change == "pair" else [1])
                self.assertEqual({r["year"] for r in sample.tables["points"]}, {2002 if change == "where" else 2001})

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_rounded_coefficient_is_equal_on_both_visits_and_merge(self):
        a, b = _pair("cut")
        self.assertFalse(list(lookup_samples((a, b), 3)))
        sample = next(lookup_samples((a, b), 4))
        self.assertEqual([r["v"] for r in sample.tables["readings"]], [*DEVIATION_PAIR, *UNIT_COEFFICIENT_PAIR])
        options = ["a", "b", "--observation", "o", "--diagnostic-transformation-pair",
                   "--solver", str(SOLVER), "--rows", str(10**18), "--timeout-ms", "24000"]
        code, result = cli.run(options, native_loader=lambda path: (b if path.name == "b" else a, path.name))
        self.assertEqual((code, result["status"]), (1, "COUNTEREXAMPLE"), result)
        self.assertEqual(result["witness_method"], "binary64_ground_replay")
        self.assertEqual(result["witness_row_bound"], 4)
        self.assertEqual(result["witness"], sample.tables)
        check = replay_transformation_input(b, a, sample.bound, SOLVER, sample.tables,
                                            observation_snapshot=a, timeout_ms=10000)
        self.assertEqual(check.status, "COUNTEREXAMPLE", check.reason)
