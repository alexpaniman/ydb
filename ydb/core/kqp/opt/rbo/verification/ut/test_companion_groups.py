"""Bounds on pairs of groups that must coexist in one input bag."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds, resolve_table_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.group_cardinality import CompanionGroups, companion_groups
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.group_order import matching_group_orders
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, Join, JoinKey, Limit, Plan,
    Project, Projection, Scan, ScanColumn, Snapshot, Sort, SortOrder, Table, UniqueKey, VarianceStateType,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import input_cardinality_bound, proven_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_empty import total_empty_results
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.row_samples import witness_sample
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import replay_transformation_input
from .test_join import SOLVER


def _months(*, left="gt", right="gt", right_key="rbucket", other=2):
    table = Table("items", (Column("bucket", "Int32", False), Column("month", "Int32", False),
                            Column("v", "Int64", True)), ())
    scan = Scan("read", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
    variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
    group = Aggregate("groups", scan.id, ("bucket", "month"), (variance,), "undefined", False)
    nodes = [scan, group]
    zero = Expr("literal", result_type="Double", nullable=False, value=0)
    truth = Expr("literal", result_type="Bool", nullable=False, value=True)

    def col(name):
        return Expr("column", column=name)

    for side, month, test in (("l", 1, left), ("r", other, right)):
        binding = Project(side, group.id, tuple(Projection(side + k, col(k)) for k in ("bucket", "month", "s")), False)
        literal = Expr("literal", result_type="Int32", nullable=False, value=month)
        predicate = Expr("eq", (col(side + "month"), literal))
        if test:
            value = col(side + "s")
            if test == "fallback":
                # A non-strict comparison admits the chosen zero, even on a singleton.
                value = Expr("if", (predicate, zero, value), result_type="Double", nullable=True)
                test = "gte"
            predicate = Expr("and", (predicate, Expr(test, (value, zero))))
        nodes.extend((binding, Filter(side + "f", side, predicate)))
    keys = (JoinKey("lbucket", right_key),) if right_key else ()
    join = Join("pairs", "lf", "rf", "inner" if keys else "cross", keys, truth)
    plan = Plan((*nodes, join), join.id, ("ls", "rs"), ())
    before = Snapshot((table,), plan, semantic_mode=BINARY64_SEMANTIC_MODE)
    empty = Filter("none", join.id, replace(truth, value=False))
    return before, replace(before, plan=replace(plan, nodes=(*plan.nodes, empty), root=empty.id))


class CompanionGroupsTest(unittest.TestCase):
    def test_merge_of_split_counts_preserves_the_singleton_tie(self):
        from .test_logical_congruence import split_distinct_pair

        def sorted_pair(nullable, key="n"):
            _, split = split_distinct_pair(True, average=True, source_type="Int16")
            table, = split.tables
            k, x, v = table.columns
            table = replace(table, columns=(k, replace(x, nullable=nullable), v))
            for ascending in (False, True):
                by_count = Sort("sorted", split.plan.root, (SortOrder(key, ascending, ascending),), None, "undefined")
                plan = replace(split.plan, nodes=(*split.plan.nodes, by_count), root=by_count.id)
                yield replace(split, tables=(table,), plan=plan)

        for nullable in (False, True):
            a, b = sorted_pair(nullable)
            roots = (ValidatedPlan(a), ValidatedPlan(b))
            tied = matching_group_orders(*roots, 2)
            if nullable:
                self.assertIsNone(tied)
            else:
                self.assertEqual(dict(tied.check.facts)["reason"], "singleton_counts")
            self.assertIsNone(matching_group_orders(*roots, 3))
            self.assertEqual(witness_sample((a, b), 10**18), 3)
            if SOLVER:
                data = [{"k": 1, "x": 1, "v": 1}, {"k": 2, "x": None if nullable else 1, "v": 1}]
                if not nullable:
                    data.append({"k": 1, "x": 2, "v": 1})
                result = replay_transformation_input(a, b, len(data), SOLVER, {"t": data}, observation_snapshot=a)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        # A copied group key is not a count. Two groups can already differ.
        pair = tuple(map(ValidatedPlan, sorted_pair(False, "k")))
        self.assertIsNone(matching_group_orders(*pair, 2))

    def test_two_counts_differ_only_with_a_third_row_or_a_missing_value(self):
        def sorted_pair(nullable, distinct):
            fields = (Column("k", "Int32", False), Column("v", "Int64", nullable))
            scan = Scan("s", "T", tuple(ScanColumn(c.name, c.name) for c in fields), None, None)
            count = AggregateTrait("v", "count", "c", "Uint64", False, distinct, False)
            group = Aggregate("g", scan.id, ("k",), (count,), "undefined", False)
            for ascending in (False, True):
                order = (SortOrder("c", ascending, ascending),)
                sort = Sort("sorted", group.id, order, None, "undefined")
                yield Snapshot((Table("T", fields, ()),), Plan((scan, group, sort), sort.id, ("k", "c"), ()))

        for nullable in (False, True):
            for distinct in (False, True):
                a, b = sorted_pair(nullable, distinct)
                roots = (ValidatedPlan(a), ValidatedPlan(b))
                reason = matching_group_orders(*roots, 2)
                if nullable:
                    self.assertIsNone(reason)
                else:
                    self.assertEqual(dict(reason.check.facts)["reason"], "singleton_counts")
                self.assertIsNone(matching_group_orders(*roots, 3))
                self.assertEqual(witness_sample((a, b), 10**18), 3)
                self.assertEqual(witness_sample((a, a), 10**18), 2)
                self.assertIsNone(witness_sample((a, b), 3))
                if SOLVER:
                    rows = [{"k": 1, "v": 1}, {"k": 2, "v": None if nullable else 1}]
                    if not nullable:
                        rows.append({"k": 1, "v": 2})
                    result = replay_transformation_input(a, b, len(rows), SOLVER, {"T": rows},
                                                         observation_snapshot=a, timeout_ms=10000)
                    self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_two_values_of_the_sort_key_require_disjoint_pairs_only_on_a_shared_key(self):
        def sorted_pair(**options):
            base, _ = _months(**options)
            plan = base.plan
            for ascending in (True, False):
                order = (SortOrder("lbucket", ascending, ascending),)
                sort = Sort("sorted", plan.root, order, None, "undefined")
                output = Plan((*plan.nodes, sort), sort.id, ("lbucket", "rbucket"), ())
                yield ValidatedPlan(replace(base, plan=output))

        for key, needed in (("rbucket", 4), (None, 3)):
            with self.subTest(key=key):
                a, b = sorted_pair(left=None, right=None, right_key=key)
                check = matching_group_orders(a, b, needed - 1).check
                self.assertEqual(check.rule, "constant_group_sort_keys")
                self.assertEqual(dict(check.facts)["required_rows"], needed)
                self.assertIsNone(matching_group_orders(a, b, needed))
                if SOLVER:
                    values = [(1, 1), (2, 1), (1, 2), (2, 2)][:needed]
                    data = {"items": [{"bucket": k, "month": m, "v": 1} for k, m in values]}
                    result = replay_transformation_input(a.snapshot, b.snapshot, needed, SOLVER, data,
                                                          observation_snapshot=a.snapshot, timeout_ms=10000)
                    self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        a, b = sorted_pair()
        self.assertIsNotNone(matching_group_orders(a, b, 7))
        self.assertIsNone(matching_group_orders(a, b, 8))
        per_bucket = resolve_table_bounds(10**12, [], a.snapshot.tables, key_row_bounds=["items:bucket=4"])
        self.assertIsNone(matching_group_orders(a, b, per_bucket))
        # Matching the same month twice can reuse a group and its rows.
        self.assertIsNone(matching_group_orders(*sorted_pair(other=1), 7))

    def test_capacity_is_spent_separately_on_each_arm(self):
        for left, right, needed in (("gt", "gte", (2, 2)), ("gt", None, (2, 1)),
                                   ("fallback", "gt", (1, 2)), (None, None, (1, 1))):
            with self.subTest(left=left, right=right):
                a, b = _months(left=left, right=right)
                roots = (ValidatedPlan(a), ValidatedPlan(b))
                count = sum(needed)
                proof = total_empty_results(roots, count - 1)
                for side in proof.children:
                    reason, = side.children
                    self.assertEqual(reason.rule, "insufficient_group_inputs")
                    self.assertEqual(dict(reason.facts), {"group": "groups", "shared_keys": ("bucket",),
                                                         "left_minimum": needed[0], "right_minimum": needed[1],
                                                         "maximum_rows": count - 1})
                self.assertIsNone(total_empty_results(roots, count))
                if SOLVER:
                    rows = [{"month": i, "bucket": 3, "v": v}
                            for i, size in enumerate(needed, 1) for v in (-1, 3)[:size]]
                    result = replay_transformation_input(a, b, count, SOLVER, {"items": rows}, observation_snapshot=a)
                    self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    def test_same_month_can_reuse_rows(self):
        a, b = _months(other=1)
        self.assertIsNone(total_empty_results((ValidatedPlan(a), ValidatedPlan(b)), 2))
        if SOLVER:
            data = {"items": [{"month": 1, "bucket": 3, "v": v} for v in (-1, 3)]}
            self.assertEqual(replay_transformation_input(a, b, 2, SOLVER, data, observation_snapshot=a).status,
                             "COUNTEREXAMPLE")

    def test_companion_must_share_the_capped_grouping_fields(self):
        for right_key, expected in (("rbucket", "bag"), ("rmonth", None), (None, None)):
            snap, control = _months(right_key=right_key)
            bound = resolve_table_bounds(10**12, [], snap.tables, key_row_bounds=["items:bucket=4"])
            tighter = resolve_table_bounds(10**12, [], snap.tables, key_row_bounds=["items:bucket=3"])
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(right_key=right_key):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                    preserve_scan_order=False, schemas=(schemas, schemas)), expected)
                roots = (ValidatedPlan(snap), ValidatedPlan(control))
                self.assertEqual(total_empty_results(roots, tighter) is not None, right_key == "rbucket")
                self.assertIsNone(total_empty_results(roots, bound))

    def test_self_join_observes_distinct_variance_groups(self):
        table = Table("items", (Column("k", "Int32", False), Column("v", "Int64", True)), ())
        scan = Scan("read", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        variance = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        group = Aggregate("groups", scan.id, ("k",), (variance,), "undefined", False)

        def col(name):
            return Expr("column", column=name)

        one = Expr("literal", result_type="Int32", nullable=False, value=1)
        zero = Expr("literal", result_type="Double", nullable=False, value=0)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        for key, left_guard, right_guard, join_kind, bound, expected in (
            (2, None, None, "cross", 3, "bag"), (2, None, None, "cross", 4, None),
            (2, "positive", "positive", "cross", 4, "bag"), (2, "positive", "positive", "cross", 5, None),
            (1, "positive", "positive", "cross", 3, None), (2, "positive", None, "cross", 4, None),
            (2, "positive", "positive", "left", 3, None),
            (2, "alternative", "positive", "cross", 4, None), (2, "nan", "positive", "cross", 4, None),
            (2, "conditional", "positive", "cross", 4, None),
        ):
            nodes = [scan, group]
            for side, wanted, guard in (("l", 1, left_guard), ("r", key, right_guard)):
                binding = Project(side, group.id, tuple(Projection(side + k, col(k)) for k in ("k", "s")), True)
                predicate = Expr("eq", (col(side + "k"), replace(one, value=wanted)))
                s = col(side + "s")
                if guard:
                    check = Expr("gt", (s, zero))
                    if guard == "alternative":
                        check = Expr("or", (check, predicate))
                    elif guard == "nan":
                        check = Expr("is_nan_double", (s,), result_type="Bool", nullable=True)
                    elif guard == "conditional":
                        one_double = replace(zero, value=0x3ff0000000000000)
                        check = Expr("gt", (Expr("if", (predicate, one_double, s), result_type="Double", nullable=True), zero))
                    predicate = Expr("and", (predicate, check))
                nodes.extend((binding, Filter(side + "f", side, predicate)))
            join = Join("pairs", "lf", "rf", join_kind, (), truth)
            snap = Snapshot((table,), Plan((*nodes, join), join.id, ("ls", "rs"), ()), semantic_mode=BINARY64_SEMANTIC_MODE)
            schema = ValidatedPlan(snap).schemas
            with self.subTest(key=key, checks=(left_guard, right_guard), join=join_kind, bound=bound):
                self.assertEqual(proven_observation(snap, snap, before_evaluation=True, row_bound=bound,
                                                    preserve_scan_order=False, schemas=(schema, schema)), expected)
                self.assertIsNone(input_cardinality_bound(snap, group.id, bound, schema))
                if join_kind == "cross":
                    filters = [n for n in nodes if isinstance(n, Filter)]
                    post = Filter("selected_pairs", join.id, Expr("and", tuple(f.predicate for f in filters)))
                    base = tuple(n for n in nodes if not isinstance(n, Filter))
                    plan = replace(snap.plan, nodes=(*base, replace(join, left="l", right="r"), post), root=post.id)
                    above = replace(snap, plan=plan)
                    schema = ValidatedPlan(above).schemas
                    self.assertEqual(proven_observation(above, above, before_evaluation=True, row_bound=bound,
                                                        preserve_scan_order=False, schemas=(schema, schema)), expected)

    def test_deviation_search_leaves_room_for_the_other_group(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import average_limits

        fact = Table("items", (Column("k", "Int32", False), Column("day", "Int32", False),
                               Column("v", "Int64", True)), ())
        days = Table("days", (Column("id", "Int32", False), Column("month", "Int32", False)),
                     (UniqueKey(("id",), False),))
        tables = (fact, days)
        scans = [Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None) for t in tables]
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        zero = Expr("literal", result_type="Double", nullable=False, value=0)
        lookup = Join("lookup", "items", "days", "inner", (JoinKey("day", "id"),), truth)
        deviation = AggregateTrait("v", "stddev_samp", "s", "Double", True, False, False, VarianceStateType("Int64", True))
        group = Aggregate("groups", lookup.id, ("k", "month"), (deviation,), "undefined", False)

        def col(name):
            return Expr("column", column=name)

        # Two months with a positive deviation require four rows. With no
        # singleton check the partner needs one row. Without the key equality
        # its rows need not count toward the same cap.
        for positive, same_key, expected in ((True, True, 4), (False, True, 3), (True, False, 2)):
            nodes = [*scans, lookup, group]
            for side, month in (("l", 1), ("r", 2)):
                names = tuple(Projection(side + k, col(k)) for k in ("k", "month", "s"))
                literal = Expr("literal", result_type="Int32", nullable=False, value=month)
                predicate = Expr("eq", (col(side + "month"), literal))
                if positive:
                    predicate = Expr("and", (predicate, Expr("gt", (col(side + "s"), zero))))
                nodes.extend((Project(side, group.id, names, False), Filter(side + "f", side, predicate)))
            keys = (JoinKey("lk", "rk"),) if same_key else ()
            join = Join("pairs", "lf", "rf", "inner" if keys else "cross", keys, truth)
            plan = Plan((*nodes, join), join.id, ("ls", "rs"), ())
            snap = Snapshot(tables, plan, semantic_mode=BINARY64_SEMANTIC_MODE)
            schemas = ValidatedPlan(snap).schemas

            def prove(candidate):
                if proven_observation(snap, snap, before_evaluation=True, row_bound=candidate,
                                      preserve_scan_order=False, schemas=(schemas, schemas)) == "bag":
                    return candidate

            with self.subTest(positive=positive, same_key=same_key):
                proof = average_limits.first_proof((snap,), TableRowBounds(10**12, {}), prove)
                cap, = proof["key_rows"].key_row_bounds
                self.assertEqual((cap.table, cap.columns, cap.maximum), ("items", ("k",), expected))

    def test_self_join_group_predicates_must_precede_selection(self):
        table = Table("items", (Column("k", "Int32", True),), ())
        scan = Scan("read", table.name, (ScanColumn("k", "k"),), None, None)
        group = Aggregate("groups", scan.id, ("k",), (), "undefined", False)
        aliases = tuple(Project(name, group.id, (Projection(name, Expr("column", column="k")),), False)
                        for name in ("left_key", "right_key"))
        terms = tuple(Expr("eq", (Expr("column", column=n.id),
                                  Expr("literal", result_type="Int32", nullable=False, value=i)))
                      for i, n in enumerate(aliases))
        predicate = Expr("and", terms)
        join = Join("pairs", aliases[0].id, aliases[1].id, "cross", (),
                    Expr("literal", result_type="Bool", nullable=False, value=True))
        take = Expr("literal", result_type="Uint64", nullable=False, value=1)
        for filter_first in (True, False):
            only = Limit("take", "match" if filter_first else join.id, take, None, "undefined")
            match = Filter("match", join.id if filter_first else only.id, predicate)
            tail = (match, only) if filter_first else (only, match)
            plan = Plan((scan, group, *aliases, join, *tail), tail[-1].id, ("left_key",), ())
            schemas = ValidatedPlan(Snapshot((table,), plan)).schemas
            with self.subTest(filter_first=filter_first):
                self.assertEqual(companion_groups(plan, plan.node_map(), schemas),
                                 CompanionGroups(group, frozenset(), (1, 1)) if filter_first else None)
