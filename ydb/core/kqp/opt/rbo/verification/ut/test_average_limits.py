"""Recheck proposed AVG limits on the complete group before reporting them."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import average_limits, explanations
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound, TableRowBounds, resolve_table_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import moment_summary
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import VerificationError, build_transformation_pair_problem


BOUND = 10**18
MAXIMUM = (1 << 38) + 1


def average(*keys, filtered=False, pushed=False):
    fact = Table("sales", (Column("day", "Int64", False), Column("v", "Int64", True)), ())
    dates = Table("dates", (Column("id", "Int64", False), Column("month", "Int64", True)),
                  (UniqueKey(("id",), False),))
    read = Scan("read", "sales", (ScanColumn("day", "fk"), ScanColumn("v", "value")), None, None)
    fields = ScanColumn("id", "pk"), ScanColumn("month", "m")
    right = Scan("lookup", "dates", fields, None, None)
    nodes = [read, right]
    if filtered:
        month = Expr("column", column="m")

        def number(value):
            return Expr("literal", result_type="Int64", nullable=False, value=value)

        predicate = Expr("and", (Expr("gte", (month, number(1))), Expr("lt", (month, number(13)))))
        if pushed:
            nodes[-1] = replace(right, columns=fields[:1], predicate_columns=fields[1:], predicate=predicate)
        else:
            nodes.append(Filter("eligible", right.id, predicate))
    true = Expr("literal", result_type="Bool", nullable=False, value=True)
    join = Join("joined", read.id, nodes[-1].id, "inner", (JoinKey("fk", "pk"),), true)
    trait = AggregateTrait("value", "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE)
    group = Aggregate("avg", join.id, keys, (trait,), "undefined", False)
    return Snapshot((fact, dates), Plan((*nodes, join, group), group.id, (*keys, "mean"), ()),
                    semantic_mode=BINARY64_SEMANTIC_MODE)


class AverageLimitsTest(unittest.TestCase):
    def suggestions(self, snapshot, limits=TableRowBounds(BOUND, {})):
        plan = ValidatedPlan(snapshot)

        def check(candidate):
            summary = moment_summary(plan, snapshot.plan.nodes[-1], candidate)
            if summary is not None and not summary.unstable:
                return candidate

        return average_limits.first_proof((snapshot,), limits, check)

    def test_driver_group_can_limit_duplicates_instead_of_the_table(self):
        proofs = self.suggestions(average("fk"))
        self.assertEqual(proofs["integer_ranges"].caps, {"sales": MAXIMUM})
        local = proofs["key_rows"]
        self.assertEqual(local.caps, {})
        self.assertEqual(local.key_row_bounds, (KeyRowBound("sales", ("day",), MAXIMUM),))
        self.assertEqual(local.integer_ranges, {("sales", "v"): (-32768, 32768)})

    def test_filtered_lookup_scales_by_the_number_of_months(self):
        for pushed in (False, True):
            snap = average(filtered=True, pushed=pushed)
            local = self.suggestions(snap)["key_rows"]
            months, days = local.key_row_bounds
            self.assertEqual(months, KeyRowBound("dates", ("month",), 151348))
            self.assertEqual(days, KeyRowBound("sales", ("day",), MAXIMUM // (12 * months.maximum)))
            self.assertFalse(local.caps)
            more = replace(local, key_row_bounds=(months, replace(days, maximum=days.maximum + 1)))
            self.assertTrue(moment_summary(ValidatedPlan(snap), snap.plan.nodes[-1], more).unstable)

    def test_grouped_lookup_keeps_tighter_user_bounds(self):
        snap = average("m")
        for table, field in (("sales", "day"), ("dates", "month")):
            limits = resolve_table_bounds(BOUND, ["sales=10000000000000"], snap.tables,
                                          key_row_bounds=[f"{table}:{field}=32"])
            local = self.suggestions(snap, limits)["key_rows"]
            self.assertEqual(local.caps, limits.caps)
            self.assertIn(limits.key_row_bounds[0], local.key_row_bounds)
            self.assertCountEqual([k.maximum for k in local.key_row_bounds], [32, MAXIMUM // 32])

    def test_global_average_without_a_filter_has_no_local_key_cap(self):
        self.assertEqual(set(self.suggestions(average())), {"integer_ranges"})

    def test_mixed_decimal_and_integer_average_keeps_both_proofs(self):
        def mixed(pushed):
            snap = average(filtered=True, pushed=pushed)
            fact, dates = snap.tables
            fact = replace(fact, columns=(*fact.columns, Column("price", "Decimal(7,2)", True)))
            read, *body, group = snap.plan.nodes
            read = replace(read, columns=(*read.columns, ScanColumn("price", "price")))
            state = AverageStateType("Decimal(35,2)", "Uint64", True)
            cost = AggregateTrait("price", "avg", "cost", "Decimal(7,2)", True, False, False, state)
            group = replace(group, aggregates=(*group.aggregates, cost))
            return replace(snap, tables=(fact, dates), plan=Plan((read, *body, group), group.id, ("mean", "cost"), ()))

        a, b = mixed(False), mixed(True)
        limits = resolve_table_bounds(BOUND, [], a.tables, integer_ranges=["sales.v=-32768..32768"],
                                      key_row_bounds=["dates:month=31"])
        with self.assertRaises(VerificationError) as failure:
            build_transformation_pair_problem(a, b, limits, 5000, observation_snapshot=a)
        report = explanations.pair_limit_diagnostic(failure.exception, (a, b), a, limits, 5000, "unused", ())
        self.assertEqual((report["status"], report["row_bound"]), ("UNKNOWN", BOUND))
        proofs = report["restricted_proofs"]
        self.assertEqual(proofs["uniform_rows"]["row_bound"], 2)
        self.assertEqual(proofs["key_rows"]["replay_bounds"], [
            f"--rows={BOUND}", "--integer-range=sales.v=-32768..32768",
            "--max-key-rows=dates:month=31", "--max-key-rows=sales:day=738919104",
        ])

    def test_a_failed_second_proof_leaves_only_the_table_cap(self):
        tried = []

        def prove(candidate):
            tried.append(candidate)
            return candidate if candidate.caps else None

        proofs = average_limits.first_proof((average("m"),), TableRowBounds(BOUND, {}), prove)
        self.assertEqual(len(tried), 2)
        self.assertEqual(proofs, {"integer_ranges": tried[0]})

    def test_recheck_the_complete_rewrite_with_the_actual_filters(self):
        first, second = average(filtered=True), average(filtered=True, pushed=True)
        nodes = second.plan.node_map()
        scan = nodes["lookup"]
        nodes[scan.id] = replace(scan, predicate=scan.predicate.args[0])
        changed = replace(second, plan=replace(second.plan, nodes=tuple(nodes.values())))
        for a, b in ((first, second), (second, first)):
            proofs = average_limits.restricted_proof(a, b, first, BOUND, 5000, "unused", ())
            self.assertEqual(proofs["key_rows"]["replay_bounds"], [
                f"--rows={BOUND}", "--integer-range=sales.v=-32768..32768",
                "--max-key-rows=dates:month=151348", "--max-key-rows=sales:day=151349",
            ])
        self.assertIsNone(average_limits.restricted_proof(first, changed, first, BOUND, 5000, "unused", ()))
