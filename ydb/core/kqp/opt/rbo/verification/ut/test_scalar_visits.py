"""Compare the ordered SUM inputs of scalar filters with explicit rows."""

import subprocess
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import analysis, evaluation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier import relation, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, Column, Expr, Join, JoinKey, Project, Scan, ScanColumn, Table, UnionAll, UnionInput, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.global_scalar import guarded_logical_bags, producer_guarded_bags
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.outcomes import GuardKind, ScalarGuard
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.projection_congruence import projected_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_rules import copy_column
from .test_join import SOLVER
from .test_lookup_reduction import boolean, change, col
from .test_physical_congruence import checked_range_pair, range_subplans, sum_after_filter


def products(*, unique=False, fused=True, distinct=False):
    """Keep probes with a matching key and a value above the scalar threshold."""
    attached, _ = checked_range_pair(single=True)
    many = Table("many", (Column("fk", "Int64", False),), ())
    read = Scan("many", "many", (ScanColumn("fk", "fk"),), None, None)
    equal = Expr("eq", (col("fk"), col("p")))

    def build(source, inlined):
        source = sum_after_filter(source)
        values, probe = source.tables
        if unique:
            probe = replace(probe, unique_keys=(UniqueKey(("v",), False),))
        nodes = source.plan.node_map()
        if distinct:
            nodes["copy"] = replace(nodes["probe"], id="copy")
            fields = ("p", "amount")
            arms = tuple(UnionInput(key, fields) for key in ("probe", "copy"))
            nodes["both"] = UnionAll("both", arms, fields, False)
            nodes["keys"] = Aggregate("keys", "both", fields, (), "undefined", False)
        seed = "keys" if distinct else "probe"
        nodes[read.id] = read
        where = nodes["range"]
        if inlined and fused:
            nodes["pairs"] = Join("pairs", seed, read.id, "inner", (JoinKey("p", "fk"),), boolean(True))
            nodes["range"] = Join("range", "pairs", "lo", "inner", (), where.predicate)
            del nodes["lower"]
        else:
            nodes["pairs"] = Join("pairs", seed, read.id, "cross", (), boolean(True))
            if inlined:
                nodes["lower"] = replace(nodes["lower"], left="pairs")
            nodes["range"] = replace(where, input="lower" if inlined else "pairs",
                                     predicate=Expr("and", (equal, where.predicate)))
        return replace(source, tables=(values, probe, many), plan=replace(source.plan, nodes=tuple(nodes.values())))

    return build(range_subplans(attached), False), build(attached, True)


def ordered_difference(pair, compact):
    script = smt.Script(10000)
    db = relation.Database(pair[0], TableRowBounds(2, {"values": 1}), script, logical_key_compaction=compact)
    scalar = Encoder(script)
    guards = []

    def amounts(snapshot, side):
        context = analysis.analyze_snapshot(snapshot)
        observer = evaluation.required_totality_observer(context, side, script, guards)
        evaluator = relation.Evaluator(snapshot, db, scalar, project_input_observer=observer,
                                       choice_scope=side + ":logical", _context=context)
        outcome, = evaluator.node("range").outcomes
        rows = tuple(replace(row, values={"amount": row.values["amount"]}) for row in outcome.relation.rows)
        column = evaluator.schemas["range"]["amount"]
        return relation.Relation((column,), rows, sequence=True)

    same = relation.sequence_equal(amounts(pair[0], "before"), amounts(pair[1], "after"), scalar)
    script.assert_term(smt.and_(smt.not_(same), *(smt.not_(g.predicate) for g in guards)))
    result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                            timeout=20, check=True)
    return result.stdout.strip()


def projected_product(kind, aliases=(), *, right_key=False, reduction=True):
    """A SUM over a join with optional duplicate aliases of its left key."""
    source, _ = products(unique=True, fused=False)
    values, probe, many = source.tables
    if right_key:
        many = replace(many, unique_keys=(UniqueKey(("fk",), False),))
    nodes = source.plan.node_map()
    reads = (nodes["probe"], nodes["many"])
    if aliases:
        copies = tuple(copy_column(name, "p") for name in aliases)
        reads += (Project("map", "probe", (*copies, copy_column("amount", "amount")), True),)
    left = "map" if aliases else "probe"
    if kind == "cross":
        join = replace(nodes["pairs"], left=left)
        predicate = Expr("eq", (col("p"), col("fk")))
    else:
        join = Join("pairs", left, "many", kind, (JoinKey("x", "fk"),), boolean(True))
        predicate = boolean(True)
    where = replace(nodes["range"], predicate=predicate)
    plan = replace(source.plan, nodes=(*reads, join, where, nodes["sum_amount"]), subplans=())
    if not reduction:
        plan = replace(plan, nodes=plan.nodes[:-1], root=where.id, output=("amount",))
    return replace(source, plan=plan, tables=(values, probe, many))


@unittest.skipUnless(SOLVER, "requires Z3")
class GuardedExtremaTest(unittest.TestCase):
    @staticmethod
    def pair(**changes):
        snapshot, _ = checked_range_pair()
        count, value = snapshot.plan.node_map()["lo_total"].aggregates
        count = replace(count, **changes)
        return tuple(change(snapshot, "lo_total", aggregates=(count, replace(value, function=op)))
                     for op in ("min", "max"))

    def test_only_the_semantic_mismatch_is_discharged(self):
        pair = self.pair()
        for a, b in (pair, pair[::-1]):
            problem = verify.build_transformation_pair_problem(a, b, 2, observation_snapshot=a)
            guards = [branch.scalar_guard for branch in problem.soundness_exclusions]
            self.assertCountEqual(guards, [ScalarGuard(side, node) for side in ("before", "after")
                                           for node in ("lo", "hi")])
            result = verify.solve(problem, SOLVER)
            self.assertEqual(result.status, "UNKNOWN")
            self.assertEqual(result.in_domain_proof_method, "logical_guarded_congruence")
            self.assertIn("scalar subquery cardinality", result.reason)

    def test_only_full_producer_counts_can_force_a_singleton(self):
        a, b = map(ValidatedPlan, self.pair())
        guards = [ScalarGuard(side, node) for side in ("before", "after") for node in ("lo", "hi")]
        self.assertTrue(producer_guarded_bags(a, b, 10**18, guards))
        self.assertFalse(producer_guarded_bags(a, b, 1 << 64, guards))
        self.assertFalse(producer_guarded_bags(a, b, 2, guards[:2]))
        for kind in (GuardKind.UNPROBED, GuardKind.UNREAD_PAGE):
            self.assertFalse(producer_guarded_bags(a, b, 2, [replace(g, kind=kind) for g in guards]))
        self.assertFalse(guarded_logical_bags(a, b, 2, {(g.side, g.node) for g in guards}))
        left, right = map(ValidatedPlan, self.pair(input="k"))
        self.assertFalse(producer_guarded_bags(left, right, 2, guards))

    def test_count_distinct_one_admits_two_different_values(self):
        def distinct_upper(snapshot):
            count, value = snapshot.plan.node_map()["hi_total"].aggregates
            return change(snapshot, "hi_total", aggregates=(replace(count, distinct=True), value))

        a, b = map(distinct_upper, self.pair(distinct=True))
        problem = verify.build_transformation_pair_problem(a, b, 2, observation_snapshot=a)
        self.assertIsNone(problem.proof_method)
        self.assertEqual(verify.solve(problem, SOLVER).status, "COUNTEREXAMPLE")


class ScalarVisitsTest(unittest.TestCase):
    def check_guarded(self, pair, expected):
        a, b = map(ValidatedPlan, pair)
        for left, right, side in ((a, b, "after"), (b, a, "before")):
            self.assertEqual(guarded_logical_bags(left, right, 10**18, {(side, "lo")}), expected)
            proof = verify.build_transformation_pair_problem(
                left.snapshot, right.snapshot, TableRowBounds(10**18, {"values": 1}),
                observation_snapshot=pair[0], structural_only=True)
            self.assertEqual(proof is not None, expected)

    def test_inlining_can_enable_a_swap_of_the_first_two_scans(self):
        # A subquery on the original filter disables delayed factoring.
        # Once inlined the row evaluator can probe the unique left
        # scan once per right row, reversing the additions to SUM.
        pair = products(unique=True, fused=False)
        self.check_guarded(pair, False)
        for compact in (False, True):
            self.assertEqual(ordered_difference(pair, compact), "sat")

    def test_inner_join_can_reverse_the_visits_during_compaction(self):
        pair = products(unique=True)
        self.check_guarded(pair, False)
        self.assertEqual(ordered_difference(pair, False), "unsat")
        self.assertEqual(ordered_difference(pair, True), "sat")

    def test_scheduled_lookup_keeps_its_prefix_with_a_different_propagated_key(self):
        # Decimal storage uniqueness allows a direct lookup. The general
        # key propagation rule sees only the integer key on the left.
        def by_fee(source):
            values, probe, many = source.tables
            many = replace(many, columns=(*many.columns, Column("fee", "Decimal(34,2)", False)),
                           unique_keys=(UniqueKey(("fee",), False),))
            nodes = source.plan.node_map()
            scan = nodes["many"]
            nodes["many"] = replace(scan, columns=(*scan.columns, ScanColumn("fee", "fee")))
            copies = tuple(copy_column(k, k) for k in ("p", "other", "amount"))
            nodes["base"] = Project("base", "probe", copies, True)
            nodes["pairs"] = replace(nodes["pairs"], left="base")
            pred = nodes["range"].predicate
            test = Expr("eq", (col("other"), col("fee")))
            nodes["range"] = replace(nodes["range"], predicate=replace(pred, args=(*pred.args, test)))
            return replace(source, tables=(values, probe, many), plan=replace(source.plan, nodes=tuple(nodes.values())))

        pair = tuple(map(by_fee, products(unique=True, fused=False)))
        self.check_guarded(pair, True)
        for compact in (False, True):
            self.assertEqual(ordered_difference(pair, compact), "unsat")

    def test_scalar_filter_retains_order_with_two_direct_unique_scans(self):
        pair = []
        for source in products(unique=True, fused=False):
            values, probe, many = source.tables
            many = replace(many, unique_keys=(UniqueKey(("fk",), False),))
            pair.append(replace(source, tables=(values, probe, many)))
        self.check_guarded(pair, True)
        for compact in (False, True):
            self.assertEqual(ordered_difference(pair, compact), "unsat")

    def test_hiding_a_scan_preserves_the_bag_but_can_reorder_sum_inputs(self):
        for reduction in (False, True):
            pair = tuple(projected_product("cross", names, reduction=reduction) for names in ((), ("p",)))
            for compact in (False, True):
                self.assertEqual(ordered_difference(pair, compact), "sat")
            expected = None if reduction else "bag"
            self.assertEqual(projected_observation(*map(ValidatedPlan, pair)), expected)
            if reduction:
                for a, b in (pair, pair[::-1]):
                    self.assertIsNone(verify.build_transformation_pair_problem(
                        a, b, 10**18, observation_snapshot=a, structural_only=True))

    def test_reordering_duplicate_aliases_preserves_the_compact_lookup_side(self):
        for kind in ("inner", "right"):
            for right_key in (False, True):
                with self.subTest(kind=kind, right_key=right_key):
                    pair = tuple(projected_product(kind, names, right_key=right_key)
                                 for names in (("x", "y"), ("y", "x")))
                    for compact in (False, True):
                        self.assertEqual(ordered_difference(pair, compact), "unsat")
                    self.assertEqual(projected_observation(*map(ValidatedPlan, pair)), "bag")

    def test_outer_lookup_can_interleave_a_miss_before_a_match(self):
        source = projected_product("left", ("x", "y"), right_key=True)
        nodes = source.plan.node_map()
        nodes["right_map"] = Project("right_map", "many", (copy_column("fk", "fk"),), True)
        nodes["pairs"] = replace(nodes["pairs"], right="right_map")
        mapped = replace(source, plan=replace(source.plan, nodes=tuple(nodes.values())))
        pair = source, mapped
        # A direct lookup visits the probes in order. With propagation
        # disabled the map forces all matches to precede every miss.
        self.assertEqual(ordered_difference(pair, False), "sat")
        self.assertEqual(ordered_difference(pair, True), "unsat")
        self.assertIsNone(projected_observation(*map(ValidatedPlan, pair)))

    def test_another_integer_column_does_not_cover_the_key(self):
        source = projected_product("inner", ("y", "x"))
        values, probe, many = source.tables
        probe = replace(probe, columns=(*probe.columns, Column("alt", "Int64", False)))
        scan = source.plan.node_map()["probe"]
        source = change(replace(source, tables=(values, probe, many)), "probe",
                        columns=(*scan.columns, ScanColumn("alt", "alt")))
        columns = source.plan.node_map()["map"].columns
        wrong = change(source, "map", columns=(columns[0], copy_column("x", "alt"), columns[2]))
        for compact in (False, True):
            self.assertEqual(ordered_difference((source, wrong), compact), "sat")
        self.assertIsNone(projected_observation(ValidatedPlan(source), ValidatedPlan(wrong)))

        # Comparing the non-key can give four matches even though the
        # projected key is unique. Only its exact copy can use two slots.
        for plan, size in ((source, 2), (wrong, 4)):
            script = smt.Script()
            db = relation.Database(plan, 2, script, logical_key_compaction=True)
            evaluator = relation.Evaluator(plan, db, Encoder(script))
            self.assertEqual(len(evaluator.node("pairs").certain().rows), size)

    def test_repeated_matches_below_sum_preserve_the_amounts_in_order(self):
        for distinct in (False, True):
            pair = products(distinct=distinct)
            self.check_guarded(pair, True)
            initial, final = pair
            test = final.plan.node_map()["range"].predicate
            wrong = initial, change(final, "range", predicate=replace(test, kind="gt"))
            self.check_guarded(wrong, False)
            for compact in (False, True):
                self.assertEqual(ordered_difference(pair, compact), "unsat")
                self.assertEqual(ordered_difference(wrong, compact), "sat")
