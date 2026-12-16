"""Compare the ordered SUM inputs of scalar filters with explicit rows."""

import subprocess
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import relation, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, Column, Expr, Join, JoinKey, Scan, ScanColumn, Table, UnionAll, UnionInput, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_congruence import guarded_logical_bags
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder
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
        observer = verify._required_totality_observer(snapshot, side, script, guards, choice_scope=side)
        evaluator = relation.Evaluator(snapshot, db, scalar, project_input_observer=observer, choice_scope=side + ":logical")
        outcome, = evaluator.node("range").outcomes
        rows = tuple(replace(row, values={"amount": row.values["amount"]}) for row in outcome.relation.rows)
        column = evaluator.schemas["range"]["amount"]
        return relation.Relation((column,), rows, sequence=True)

    same = relation.sequence_equal(amounts(pair[0], "before"), amounts(pair[1], "after"), scalar)
    script.assert_term(smt.and_(smt.not_(same), *(smt.not_(g.predicate) for g in guards)))
    result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                            timeout=20, check=True)
    return result.stdout.strip()


@unittest.skipUnless(SOLVER, "requires Z3")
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
