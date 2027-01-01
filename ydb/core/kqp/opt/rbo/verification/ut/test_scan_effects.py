"""An algebraic summary must account for reads even when every input row is discarded."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import bundle, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditional_proofs import verify_logical_inputs
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditions import Condition, slot_status
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.effects import closed_probe_input, row_source, total_scan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Stage, StageEdge, StageGraph, StageOutput, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_proofs import LogicalComparison
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.projection_congruence import projected_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar_inputs import closed_lookup, lookup_survives_probe
from .test_join import SOLVER


TRUE = Expr("literal", value=True, result_type="Bool", nullable=False)
TABLE = Table("customer", (Column("last", "Utf8", False), Column("first", "Utf8", False)), ())
SCAN = Scan("s", TABLE.name, tuple(ScanColumn(c.name, c.name) for c in TABLE.columns), None, None, storage="column")
BOUND = TableRowBounds(1, {}, text_byte_limits={(TABLE.name, c.name): 3 for c in TABLE.columns})
READS = (replace(SCAN, error_on_nonempty=True), replace(SCAN, open_error=TRUE))


def names(read, staged=False):
    def concat(x, y):
        return Expr("text_call", (x, y), result_type="Utf8", nullable=False, fingerprint="Concat")

    sep = Expr("literal", result_type="Utf8", value=", ", nullable=False)
    value = concat(concat(Expr("column", column="last"), sep), Expr("column", column="first"))
    project = Project("p", "s", (Projection("name", value),), False)
    graph = StageGraph("root", (
        Stage("source", ("s",), (), (StageOutput(0, "s"),), "column"),
        Stage("root", ("p",), ("s",), (StageOutput(0, "p"),), None),
    ), (StageEdge("gather", "source", "root", 0, 0, 0, "union_all", parallel=False),))
    return Snapshot((TABLE,), Plan((read, project), "p", ("name",), ()), stage_graph=graph if staged else None)


class ScanEffectsTest(unittest.TestCase):
    def test_row_local_path_stops_before_a_window_or_check(self):
        copy = Projection("name", Expr("column", column="last"))
        mapped = Project("p", "s", (copy,), False)
        nodes = {"s": SCAN, "p": mapped}
        self.assertIs(row_source(nodes, "p", consumer="p"), SCAN)
        self.assertIsNone(row_source(nodes, "p", consumer="unrelated"))
        for node in (replace(mapped, logical_window=True),
                     replace(mapped, columns=(replace(copy, require_total=True),)),
                     replace(mapped, columns=(replace(copy, error_on_null=True),)),
                     replace(mapped, columns=(replace(copy, require_at_most_one="n"),))):
            nodes["p"] = node
            self.assertIs(row_source(nodes, "p"), node)
            self.assertIsNone(row_source(nodes, "p", consumer="p"))
            self.assertFalse(closed_probe_input("p", nodes, {}))

    def test_closed_probe_input_rejects_both_kinds_of_fallible_read(self):
        self.assertTrue(total_scan(SCAN))
        self.assertTrue(closed_probe_input("s", {"s": SCAN}, {}))
        for read in READS:
            self.assertFalse(total_scan(read))
            self.assertFalse(closed_probe_input("s", {"s": read}, {}))

    def test_a_scalar_lookup_requires_total_reads_on_both_sides(self):
        source = names(SCAN)
        schemas = ValidatedPlan(source).schemas
        lookup = closed_lookup(source, source.plan.node_map(), SCAN.id)
        self.assertIsNotNone(lookup)
        self.assertTrue(lookup_survives_probe(lookup, SCAN, (), schemas, BOUND))
        for read in READS:
            with self.subTest(read=read):
                snapshot = names(read)
                self.assertIsNone(closed_lookup(snapshot, snapshot.plan.node_map(), read.id))
                self.assertFalse(lookup_survives_probe(lookup, read, (), schemas, BOUND))
                failing = replace(lookup, plan=replace(lookup.plan, nodes=(read,)))
                self.assertFalse(lookup_survives_probe(failing, SCAN, (), schemas, BOUND))

    def test_summary_cannot_drop_an_error_when_reordering_scan_columns(self):
        for read in READS:
            left = ValidatedPlan(names(replace(read, columns=read.columns[::-1])))
            right = ValidatedPlan(names(SCAN))
            for pair in ((left, right), (right, left)):
                with self.subTest(read=read, first=pair[0].snapshot.has_scan_error):
                    self.assertIsNone(projected_observation(*pair))
                    comparison = LogicalComparison(pair, BOUND, False)
                    self.assertIsNone(comparison.prove_layout())
                    self.assertIsNone(comparison.prove_algebra())

    @unittest.skipUnless(SOLVER, "set RBO_Z3 for witness replay")
    def test_singleton_compares_both_failure_times_before_an_always_false_filter(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Filter, Sort, SortOrder

        def query(scan):
            rejected = Filter("f", scan.id, replace(TRUE, value=False))
            ordered = Sort("o", rejected.id, (SortOrder("last", True, True),), None, "undefined")
            return Snapshot((TABLE,), Plan((scan, rejected, ordered), ordered.id, ("last",), ()))

        for a in READS:
            for b in (*READS, SCAN):
                left, right = query(a), query(replace(b, columns=b.columns[::-1]))
                problem = verify.build_transformation_pair_problem(left, right, 10**18, observation_snapshot=left)
                self.assertEqual(problem.solver_row_bound, 1)
                result = verify.solve(problem, SOLVER, 10**18, 5000)
                if a == b:
                    self.assertEqual(result.status, "VERIFIED_BOUNDED", result.reason)
                else:
                    self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
                    if b.can_fail:
                        self.assertEqual(result.witness, {TABLE.name: []})
                    if a.error_on_nonempty and not b.can_fail:
                        self.assertEqual(len(result.witness[TABLE.name]), 1)

    def test_input_conditions_cannot_discharge_a_scan_error(self):
        # The byte limit holds even on the longest allowed row. A group,
        # schedule or scalar bound cannot prevent a failing reader either.
        for read in READS:
            for a, b in ((read, SCAN), (SCAN, read)):
                left, right, final = names(a), names(b), names(b, staged=True)
                for condition in Condition:
                    options = {"group_limit": 1} if condition is Condition.GROUP else {}
                    with self.subTest(condition=condition, first=a.can_fail, read=read):
                        if condition.accepts_pair and condition is not Condition.SCHEDULE:
                            proof = verify_logical_inputs(left, right, left, BOUND, condition, **options)
                            self.assertFalse(proof.proved)
                        if condition.accepts_capture:
                            pairs = ((names(SCAN), names(SCAN, staged=True)), (left, final))
                            slots = bundle.verify_inputs(pairs, BOUND, condition, **options)
                            self.assertTrue(slots[0]["proved"])
                            self.assertFalse(slots[1]["proved"])
                            self.assertEqual(slot_status(slots, 2, condition), "UNKNOWN")

    @unittest.skipUnless(SOLVER, "set RBO_Z3 for witness replay")
    def test_small_input_really_distinguishes_the_error_from_a_valid_concat(self):
        before = names(SCAN)
        for read in READS:
            for staged in (False, True):
                after = names(read, staged)
                for empty in (False, True):
                    with self.subTest(staged=staged, empty=empty, read=read):
                        if staged:
                            problem = bundle.build_bundle_problem(((before, after),), BOUND)
                        else:
                            problem = verify.build_transformation_pair_problem(
                                before, after, BOUND, explicit_rows=True, observation_snapshot=before)
                        rows = [] if empty else [{"last": "", "first": ""}]
                        result = verify.replay_input(problem, SOLVER, {TABLE.name: rows}, timeout_ms=5000)
                        if empty and read.error_on_nonempty:
                            self.assertEqual(result.status, "WITNESS_NOT_REPRODUCED")
                        else:
                            self.assertEqual(result.status, "COUNTEREXAMPLE")
                            self.assertEqual(result.witness_error_side, "after")
