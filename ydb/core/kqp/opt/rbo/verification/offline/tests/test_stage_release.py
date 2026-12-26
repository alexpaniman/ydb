import os
import unittest

from benchmark_ut.check_stage_release import ADDITIONAL_PROOFS, _replay_statuses, expected_outcomes
from offline.corpus import OfflineError
from rbo_verifier.ir import (
    Column, Expr, Filter, Plan, ScalarSubplan, Scan, ScanColumn, Snapshot, SubplanOutput, Table,
)


class StageReplayTest(unittest.TestCase):
    def test_current_baseline_requires_q17_and_keeps_v1_replayable(self):
        case = "tpcds-q17-r0-s0-push-filters-before-inlining"
        reference = {name: {"status": "UNKNOWN", "bound": "2"} for name in ADDITIONAL_PROOFS}
        reference["unresolved"] = {"status": "UNKNOWN"}
        reference["witness"] = {"status": "COUNTEREXAMPLE"}
        current = expected_outcomes(reference, "current")
        self.assertEqual(current[case], {"status": "VERIFIED_BOUNDED", "bound": "2"})
        self.assertEqual(expected_outcomes(reference, "v1")[case]["status"], "UNKNOWN")
        self.assertEqual(current["unresolved"], reference["unresolved"])
        self.assertEqual(current["witness"], reference["witness"])
        with self.assertRaisesRegex(OfflineError, "expected a v1 gap"):
            expected_outcomes(dict(reference, **{case: reference["witness"]}), "current")

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires Z3")
    def test_error_direction_depends_on_the_saved_rows(self):
        table = Table("T", (Column("k", "Int64", False), Column("v", "String", True)), ())
        lookup = Scan("lookup", "T", (ScanColumn("k", "x"),), None, None)
        probe = Scan("probe", "T", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        use = Filter("equal", probe.id, Expr("eq", (Expr("column", column="k"), Expr("column", column="scalar"))))
        scalar = ScalarSubplan("scalar", lookup.id, SubplanOutput("x", "Int64", False), (use.id,))
        filtered = Snapshot((table,), Plan((lookup, probe, use), use.id, ("k",), (scalar,)))
        plain = Snapshot((table,), Plan((probe,), probe.id, ("k",), ()))
        rows = [{"k": 1, "v": None}, {"k": 2, "v": "alpha"}]

        def replay(saved, before=filtered, after=plain):
            return _replay_statuses(before, after, filtered, {"T": saved}, os.environ["RBO_Z3"])

        self.assertEqual(replay(rows), {
            "before_error": "sat", "before_success": "unsat", "after_error": "unsat", "after_success": "sat",
        })
        self.assertEqual(replay(rows, plain, filtered), {
            "before_error": "unsat", "before_success": "sat", "after_error": "sat", "after_success": "unsat",
        })
        self.assertEqual(replay(rows[:1]), {
            "before_error": "unsat", "before_success": "sat", "after_error": "unsat", "after_success": "sat",
        })
        for malformed in ([{"k": 1}], [{"k": True, "v": None}], rows + rows):
            with self.subTest(rows=malformed), self.assertRaises(OfflineError):
                replay(malformed)
