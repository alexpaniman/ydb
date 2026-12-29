"""A matched refusal, a schema change and a replayed difference are distinct results."""

from collections import Counter
import os
from pathlib import Path
import tempfile
import unittest

from offline.corpus import OfflineError, read_json
from offline.history.runner import cases, classify, run_history
from rbo_verifier import bundle
from rbo_verifier.conditional_proofs import verify_logical_inputs
from rbo_verifier.conditions import Condition
from rbo_verifier.ir import SnapshotError, validate_snapshot


SOLVER = os.environ.get("RBO_Z3")


class HistoricalMutationsTest(unittest.TestCase):
    def test_issue_crosswalk_and_control_counts(self):
        manual = Path(__file__).resolve().parents[2] / "HISTORICAL_MUTATIONS.md"
        # Source-only releases can omit the developer manual.
        if manual.exists():
            contents = manual.read_text(encoding="utf-8")
            for case in cases():
                self.assertIn(case.name, contents)
            for outcome, count in Counter(c.expected for c in cases()).items():
                self.assertIn(f"| `{outcome}` | {count} |", contents)

    def test_only_declared_admission_gaps_can_fail_validation(self):
        for case in cases():
            with self.subTest(case=case.name):
                validate_snapshot(case.before)
                if case.control:
                    validate_snapshot(case.control)
                if case.rejection:
                    with self.assertRaises(SnapshotError) as error:
                        validate_snapshot(case.after)
                    self.assertIn(case.rejection, str(error.exception))
                else:
                    validate_snapshot(case.after)

    def test_no_inapplicable_shortcut_can_prove_the_injected_change(self):
        # The suite's fixed witnesses use no more than two slots per table.
        # Eight exceeds every group in these examples. The scalar premise
        # applies only to physical pairs here, all without scalar subplans.
        for case in cases():
            if case.expected != "DETECTED":
                continue
            before, after = case.before, case.after
            for condition in Condition:
                with self.subTest(case=case.name, condition=condition.name):
                    options = {"group_limit": 8} if condition is Condition.GROUP else {}
                    if after.stage_graph and condition.accepts_capture:
                        self.assertFalse(before.plan.subplans)
                        result, = bundle.verify_inputs(((before, after),), case.rows, condition, **options)
                        self.assertFalse(result["proved"])
                    elif not after.stage_graph and condition.accepts_pair and condition is not Condition.SCHEDULE:
                        proof = verify_logical_inputs(before, after, before, case.rows, condition, **options)
                        self.assertFalse(proof.proved)

    def test_no_credit_for_timeout_contradiction_or_wrong_error(self):
        target = next(c for c in cases() if c.name == "empty-consumer")
        success = {"status": "COUNTEREXAMPLE", "witness_error_side": "after"}
        pair = {"verdict": success, "explicit": success, "replay_source": "verdict",
                "replay": "COUNTEREXAMPLE", "fixed_replay": success}
        self.assertEqual(classify(target, pair), "DETECTED")
        self.assertEqual(classify(target, dict(pair, explicit={"status": "VERIFIED_BOUNDED"})), "CONFLICT")
        for field in ("explicit", "fixed_replay"):
            self.assertEqual(classify(target, dict(pair, **{field: {"status": "UNKNOWN"}})), "UNCONFIRMED")
            bad = dict(success, witness_error_side="before")
            self.assertEqual(classify(target, dict(pair, **{field: bad})), "WRONG_ERROR_SIDE")
        self.assertEqual(classify(target, dict(pair, replay_source="explicit")), "UNCONFIRMED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_historical_ledger_and_fixed_inputs(self):
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / "results.json"
            with self.assertRaisesRegex(OfflineError, "unknown historical case"):
                run_history(output, Path(SOLVER), selected=["unknown"])
            summary = run_history(output, Path(SOLVER))
            self.assertTrue(summary["passed"], summary)
            report = read_json(output)
            self.assertEqual(report["counts"], dict(Counter(c.expected for c in cases())))
            for item in report["results"]:
                self.assertEqual(item["control"]["verdict"]["status"], "VERIFIED_BOUNDED")
                self.assertEqual(item["control"]["explicit"]["status"], "VERIFIED_BOUNDED")
                if item["outcome"] == "DETECTED":
                    self.assertEqual(item["fixed_replay"]["status"], "COUNTEREXAMPLE")
            with self.assertRaisesRegex(OfflineError, "new historical report"):
                run_history(output, Path(SOLVER))
