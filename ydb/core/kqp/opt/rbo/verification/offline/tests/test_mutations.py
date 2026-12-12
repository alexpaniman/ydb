"""Cross-check injected bugs against fresh row models."""

from collections import Counter
import os
from pathlib import Path
import tempfile
import unittest

from offline.corpus import OfflineError, import_case, atomic_json, read_json
from offline.mutations import control_difference, controls, run_mutations, _outcome
from native_adapter.tests.test_adapter import Fixture


SOLVER = os.environ.get("RBO_Z3")


class MutationTest(unittest.TestCase):
    def test_controls_cover_each_change_and_optional_inputs(self):
        cases = Counter(m.kind for _, _, m in controls())
        self.assertEqual(cases, {"equivalent": 4, "comparison": 4, "remove_filter": 4,
                                 "distinct": 4, "group_key": 4, "join_kind": 4, "null_equality": 2,
                                 "error_timing": 4})

    def test_counterexample_needs_an_explicit_replay(self):
        row = dict(verdict={"status": "UNKNOWN"}, explicit={"status": "COUNTEREXAMPLE"})
        self.assertEqual(_outcome(row), "UNCONFIRMED")
        row["replay"] = "COUNTEREXAMPLE"
        self.assertEqual(_outcome(row), "MISSED")
        row["verdict"]["status"] = "VERIFIED_BOUNDED"
        self.assertEqual(_outcome(row), "CONFLICT")

    def test_concrete_control_evaluator_rejects_spurious_witnesses(self):
        for kind in ("remove_filter", "comparison", "group_key", "distinct", "null_equality"):
            self.assertFalse(control_difference(kind, [2]))
        self.assertFalse(control_difference("join_kind", []))
        self.assertFalse(control_difference("error_timing", [2, 3]))
        self.assertTrue(control_difference("error_timing", [None, 3]))
        self.assertTrue(control_difference("group_key", []))
        self.assertTrue(control_difference("distinct", [None, None]))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_generated_and_captured_mutations(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            source, report = path / "plan.json", path / "report.json"
            atomic_json(source, Fixture().raw)
            corpus = path / "corpus"
            import_case(corpus, "filter", {"export_kind": "synthetic", "description": "native filter"},
                        scope="native-pair", before=source, after=source, observation=source)
            result = run_mutations(report, Path(SOLVER), root=corpus)
            self.assertTrue(result["passed"], result)
            self.assertEqual(result["controls"], {"DETECTED": 26, "EQUIVALENT": 4})
            self.assertEqual(result["captured"], {"DETECTED": 2})
            for case in read_json(report)["captured"]["results"]:
                self.assertEqual(case["case"], "filter")
                self.assertEqual(case["replay"], "COUNTEREXAMPLE")
                self.assertTrue(case["verdict"]["witness"])
            with self.assertRaises(OfflineError):
                run_mutations(report, Path(SOLVER))
