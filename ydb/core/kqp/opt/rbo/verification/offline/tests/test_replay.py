"""An offline replay must use the recorded case, edit and exact input."""

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import unittest

from native_adapter.tests.test_adapter import Fixture, hx
from offline.cli import main
from offline.corpus import OfflineError, atomic_json, import_case
from offline.replay import run_replay


SOLVER = os.environ.get("RBO_Z3")


@unittest.skipUnless(SOLVER, "requires Z3")
class ReplayTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "corpus"
        self.path = self.root.parent / "input.json"
        self.solver = Path(SOLVER)

    def save(self, case, a, b):
        left, right = (self.root.parent / name for name in ("left", "right"))
        atomic_json(left, a)
        atomic_json(right, b)
        import_case(self.root, case, {"export_kind": "synthetic", "description": "offline witness test"},
                    scope="native-pair", before=left, after=right, observation=left)

    def replay(self, data, **kwargs):
        atomic_json(self.path, data)
        return run_replay(self.root, "case", self.solver, input_file=self.path, **kwargs)

    def test_explicit_replay_accepts_only_the_given_rows(self):
        f = Fixture()
        self.save("case", f.raw, f.drop_filter())
        for rows, expected in (([], False), ([{"k": 1, "x": 4}], True), ([{"k": 1, "x": 11}], False)):
            with self.subTest(rows=rows):
                report = self.replay({"witness": {"T": rows}})
                self.assertIsNone(report["edit"])
                self.assertEqual(report["confirmed"], expected)
                if expected:
                    self.assertEqual(self.replay(report), report)
                    self.assertEqual(report["result"]["witness"], {"T": rows})
                else:
                    self.assertNotIn("VERIFIED", report["result"]["status"])
        for bad in ({"witness": None}, {"witness": {"T": [{}]}}, {"repeated_witness": {"row": None}}):
            with self.assertRaises((ValueError, OfflineError)):
                self.replay(bad)

    def test_repeated_search_and_receipt_replay(self):
        f = Fixture()
        f.wrap("Aggregate", {"0": ("Int32", False), "2": ("Uint64", False)}, {
            "phase": "Undefined", "keys": ["0"], "pushed_to_olap": False, "distinct_all": False,
            "traits": [{"input": "1", "output": "2", "function": "count", "distinct": False, "unwrap": False}]})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("count")}]
        self.save("case", f.raw, f.raw)
        edit = ("remove_filter", "o1")
        command = ["replay", str(self.root), "--case", "case", "--solver", SOLVER, "--copies", "100001"]
        capture = io.StringIO()
        with redirect_stdout(capture):
            self.assertEqual(main(command + ["--edit", *edit]), 0)
        receipt = json.loads(capture.getvalue())
        self.assertTrue(receipt["confirmed"])
        self.assertNotIn("result", receipt)
        self.assertEqual(receipt["repeated_witness"]["copies"], 100001)
        self.assertEqual(self.replay(receipt, edit=edit), receipt)
        with redirect_stdout(io.StringIO()):
            self.assertEqual(main(command), 1)
        with self.assertRaises(OfflineError):
            self.replay(receipt)
        with self.assertRaises(OfflineError):
            self.replay(receipt, edit=edit, change="absent")
        with self.assertRaises(OfflineError):
            self.replay(dict(receipt, case_sha256="0" * 64), edit=edit)
        for key in ("sequence_column", "table"):
            bad = dict(receipt["repeated_witness"], **{key: "x"})
            with self.assertRaises(OfflineError):
                self.replay(dict(receipt, repeated_witness=bad), edit=edit)
