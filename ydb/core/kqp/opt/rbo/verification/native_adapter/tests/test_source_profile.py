import contextlib
import hashlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from native_adapter import source_profile
from rbo_verifier.ir import Column, Plan, Snapshot, Table


class SourceProfileTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.table = Table("events", (Column("k", "Uint64", True), Column("v", "Int16", True),
                                      Column("t", "Utf8", False)), ())
        self.options = ["--measure-integer", "events.v", "--measure-text-bytes", "events.t",
                        "--check-determines", "events:k=v"]
        self.snapshot = Snapshot((self.table,), Plan((), "", (), ()))

    def check(self, *files, extra=()):
        args = ["--capture", "a", "--capture", "b", "--rows", "1", "10", *self.options, *extra]
        for path in files:
            args.extend(["--source-utf8-csv", "events", str(path)])
        with patch.object(source_profile, "load_capture", return_value=(((self.snapshot, self.snapshot),), {})), \
                patch.object(source_profile, "verify_endpoint_congruence", return_value=[{"proved": True}]) as prove, \
                patch.object(source_profile, "_measure", wraps=source_profile._measure) as measure, \
                contextlib.redirect_stdout(io.StringIO()) as output:
            rc = source_profile.main(args, None)
        return rc, json.loads(output.getvalue()), prove, measure

    def test_batch_shards_bounds_and_reused_proof(self):
        a, b = self.root / "a", self.root / "b"
        a.write_bytes("k,v,t\r\n18446744073709551615,002,é\r\n,1,t\r\n".encode())
        b.write_text("v,t,k\n+2,😀,18446744073709551615\n-7,z,\\N\n")
        rc, report, prove, measure = self.check(a, b)
        self.assertEqual((rc, prove.call_count, measure.call_count), (0, 2, 1))
        facts = report["sources"]["events"]
        self.assertEqual(facts["rows"], 4)
        self.assertEqual(facts["integer_ranges"], {"v": [-7, 2]})
        self.assertEqual(facts["max_text_bytes"], {"t": 4})
        self.assertEqual(facts["files"][0]["sha256"], hashlib.sha256(a.read_bytes()).hexdigest())
        self.assertTrue(facts["dependencies"][0]["holds"])
        for entry in report["captures"]:
            small, large = entry["checks"]
            self.assertEqual((small["status"], small["implied_by_row_bound"], small["table_row_bounds"]["events"]),
                             ("VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS", 10, 1))
            self.assertEqual((large["status"], large["table_row_bounds"]["events"]), ("VERIFIED_BOUNDED_FOR_SOURCE_CSV", 4))

    def test_conflict_across_shards_and_empty_source(self):
        a, b = self.root / "a", self.root / "b"
        a.write_text("k,v,t\n2,,a\n")
        b.write_text("k,v,t\n2,3,a\n")
        rc, report, prove, _ = self.check(a, b)
        self.assertEqual(rc, 0)
        self.assertFalse(report["sources"]["events"]["dependencies"][0]["holds"])
        self.assertFalse(prove.call_args.args[1].dependencies)
        b.write_text("k,v,t\n")
        rc, report, prove, _ = self.check(b)
        self.assertEqual(rc, 0)
        bound = prove.call_args.args[1]
        self.assertEqual(bound.caps["events"], 0)
        self.assertFalse(bound.integer_ranges)

    def test_invalid_integer_header_and_source(self):
        path = self.root / "bad"
        for text in ("k,v,t\n-1,2,a\n", "k,v,t\n2,32768,a\n", "k,v\n"):
            path.write_text(text)
            rc, report, prove, _ = self.check(path)
            self.assertEqual(rc, 2)
            self.assertIn("reason", report["captures"][0])
            prove.assert_not_called()
        path.write_text("k,v,t\n")
        rc, report, _, _ = self.check(path, extra=("--source-utf8-csv", "unknown", str(path)))
        self.assertEqual(rc, 2)
        self.assertIn("no measurements for source tables: unknown", report["reason"])
