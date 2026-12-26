import contextlib
import hashlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from native_adapter import source_profile
from rbo_verifier.ir import Column, Plan, Scan, ScanColumn, Snapshot, Table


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
                patch.object(source_profile, "verify_endpoint_congruence", return_value=[{"result_ordinal": 0, "proved": True}]) as prove, \
                patch.object(source_profile, "_measure", wraps=source_profile._measure) as measure, \
                contextlib.redirect_stdout(io.StringIO()) as output:
            rc = source_profile.main(args, None)
        return rc, json.loads(output.getvalue()), prove, measure

    def test_digest_across_csv_records_and_utf8_read_boundaries(self):
        path = self.root / "multiline"
        prefix = b'k,v,t\r\n1,2,"'
        field = b"x" * (8191 - len(prefix)) + "😀\r\nsecond line".encode()
        raw = prefix + field + b'"\r3,4,end'
        path.write_bytes(raw)
        rc, report, _, _ = self.check(path)
        self.assertEqual(rc, 0)
        facts = report["sources"]["events"]
        self.assertEqual(facts["rows"], 2)
        self.assertEqual(facts["max_text_bytes"], {"t": len(field)})
        self.assertEqual(facts["files"][0]["sha256"], hashlib.sha256(raw).hexdigest())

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

    def test_integer_only_profile_after_many_distinct_spellings(self):
        a, b = self.root / "a", self.root / "b"
        a.write_text("v\n" + "".join(f"{n}\n" for n in range(5000)) + "0000\n")
        b.write_text("v\n-99\n\\N\n+4999\n" + "0" * 70 + "\n")
        source = source_profile.Source(paths=[a, b], integers={"v"})
        layout = source_profile._layout(self.table, source)
        measured = source_profile._measure(source, layout, ",")
        self.assertEqual((measured["rows"], measured["integer_ranges"]), (5005, {"v": [-99, 4999]}))
        with b.open("a") as out:
            out.write("17.5\n")
        with self.assertRaisesRegex(ValueError, "expected a decimal"):
            source_profile._measure(source, layout, ",")

    def test_size_mode_proves_for_valid_files_within_stated_limits(self):
        path = self.root / "example.csv"
        path.write_text('k,v,t\n1,2,"a\nb"\n3,4,c')
        self.options = ["--measure-text-bytes", "events.t", "--csv-size-only"]
        rc, report, prove, measure = self.check(path)
        self.assertEqual(rc, 0)
        measure.assert_not_called()
        source = report["sources"]["events"]
        self.assertEqual(source["row_upper_bound"], path.stat().st_size // 3)
        self.assertEqual(source["max_text_bytes"], {"t": path.stat().st_size})
        self.assertNotIn("sha256", source["files"][0])
        self.assertNotIn("rows", source)
        small, large = report["captures"][0]["checks"]
        self.assertEqual(small["status"], "VERIFIED_BOUNDED_FOR_CSV_SIZE_AND_ROW_LIMITS")
        self.assertEqual(large["status"], "VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS")
        for extra in (("--measure-integer", "events.v"), ("--check-determines", "events:k=v"), ("--check-group-rows", "1")):
            rc, report, prove, _ = self.check(path, extra=extra)
            self.assertEqual(rc, 2)
            prove.assert_not_called()
            self.assertIn("require reading records", report["reason"])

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

    def test_group_fallback_uses_complete_files_and_binds_their_hash(self):
        source = self.root / "events.csv"
        source.write_text("k,v,t\n1,7,a\n2,9,b\n")
        scan = Scan("s", "events", (ScanColumn("k", "key"),), None, None)
        snapshot = Snapshot((self.table,), Plan((scan,), "s", ("key",), ()))
        pairs = ((snapshot, snapshot),)
        group = {"result_ordinal": 0, "proved": True, "initial_aggregates": [{"input": "s", "keys": ["key"]}]}
        options = ["--capture", "a", "--rows", "1", "--check-group-rows", "1", "--source-utf8-csv", "events", str(source)]

        def verify(change=False):
            def bound(*_, group_limit):
                self.assertEqual(group_limit, 1)
                if change:
                    source.write_text("k,v,t\n3,7,a\n4,9,b\n")
                return [group]

            with patch.object(source_profile, "load_capture", return_value=(pairs, {})), \
                    patch.object(source_profile, "verify_endpoint_congruence", return_value=[{"result_ordinal": 0, "proved": False}]), \
                    patch.object(source_profile, "verify_inputs", side_effect=bound), \
                    contextlib.redirect_stdout(io.StringIO()) as output:
                source_profile.main(options, None)
            return json.loads(output.getvalue())["captures"][0]

        record = verify()
        check, = record["checks"]
        self.assertEqual((check["method"], check["status"]), ("source_group_rows", "VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS"))
        self.assertEqual(record["source_group_check"]["checks"][0]["joined_rows_upper"], 2)
        record = verify(change=True)
        self.assertEqual(record["checks"][0]["status"], "UNKNOWN")
        self.assertIn("changed", record["source_group_check"]["reason"])
        source.write_text("k,v,t\n1,7,a\n1,9,b\n")
        record = verify()
        self.assertEqual(record["checks"][0]["status"], "UNKNOWN")
        self.assertEqual(record["source_group_check"]["checks"][0]["upper_group_rows"], 2)

    def test_incomplete_endpoint_proof_cannot_be_reused_at_a_smaller_bound(self):
        source = self.root / "events.csv"
        source.write_text("k,v,t\n1,7,a\n2,9,b\n")
        pairs = ((self.snapshot, self.snapshot),) * 2
        args = ["--capture", "a", "--rows", "1", "3", "--source-utf8-csv", "events", str(source)]
        first = {"result_ordinal": 0, "proved": True}
        second = {"result_ordinal": 1, "proved": True}
        with (
            patch.object(source_profile, "load_capture", return_value=(pairs, {})),
            patch.object(source_profile, "verify_endpoint_congruence", side_effect=[[first], [first, second]]) as check,
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            self.assertEqual(source_profile.main(args, None), 2)
        self.assertEqual(check.call_count, 2)
        small, large = json.loads(out.getvalue())["captures"][0]["checks"]
        self.assertEqual(large["status"], "UNKNOWN")
        self.assertNotIn("method", large)
        self.assertIn("slot", large["reason"])
        self.assertEqual(small["status"], "VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS")
        self.assertNotIn("implied_by_row_bound", small)

    def test_exact_moments_do_not_imply_subset_proof(self):
        source = self.root / "events.csv"
        source.write_text("k,v,t\n1,0,a\n1,1,a\n1,1,a\n1,6,a\n")
        scan = Scan("s", "events", (ScanColumn("k", "key"), ScanColumn("v", "arg")), None, None)
        snapshot = Snapshot((self.table,), Plan((scan,), "s", ("key", "arg"), ()))
        pairs = ((snapshot, snapshot),)
        req = {"input": "s", "keys": ["key"], "argument": "arg", "type": "Int16", "function": "stddev_samp"}
        slots = [{"result_ordinal": 0, "proved": True, "initial_moment_inputs": [req]}]
        args = ["--capture", "a", "--rows", "3", "4", "10", "--check-moments", "--source-utf8-csv", "events", str(source)]
        with patch.object(source_profile, "load_capture", return_value=(pairs, {})), \
                patch.object(source_profile, "verify_endpoint_congruence", return_value=[{"result_ordinal": 0, "proved": False}]), \
                patch.object(source_profile, "verify_inputs", return_value=slots), \
                patch.object(source_profile, "_measure_groups", wraps=source_profile._measure_groups) as measure, \
                contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(source_profile.main(args, None), 2)
        measure.assert_called_once()
        record, = json.loads(out.getvalue())["captures"]
        subbag, full, large = record["checks"]
        self.assertEqual(subbag["status"], "UNKNOWN")
        self.assertNotIn("method", subbag)
        self.assertIn("reason", subbag)
        self.assertEqual(full["implied_by_row_bound"], 10)
        self.assertEqual((large["method"], large["status"]), ("exact_source_moments", "VERIFIED_BOUNDED_FOR_SOURCE_CSV"))
        self.assertEqual(subbag["source_moment_check_row_bound"], 10)
        source.write_text("k,v,t\n1,6,a\n1,6,a\n1,6,a\n1,6,a\n")
        args = ["--capture", "a", "--rows", "3", "--check-moments", "--source-utf8-csv", "events", str(source)]
        with patch.object(source_profile, "load_capture", return_value=(pairs, {})), \
                patch.object(source_profile, "verify_endpoint_congruence", return_value=[{"result_ordinal": 0, "proved": False}]), \
                patch.object(source_profile, "verify_inputs", return_value=slots), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(source_profile.main(args, None), 0)
        subbag, = json.loads(out.getvalue())["captures"][0]["checks"]
        self.assertEqual((subbag["method"], subbag["status"]), ("source_moment_subbags", "VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS"))
