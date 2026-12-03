import csv
import hashlib
import tempfile
import unittest
from pathlib import Path

from native_adapter.concat_csv import check_source_files
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import Table


class ConcatCsvTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.table = Table("customer", (), ())
        self.requirement = {
            "input": "join", "output": "name", "max_bytes": 17, "literal_bytes": 2,
            "columns": [{"if_null_bytes": 0}, {"if_null_bytes": 3}, {"if_null_bytes": 0}],
            "source_utf8_row": {"table": "customer", "columns": ["last", "first", "last"]},
        }

    def measure(self, files, cap=3, *, size_only=False):
        return check_source_files([("customer", p) for p in files], [{"initial_concat_inputs": [self.requirement]}],
                                  [self.table], TableRowBounds(100, {"customer": cap}), "|", size_only=size_only)

    def test_shards_keep_joint_widths_fallback_and_repeated_fields(self):
        one, two = self.root / "one.csv", self.root / "two.csv"
        raw = 'last|first\r\n"é|é"|x\r\n"y""\nz"|\r\n'.encode()
        one.write_bytes(raw)
        two.write_text("first|last\nverylongfirst|x\n", encoding="utf-8")
        report = self.measure([one, two])
        table, = report["tables"]
        self.assertTrue(report["satisfied"])
        self.assertEqual(table["files"][0]["sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(table["rows"], 3)
        self.assertEqual(table["max_utf8_bytes"], {"last": 5, "first": 13})
        self.assertEqual(table["checks"][0]["upper_bytes"], 17)
        self.requirement["max_bytes"] = 16
        self.assertFalse(self.measure([one, two])["satisfied"])
        self.requirement["max_bytes"] = 17
        self.assertFalse(self.measure([one, two], cap=2)["satisfied"])

    def test_long_utf8_cell_and_process_parser_limit(self):
        p = self.root / "large.csv"
        p.write_text("first|last\n" + "é" * 200000 + "|x\n", encoding="utf-8")
        limit = csv.field_size_limit()
        self.requirement["max_bytes"] = 400004
        t, = self.measure([p])["tables"]
        self.assertEqual(t["checks"][0]["upper_bytes"], 400004)
        self.assertTrue(t["satisfied"])
        self.assertEqual(csv.field_size_limit(), limit)

    def test_size_limits_use_one_shard_per_row_and_count_repeated_terms(self):
        one, two = self.root / "one.csv", self.root / "two.csv"
        one.write_bytes(b"first|last\r\nab|cd")
        two.write_bytes(b"last|first\nx|y\n")
        largest = max(p.stat().st_size for p in (one, two))
        bound = 2 * largest + 3 + 2
        self.requirement["max_bytes"] = bound
        report = self.measure([one, two], cap=100, size_only=True)
        t, = report["tables"]
        self.assertTrue(report["satisfied"])
        self.assertEqual(report["method"], "file_size")
        self.assertEqual(t["checks"][0]["upper_bytes"], bound)
        self.assertEqual(t["row_upper_bound"], sum(p.stat().st_size // 2 for p in (one, two)))
        self.assertNotIn("rows", t)
        self.assertNotIn("sha256", t["files"][0])
        self.requirement["max_bytes"] -= 1
        self.assertFalse(self.measure([one, two], cap=100, size_only=True)["satisfied"])
        self.assertTrue(self.measure([one, two])["satisfied"])

    def test_empty_input_and_invalid_rows(self):
        p = self.root / "names.csv"
        p.write_text("first|last\n")
        self.assertTrue(self.measure([p], cap=0)["satisfied"])
        for raw in ('first|first\nx|y\n', 'x|last\nx|y\n', 'first|last\nx\n', 'first|last\n"x|y\n'):
            with self.subTest(raw=raw):
                p.write_text(raw)
                with self.assertRaises(ValueError):
                    self.measure([p])
        del self.requirement["source_utf8_row"]
        with self.assertRaisesRegex(ValueError, "one stored UTF-8 row"):
            self.measure([p])
