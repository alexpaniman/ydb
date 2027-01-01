import csv
import hashlib
import io
import json
import os
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from native_adapter.cli import main
from native_adapter.concat_csv import check_source_files
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import (
    Column, Expr, Filter, Limit, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Sort, SortOrder, Table,
)


class LogicalConcatTest(unittest.TestCase):
    def setUp(self):
        table = Table("customer", (Column("id", "Uint64", False), Column("last", "Utf8", False),
                                   Column("first", "Utf8", False)), ())
        scan = Scan("s", table.name, tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None,
                    storage="column")
        selected = Filter("selected", "s", Expr("literal", result_type="Bool", value=True, nullable=False))
        order = (SortOrder("id", True, False),)
        limit = Expr("literal", result_type="Uint64", nullable=False, value=2)

        def concat(a, b):
            return Expr("text_call", (a, b), result_type="Utf8", nullable=False, fingerprint="Concat")

        def plan(top, separator):
            last = Expr("column", column="last")
            first = Expr("column", column="first")
            payload = concat(concat(last, Expr("literal", result_type="Utf8", value=separator, nullable=False)), first)
            source = (scan, selected) if top else (scan,)
            project = Project("p", source[-1].id, (Projection("id", Expr("column", column="id")),
                                                   Projection("name", payload)), False)
            sort = Sort("sorted", "p", order, limit if top else None, "undefined")
            nodes = (*source, project, sort)
            if not top:
                nodes += (Limit("limit", sort.id, limit, None, "undefined"),)
            return Snapshot((table,), Plan(nodes, nodes[-1].id, ("id", "name"), ()))

        self.plans = {"before": plan(False, ", "), "after": plan(True, ", "), "changed": plan(True, "; ")}

    def run_pair(self, *args, status="VERIFIED_BOUNDED_CONDITIONAL", after="after", ordinary=False):
        def load(path, **kwargs):
            return self.plans[path.name], hashlib.sha256(path.name.encode()).hexdigest()

        cmd = "verify" if ordinary else "verify-concat-inputs"
        output = redirect_stderr if status == "UNSUPPORTED" else redirect_stdout
        with patch("native_adapter.cli.load_for_verification", side_effect=load), output(io.StringIO()) as out:
            code = main([cmd, "before", after, "--observation", "before", "--rows", str(10**18), *args])
        report = json.loads(out.getvalue())
        expected = {"UNKNOWN": 2, "UNSUPPORTED": 2, "COUNTEREXAMPLE": 1}.get(status, 0)
        self.assertEqual((code, report["status"]), (expected, status), report)
        return report

    def test_logical_byte_limit_and_row_budget_report_use_the_same_plan_and_premise(self):
        checked = self.run_pair()
        self.assertEqual(checked["observation_kind"], "sequence")
        self.assertEqual(checked["scope"], "logical_pair_with_before_concat_inputs")
        condition, = checked["before_concat_inputs"]
        self.assertEqual(condition["source_utf8_row"], {"table": "customer", "columns": ["last", "first"]})
        report = self.run_pair("--solver", "unused", status="UNKNOWN", ordinary=True)
        self.assertEqual(report["native_structure_sha256"], checked["native_structure_sha256"])
        self.assertEqual(report["conditional_proof"]["before_concat_inputs"], [condition])
        self.assertIn("candidate rows", report["construction_limit"])
        self.assertTrue({"proof_method", "witness"}.isdisjoint(report))
        self.run_pair("--rows", "2", status="VERIFIED_BOUNDED")
        self.run_pair("--max-text-bytes", "customer.first=2147483646", status="VERIFIED_BOUNDED")
        self.run_pair(status="UNKNOWN", after="changed")

    def test_replay_preserves_limits_and_checks_the_last_byte(self):
        def verify(*args, status="UNKNOWN", **kwargs):
            return self.run_pair("--solver", "unused", *args, status=status, ordinary=True, **kwargs)

        report = verify("--integer-range=customer.id=1..99", "--max-text-bytes=customer.first=2147483647")
        proof = report["restricted_proofs"]["max_text_bytes"]
        self.assertEqual(proof["replay_bounds"], [
            f"--rows={10**18}", "--integer-range=customer.id=1..99", "--max-text-bytes=customer.first=2147483646",
        ])
        replay = verify(*proof["replay_bounds"], status="VERIFIED_BOUNDED")
        self.assertEqual(replay["native_structure_sha256"], report["native_structure_sha256"])
        for key in ("proof_method", "observation_kind", "max_text_bytes", "integer_ranges"):
            self.assertEqual(proof[key], replay[key])
        self.assertNotIn("restricted_proofs", verify("--explicit-rows", status="UNSUPPORTED"))

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires Z3")
    def test_changed_separator_has_a_witness_even_at_a_large_bound(self):
        report = self.run_pair("--solver", os.environ["RBO_Z3"], after="changed",
                               status="COUNTEREXAMPLE", ordinary=True)
        self.assertNotIn("restricted_proofs", report)
        self.assertEqual((report["row_bound"], report["witness_row_bound"]), (10**18, 2))
        self.assertEqual(report["witness_method"], "function_independent")
        self.assertTrue(report["witness"]["customer"])

    def test_failed_byte_recheck_keeps_only_the_conditional_proof(self):
        # Patch only this diagnostic. Other modules can be imported for
        # the first time during the call and must retain the real checker.
        with patch("rbo_verifier.explanations.prove_restricted_pair", side_effect=ValueError("ineligible")):
            report = self.run_pair("--solver", "unused", status="UNKNOWN", ordinary=True)
        self.assertIn("conditional_proof", report)
        self.assertNotIn("restricted_proofs", report)

    def test_logical_byte_check_discharges_only_measured_source_conditions(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "names.csv"
            path.write_text("first,last\nAnn,A\n京,Smith\n")
            args = ["--source-utf8-csv", "customer", str(path)]
            report = self.run_pair(*args, status="VERIFIED_BOUNDED_FOR_SOURCE_CSV")
            table, = report["source_csv_check"]["tables"]
            self.assertEqual((table["rows"], table["checks"][0]["upper_bytes"]), (2, 10))
            limited = self.run_pair(*args, "--csv-size-only", status="VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS")
            self.assertEqual(limited["scope"], "logical_pair_with_csv_size_limits")
            self.run_pair(*args, "--integer-range", "customer.id=1..99")
            for option in ([], ["--csv-size-only"]):
                failed = self.run_pair(*args, *option, "--table-rows", "customer=1", status="UNKNOWN")
                self.assertIn("table bound", failed["reason"])
            self.run_pair(*args, after="changed", status="UNKNOWN")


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
