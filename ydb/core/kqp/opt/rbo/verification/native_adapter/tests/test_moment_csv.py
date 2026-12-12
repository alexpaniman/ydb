import sqlite3
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from native_adapter.moment_csv import check_moment_files
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import Column, Expr, Filter, Join, JoinKey, Limit, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table


class SourceMomentTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.table = Table("events", (Column("k", "Utf8", True), Column("v", "Uint64", True)), ())
        self.scan = Scan("s", "events", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        self.path = self.root / "events"
        self.path.write_text("k|v\nx|0\nx|1\nx|1\nx|6\n")
        self.true = Expr("literal", result_type="Bool", value=True)

    def verify(self, nodes=None, keys=("k",), bound=100, tables=None, files=None, argument="v", marker="\\N"):
        nodes = tuple([self.scan] if nodes is None else nodes)
        tables = tuple(tables or [self.table])
        snap = Snapshot(tables, Plan(nodes, nodes[-1].id, tuple(keys), ()))
        group = {"input": nodes[-1].id, "keys": list(keys), "argument": argument, "type": "Uint64"}
        requirements = [dict(group, function=fn) for fn in ("avg", "stddev_samp")]
        slots = [{"result_ordinal": i, "initial_moment_inputs": requirements} for i in range(2)]
        return check_moment_files(files or [("events", self.path)], slots, [(snap, snap)] * 2, tables,
                                  TableRowBounds(bound, {}), "|", 5000, "initial_moment_inputs", marker)

    def test_distinct_and_ordinary_histograms_keep_separate_multiplicities(self):
        snap = Snapshot((self.table,), Plan((self.scan,), "s", ("k",), ()))
        avg = {"input": "s", "keys": ["k"], "argument": "v", "type": "Uint64"}
        slots = [{"result_ordinal": 0, "inputs": [avg, dict(avg, distinct=True)]}]

        def check(values):
            self.path.write_text("k|v\n" + "".join(f"x|{v}\n" for v in values))
            report = check_moment_files([("events", self.path)], slots, [(snap, snap)], snap.tables,
                                        TableRowBounds(100, {}), "|", 5000, "inputs", "\\N")
            return report["checks"]

        ordinary, distinct = check([1 << 53, 1, 1])
        self.assertFalse(ordinary["satisfied"])
        self.assertTrue(distinct["satisfied"])
        self.assertEqual(distinct["joined_rows_checked"], 2)
        _, distinct = check([1 << 53, 1, 5, 5])
        self.assertFalse(distinct["satisfied"])
        self.assertEqual(distinct["joined_rows_checked"], 3)
        # Two different source integers round to the same binary64 value.
        _, distinct = check([1 << 53, (1 << 53) + 1, 1])
        self.assertEqual(distinct["joined_rows_checked"], 3)

    def test_exact_histogram_tolerates_only_unused_void_markers(self):
        fields = tuple(Projection(c, Expr("column", column=c)) for c in ("k", "v"))
        row = Projection("row", Expr("void", result_type="Void", nullable=False))
        project = Project("p", "s", (*fields, row), False)
        nodes = [self.scan, project]
        self.assertTrue(self.verify(nodes)["satisfied"])
        with self.assertRaisesRegex(ValueError, "grouping key"):
            self.verify(nodes, keys=("row",))
        with self.assertRaisesRegex(ValueError, "aggregate argument"):
            self.verify(nodes, argument="row")
        with self.assertRaisesRegex(ValueError, "direct column"):
            self.verify([self.scan, replace(project, columns=(*fields, replace(row, require_total=True)))])

    def test_histograms_shared_by_slots_and_functions_and_subset_instability(self):
        statements = []
        db = sqlite3.connect(":memory:")
        db.set_trace_callback(statements.append)
        with patch("native_adapter.group_csv.sqlite3.connect", return_value=db):
            full = self.verify()
        self.assertTrue(full["satisfied"])
        self.assertFalse(full["subbags_stable"])
        self.assertEqual(len([s for s in statements if "ORDER BY" in s and "GROUP BY" in s]), 1)
        self.assertEqual([c["joined_rows_checked"] for c in full["checks"]], [4] * 4)
        self.path.write_text("k|v\nx|0\nx|1\nx|6\n")
        sub = self.verify()
        self.assertFalse(sub["satisfied"])
        miss = sub["checks"][1]["first_unproved_group"]
        self.assertEqual(miss["key"], ["x"])
        self.assertNotEqual(miss["profile"]["min_stddev_hex"], miss["profile"]["max_stddev_hex"])

    def test_deletion_certificate_for_four_inputs_and_later_stable_groups(self):
        both = "x|0\nx|0\nx|1\nx|1\nx|\\N\n"
        self.path.write_text("k|v\n" + both)
        self.assertTrue(self.verify()["subbags_stable"])
        self.path.write_text("k|v\na|0\na|1\na|1\na|6\n" + both)
        full = self.verify()
        self.assertTrue(full["satisfied"])
        self.assertEqual([c["subbags_stable"] for c in full["checks"]], [True, False] * 2)

    def test_text_null_keys_are_distinct_from_empty_text_and_wide_values(self):
        self.path.write_text("k|v\n|18446744073709551615\n\\N|\\N\n")
        full = self.verify()
        self.assertTrue(full["satisfied"])
        self.assertEqual(full["checks"][0]["groups_checked"], 2)
        self.assertTrue(self.verify(marker="")["satisfied"])
        pred = Expr("eq", (Expr("column", column="k"), Expr("literal", result_type="Utf8", value="")))
        out = self.verify([self.scan, Filter("f", "s", pred)])
        self.assertEqual(out["checks"][0]["joined_rows_checked"], 1)
        self.assertEqual(self.verify([self.scan, Filter("f", "s", pred)], marker="")["checks"][0]["joined_rows_checked"], 0)
        self.assertFalse(self.verify(bound=1)["satisfied"])
        self.path.write_text("k|v\n")
        self.assertEqual(self.verify(keys=())["checks"][0]["groups_checked"], 1)
        self.assertEqual(self.verify()["checks"][0]["groups_checked"], 0)

    def test_approximation_and_computed_projection_cannot_certify_exact_inputs(self):
        nontrivial = Expr("or", (self.true, self.true))
        cases = ([self.scan, Filter("f", "s", nontrivial)],
                 [self.scan, Limit("l", "s", Expr("literal", result_type="Uint64", value=2), None, "undefined")],
                 [replace(self.scan, pushed_limit=Expr("literal", result_type="Uint64", value=1))],
                 [self.scan, Project("p", "s", (Projection("v", Expr("literal", result_type="Uint64", value=0)),), True)])
        for nodes in cases:
            with self.subTest(nodes=nodes), self.assertRaisesRegex(ValueError, "exact group"):
                self.verify(nodes)
        with self.assertRaisesRegex(ValueError, "every predicate and grouping key"):
            self.verify(keys=("missing",))
        with self.assertRaisesRegex(ValueError, "stored integer"):
            self.verify(argument="k")

    def test_duplicate_dimension_matches_and_join_prefilter(self):
        dim = Table("dim", (Column("name", "Utf8", True), Column("year", "Uint64", False)), ())
        dim_path = self.root / "dim"
        dim_path.write_text("name|year\nx|0\nx|0\ny|1\n")
        self.path.write_text("k|v\nx|17\ny|3\nz|1\n")
        dimension = Scan("d", "dim", (ScanColumn("name", "name"), ScanColumn("year", "year")), None, None)
        pred = Expr("eq", (Expr("column", column="year"), Expr("literal", result_type="Uint64", value=0)))
        nodes = [self.scan, dimension, Filter("f", "d", pred), Join("j", "s", "f", "inner", (JoinKey("k", "name"),), self.true)]
        files = [("events", self.path), ("dim", dim_path)]
        out = self.verify(nodes, tables=[self.table, dim], files=files)
        self.assertTrue(out["satisfied"])
        self.assertEqual(out["checks"][0]["joined_rows_checked"], 2)
        events, _ = out["tables"]
        self.assertEqual((events["rows"], events["rows_after_join_filters"]), (3, 1))
        # A second, unfiltered scan of events needs all three source rows.
        nodes.extend([replace(self.scan, id="s2", columns=(ScanColumn("v", "other"),)),
                      Join("j2", "j", "s2", "cross", (), self.true)])
        out = self.verify(nodes, tables=[self.table, dim], files=files)
        self.assertEqual(out["checks"][0]["joined_rows_checked"], 6)
        self.assertNotIn("rows_after_join_filters", out["tables"][0])

    def test_large_average_diagnostic_consumes_all_histogram_entries(self):
        values = [0, 1, 2, 3, 5, 6, 9, 12, 19, 29, 2**53 + 1, 2**62] * 5 + [1, 2**62]
        self.path.write_text("k|v\n" + "".join(f"a|{v}\n" for v in values))
        miss = self.verify()["checks"][0]["first_unproved_group"]
        self.assertEqual(miss["rows"], len(values))
        self.assertFalse(miss["sample_complete"])
        self.assertEqual(len(miss["sample_runs"]), 8)
        # Build the same leaf blocks independently with native binary64.
        blocks = [float(v) * 2**i for v in sorted(set(values)) if v for i in range(values.count(v).bit_length())
                  if values.count(v) & (1 << i)]
        left = 0.0
        for value in blocks:
            left += value

        # The balanced reduction finishes the complete power-of-two prefix
        # before adding the next largest remaining block of terms.
        def prefix(items):
            if len(items) == 1:
                return items[0]
            midpoint = len(items) // 2
            return prefix(items[:midpoint]) + prefix(items[midpoint:])

        balanced = 0.0
        while blocks:
            size = 1 << (len(blocks).bit_length() - 1)
            balanced += prefix(blocks[:size])
            blocks = blocks[size:]
        examples = miss["profile"]["reductions"]["examples"]
        self.assertEqual([x["mean_hex"] for x in examples], [(v / len(values)).hex() for v in (left, balanced)])
