import hashlib
import sqlite3
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from native_adapter.group_csv import check_group_files
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import Column, Expr, Filter, Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table


def col(name):
    return Expr("column", column=name)


class GroupCsvTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.table = Table("events", (Column("k", "Uint64", True), Column("name", "Utf8", True)), ())
        self.left = Scan("a", "events", (ScanColumn("k", "ak"), ScanColumn("name", "an")), None, None)
        self.right = Scan("b", "events", (ScanColumn("k", "bk"),), None, None)
        self.yes = Expr("literal", result_type="Bool", value=True)
        self.join = Join("j", "a", "b", "inner", (JoinKey("ak", "bk"),), self.yes)
        self.a = self.root / "a"
        self.b = self.root / "b"
        self.a.write_text('k|name\n18446744073709551615|é\n|x\n1|x\n18446744073709551614|y\n')
        self.b.write_text('name|k\né|18446744073709551615\nz|\\N\n')

    def check(self, nodes, keys, maximum=100, bound=100):
        snap = Snapshot((self.table,), Plan(tuple(nodes), nodes[-1].id, tuple(keys), ()))
        group = {"input": nodes[-1].id, "keys": keys}
        slot = {"result_ordinal": 0, "initial_aggregates": [group]}
        return check_group_files([("events", self.a), ("events", self.b)], [slot], [(snap, snap)],
                                 [self.table], TableRowBounds(bound, {}), maximum, "|", 10000)

    def test_self_join_across_shards_nulls_and_wide_integers(self):
        nodes = [self.left, self.right, self.join]
        report = self.check(nodes, ["ak"], maximum=3)
        check, = report["checks"]
        self.assertEqual((check["upper_group_rows"], check["joined_rows_upper"]), (4, 6))
        self.assertFalse(report["satisfied"])
        self.assertEqual(report["tables"][0]["files"][1]["sha256"], hashlib.sha256(self.b.read_bytes()).hexdigest())
        nodes[-1] = replace(self.join, keys=(JoinKey("ak", "bk", True),))
        report = self.check(nodes, ["ak"], maximum=4)
        self.assertTrue(report["satisfied"])
        self.assertEqual(report["checks"][0]["joined_rows_upper"], 10)
        self.assertFalse(self.check(nodes, ["ak"], maximum=4, bound=5)["satisfied"])

    def test_constants_pushed_filters_and_opaque_conditions(self):
        wide = Expr("literal", value=18446744073709551615, result_type="Uint64")
        pushed = Expr("eq", (wide, col("hidden")))
        scan = replace(self.left, predicate=pushed, predicate_columns=(ScanColumn("k", "hidden"),))
        choices = Expr("in", (col("an"), Expr("literal", result_type="Utf8", value="é")))
        filt = Filter("f", "a", Expr("and", (choices, Expr("or", (self.yes, self.yes)))))
        project = Project("p", "f", (Projection("alias", col("an")), Projection("other", wide)), True)
        result = self.check([scan, filt, project], ["alias", "other"], maximum=1)
        check, = result["checks"]
        self.assertEqual((check["joined_rows_upper"], check["upper_group_rows"], check["omitted_conjuncts"]), (2, 2, 1))
        self.assertEqual(len(check["retained_keys"]), 1)
        self.assertFalse(result["satisfied"])

    def test_cross_join_retains_rows_without_columns_and_ambiguous_text_nulls(self):
        a = replace(self.left, columns=())
        b = replace(self.right, columns=())
        j = replace(self.join, keys=(), kind="cross")
        check, = self.check([a, b, j], [], maximum=35)["checks"]
        self.assertEqual((check["upper_group_rows"], check["satisfied"]), (36, False))
        self.a.write_text('k|name\n2|\n3|\\N\n4|\\N\n')
        self.b.write_text('k|name\n')
        self.assertEqual(self.check([self.left], ["an"])["checks"][0]["upper_group_rows"], 3)

    def test_outer_join_and_invalid_source_fail_closed(self):
        with self.assertRaisesRegex(ValueError, "unsupported aggregate-input"):
            self.check([self.left, self.right, replace(self.join, kind="left")], ["ak"])
        self.a.write_text("k|name\n18446744073709551616|x\n")
        with self.assertRaisesRegex(ValueError, "outside Uint64"):
            self.check([self.left], ["ak"])
        self.a.write_text("name\nx\n")
        with self.assertRaisesRegex(ValueError, "missing required"):
            self.check([self.left], ["ak"])

    def test_shared_select_is_counted_once_per_parameter_vector(self):
        scans = [replace(self.left, predicate=Expr("eq", (col("ak"), Expr("literal", result_type="Uint64", value=n))))
                 for n in (1, 1, 2)]
        snapshots = [Snapshot((self.table,), Plan((scan,), "a", ("ak",), ())) for scan in scans]
        slots = [{"result_ordinal": i, "initial_aggregates": [{"input": "a", "keys": ["ak"]}]} for i in range(3)]
        db = sqlite3.connect(":memory:")
        statements = []
        db.set_trace_callback(statements.append)
        with patch("native_adapter.group_csv.sqlite3.connect", return_value=db):
            report = check_group_files([("events", self.a)], slots, [(s, s) for s in snapshots], [self.table],
                                       TableRowBounds(100, {}), 1, "|", 10000)
        self.assertEqual([c["upper_group_rows"] for c in report["checks"]], [1, 1, 0])
        self.assertEqual(sum(stmt.startswith("SELECT coalesce(max(n)") for stmt in statements), 2)
