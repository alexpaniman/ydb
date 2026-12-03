import hashlib
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from native_adapter.scalar_csv import check_scalar_files
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import (
    Aggregate, Column, Expr, Filter, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table,
)


def col(name):
    return Expr("column", column=name)


def literal(n):
    return Expr("literal", result_type="Int32", value=n)


class ScalarCsvTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        columns = tuple(Column(n, "Int32", n != "year") for n in ("year", "month", "value"))
        self.table = Table("dates", columns, ())
        self.scan = Scan("scan", "dates", tuple(ScanColumn(c.name, c.name) for c in columns), None, None)
        self.predicate = Expr("eq", (literal(2000), col("year")))
        self.value = Expr("add", (col("value"), literal(1)), result_type="Int32")

    def write(self, name, data):
        path = self.root / name
        path.write_bytes(data.encode())
        return path

    def check(self, files, *, grouped=True, predicate=None, value=None, cap=100):
        filt = Filter("filter", self.scan.id, predicate or self.predicate)
        project = Project("p", filt.id, (Projection("v", value or self.value),), True)
        nodes = [self.scan, filt, project]
        if grouped:
            nodes.append(Aggregate("group", project.id, ("v",), (), "undefined", False))
        root = nodes[-1].id
        initial = Snapshot((self.table,), Plan(tuple(nodes), root, ("v",), ()))
        req = {"root": root, "binding": "scalar", "column": "v"}
        slots = [{"result_ordinal": i, "initial_scalar_lookups": [req]} for i in range(2)]
        report = check_scalar_files([("dates", path) for path in files], slots, [(initial, None)] * 2,
                                    [self.table], TableRowBounds(100, {"dates": cap}), "|")
        table, = report["tables"]
        rule, = table["checks"]
        self.assertEqual([x["result_ordinal"] for x in rule["bindings"]], [0, 1])
        return table, rule

    def test_group_cardinality_and_duplicates_across_shards(self):
        first = self.write("a", "year|month|value\r\n2000|2|+3\r\n2001|2|4\r\n")
        second = self.write("b", "value|year|month\n003|2000|2\n")
        table, rule = self.check([first, second])
        self.assertTrue(table["satisfied"])
        self.assertEqual(table["files"][0]["sha256"], hashlib.sha256(first.read_bytes()).hexdigest())
        self.assertEqual((rule["matching_source_rows"], rule["upper_bound_capped_at_two"]), (2, 1))
        self.assertEqual(rule["source_group_columns"], ("value",))
        self.assertFalse(self.check([first, second], grouped=False)[0]["satisfied"])
        self.assertFalse(self.check([first, second], cap=2)[0]["satisfied"])
        second.write_text("value|year|month\n|2000|2\n")
        self.assertFalse(self.check([first, second])[0]["satisfied"])

    def test_filter_sets_null_and_all_group_inputs(self):
        p = self.write("a", "year|month|value\n2000||\\N\n2000|\\N|\n2000|2|3\n2000|3|3\n")
        null = Expr("not", (Expr("exists", (col("month"),)),))
        table, rule = self.check([p], predicate=Expr("and", (self.predicate, null)))
        self.assertTrue(table["satisfied"])
        self.assertEqual((rule["matching_source_rows"], rule["sample_source_groups"]), (2, [(None,)]))
        months = Expr("in", (col("month"), literal(2), literal(3), Expr("null", result_type="Int32")))
        self.assertTrue(self.check([p], predicate=months)[0]["satisfied"])
        pair = Expr("add", (col("month"), col("value")), result_type="Int32")
        self.assertFalse(self.check([p], predicate=months, value=pair)[0]["satisfied"])
        self.assertTrue(self.check([p], value=literal(42))[0]["satisfied"])

    def test_unrecognized_predicates_and_group_keys_overestimate(self):
        p = self.write("a", "year|month|value\n2000|2|3\n2001|2|4\n")
        mixed = Expr("or", (self.predicate, Expr("eq", (col("month"), literal(3)))))
        t, rule = self.check([p], predicate=mixed)
        self.assertEqual(rule["integer_filters"], {})
        self.assertFalse(t["satisfied"])
        self.assertFalse(self.check([p], predicate=mixed, value=Expr("parameter", parameter="p"))[0]["satisfied"])
        # A filter on an arithmetic expression cannot be reinterpreted as a
        # filter on its argument. Both input rows remain in the upper bound.
        shifted = Expr("eq", (self.value, literal(4)))
        self.assertFalse(self.check([p], predicate=shifted)[0]["satisfied"])

    def test_pushed_integer_filter_and_strict_input(self):
        self.scan = replace(self.scan, predicate=Expr("eq", (col("hidden"), literal(2))),
                            predicate_columns=(ScanColumn("month", "hidden"),))
        p = self.write("a", "month|year|value\n2|2000|-3\n3|2000|7\n")
        self.assertTrue(self.check([p], grouped=False)[0]["satisfied"])
        for bad in ("2||3", "2|+|3", "2|2147483648|3", "2|2000|3.5", "2|2000|１２", "2|2000", '2|2000|"3'):
            with self.subTest(bad=bad):
                p.write_text("month|year|value\n" + bad + "\n")
                with self.assertRaises(ValueError):
                    self.check([p])
        p.write_text("month|year\n")
        with self.assertRaisesRegex(ValueError, "missing required"):
            self.check([p])
