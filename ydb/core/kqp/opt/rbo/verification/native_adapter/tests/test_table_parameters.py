"""AS_TABLE declarations, column binding, task placement and list multiplicity."""

import copy
import unittest

from native_adapter import AdapterError
from native_adapter.lower import lower
from native_adapter.tests.test_adapter import Fixture, SOLVER, hx, row_type
from rbo_verifier.ir import Scan, SnapshotError, parse_snapshot, stage_task_counts
from rbo_verifier.verify import build_problem, build_transformation_pair_problem, solve


def source(*, name="$rows", nullable=False):
    f = Fixture(nullable)
    f.raw.update(logical_complete=False, catalog={"tables": []})
    for item in f.raw["registry"]:
        item["alias_hex"] = ""
    fields = {"k": f.scope["0"], "x": f.scope["1"]}
    annotation = row_type(fields)
    item = "Struct<'k':Int32,'x':Int32" + ("?" if nullable else "") + ">"
    annotation["item"]["text"] = item
    annotation["text"] = f"List<{item}>"
    parts = [f.expr("List", "", [f.expr("Atom", key), f.descriptor(*t)]) for key, t in fields.items()]
    struct = f.call("StructType", parts, {"kind": 9, "text": f"Type<{item}>", "flags": 0})
    desc = f.call("ListType", [struct], {"kind": 9, "text": f"Type<List<{item}>>", "flags": 0})
    param = f.call("Parameter", [f.expr("Atom", name), desc], annotation)
    leaf = f.op("o2", "EmptySource", [], row_type(f.scope), {}, [{"role": "input", "root": param}])
    leaf["complete"] = False
    f.raw["operators"][-1] = leaf
    return f


def with_second_source(other):
    f = source()
    right = copy.deepcopy(f.raw["operators"][-1])
    right["id"] = "rhs"
    if other:
        param = f.expressions[-1]
        right["expressions"][0]["root"] = f.call(
            "Parameter", [f.expr("Atom", other), param["children"][1]], param["type"])
    f.raw["operators"][-2:] = [f.raw["operators"][-1], right]
    f.raw["operators"][0]["children"] = ["o2"]
    f.wrap("UnionAll", f.scope, {"ordered": False, "columns": [
        {"output": key, "inputs": [key, key]} for key in f.scope
    ]}, extra_inputs=["rhs"])
    return f


def parameter_stage():
    raw = source(nullable=True).raw
    raw["stage_graph_present"] = True
    raw["stage_graph"]["stage_ids"] = [5]
    for node in raw["operators"]:
        node["complete"] = False
        if node["kind"] != "Root":
            node.update(stage_id=5, physical_properties_present=True)
    stage = {"id": "s0", "inputs": [], "nodes": ["o2", "o1", "o0"],
             "outputs": [{"index": 0, "node": "o0"}], "source_storage": None}
    raw["execution"] = {"reads": {}, "graph": {
        "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
    return raw


class TableParameterTest(unittest.TestCase):
    def test_external_parameter_requires_one_compute_task_and_no_storage_properties(self):
        raw = parameter_stage()
        self.assertEqual(stage_task_counts(parse_snapshot(lower(raw))), {"s0": 1})
        for storage in ("row", "column"):
            raw["execution"]["graph"]["stages"][0]["source_storage"] = storage
            with self.assertRaisesRegex(SnapshotError, "unpartitioned parameter"):
                parse_snapshot(lower(raw))
        raw = parameter_stage()
        raw["operators"][-1]["physical_properties_present"] = False
        with self.assertRaisesRegex(AdapterError, "missing routed"):
            lower(raw)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_compute_task_observes_each_parameter_row_once(self):
        before = parse_snapshot(lower(source(nullable=True).raw))
        after = parse_snapshot(lower(parameter_stage()))
        problem = build_problem(before, after, 2, 5000, explicit_rows=True)
        self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")

    def test_scan_resolves_output_ids_by_registry_name(self):
        f = source(nullable=True)
        raw = f.raw
        raw["operators"][-1]["type"]["item"]["items"].reverse()
        original = copy.deepcopy(raw)
        snapshot = parse_snapshot(lower(raw))
        self.assertEqual(raw, original)
        table, = snapshot.tables
        self.assertEqual(table.name, "AS_TABLE($rows)")
        self.assertEqual([(c.name, c.nullable) for c in table.columns], [("k", False), ("x", True)])
        self.assertFalse(table.unique_keys)
        scan, = [n for n in snapshot.plan.nodes if isinstance(n, Scan)]
        self.assertIsNone(scan.storage)
        self.assertEqual({c.source: c.output for c in scan.columns}, {"x": "1", "k": "0"})

    def test_repeated_name_shares_rows_and_distinct_names_do_not(self):
        for other, expected in ((None, 1), ("$rows", 1), ("$more", 2)):
            with self.subTest(other=other):
                snapshot = parse_snapshot(lower(with_second_source(other).raw))
                scans = [n for n in snapshot.plan.nodes if isinstance(n, Scan)]
                self.assertEqual(len(scans), 2)
                self.assertEqual(len(snapshot.tables), expected)
                self.assertEqual(len({n.table for n in scans}), expected)

    def test_reject_incomplete_or_contradictory_sources(self):
        for change in ("name", "call", "members", "field", "type", "alias", "binding", "nullable",
                       "catalog", "physical", "role", "unsafe", "input", "unit"):
            with self.subTest(change=change):
                f = source(name="internal" if change == "name" else "$rows")
                leaf = f.raw["operators"][-1]
                param = f.expressions[-1]
                if change == "call":
                    param["content_hex"] = hx("AsList")
                elif change == "members":
                    param["type"]["item"]["items"].pop()
                elif change == "field":
                    next(e for e in f.expressions if e["content_hex"] == hx("StructType"))["children"].pop()
                elif change == "type":
                    desc = next(e for e in f.expressions if e["content_hex"] == hx("ListType"))
                    desc["type"]["text"] = "Type<List<Int32>>"
                elif change == "alias":
                    f.raw["registry"][0]["alias_hex"] = hx("wrong")
                elif change == "binding":
                    f.raw["registry"][1]["column_hex"] = hx("absent")
                elif change == "nullable":
                    leaf["type"] = row_type({"0": ("Int32", True), "1": ("Int32", False)})
                elif change == "catalog":
                    f.raw["catalog"]["tables"].append({"name": "AS_TABLE($rows)"})
                elif change == "physical":
                    leaf["physical_properties_present"] = True
                elif change == "role":
                    leaf["expressions"][0]["role"] = "other"
                elif change == "unsafe":
                    param["has_side_effects"] = True
                elif change == "input":
                    leaf["expressions"][0]["root"] = None
                elif change == "unit":
                    f.raw["logical_complete"] = leaf["complete"] = True
                with self.assertRaises(AdapterError):
                    lower(f.raw)

    def _empty_list(self):
        f = source(nullable=True)
        value = f.expressions[-1]
        value["content_hex"] = hx("List")
        value["children"] = value["children"][1:]
        return f

    def test_empty_list_requires_the_exact_row_descriptor_and_no_items(self):
        for mutation in ("item", "name", "annotation"):
            f = self._empty_list()
            value = f.expressions[-1]
            if mutation == "item":
                value["children"].append(value["children"][0])
            elif mutation == "name":
                f.raw["registry"][1]["column_hex"] = hx("missing")
            else:
                value["type"]["item"]["items"].pop()
            with self.subTest(mutation=mutation), self.assertRaises(AdapterError):
                lower(f.raw)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_typed_empty_list_is_not_a_singleton_empty_struct(self):
        raw = lower(self._empty_list().drop_filter())
        empty = parse_snapshot(raw)
        self.assertFalse(empty.tables)
        predicate, = [node["predicate"] for node in raw["plan"]["nodes"] if node["op"] == "filter"]
        self.assertFalse(predicate["value"])
        predicate["value"] = True
        one = parse_snapshot(raw)
        p = build_transformation_pair_problem(empty, one, 1, 5000, observation_snapshot=empty, explicit_rows=True)
        self.assertEqual(solve(p, SOLVER, 1, 5000).status, "COUNTEREXAMPLE")

    def test_row_list_cannot_also_supply_a_scalar(self):
        f = source()
        scalar = f.call("Parameter", [f.expr("Atom", "$rows"), f.descriptor("Int32")],
                        {"kind": 6, "text": "Int32", "flags": 0})
        comparison = next(e for e in f.expressions if e["content_hex"] == hx(">"))
        comparison["children"][1] = scalar
        with self.assertRaisesRegex(AdapterError, "also declared as a scalar"):
            lower(f.raw)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_double_read_keeps_both_copies_and_reports_the_input_once(self):
        once = parse_snapshot(lower(source().drop_filter()))
        twice = parse_snapshot(lower(with_second_source("$rows").raw))
        for bound, expected in ((0, "VERIFIED_BOUNDED"), (1, "COUNTEREXAMPLE")):
            p = build_transformation_pair_problem(
                once, twice, bound, 5000, observation_snapshot=once, explicit_rows=True)
            result = solve(p, SOLVER, bound, 5000)
            self.assertEqual(result.status, expected)
            if bound:
                self.assertEqual(set(result.witness), {"AS_TABLE($rows)"})
                self.assertEqual(len(result.witness["AS_TABLE($rows)"]), 1)
