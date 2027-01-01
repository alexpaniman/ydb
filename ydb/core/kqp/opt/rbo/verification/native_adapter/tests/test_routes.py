"""The typed endpoint checks both representations of each native connection."""

import copy
import unittest

from native_adapter import AdapterError
from native_adapter.lower import Lowerer, lower
from rbo_verifier.ir import FLOAT_ORDER_COMPARISON

from .test_adapter import Fixture, row_type


def ordered_stream(dtype):
    f = Fixture(nullable=True)
    f.raw = f.drop_filter()
    f.expressions = f.raw["expressions"]
    f.scope["1"] = (dtype, True)
    root, read = f.raw["operators"]
    f.raw["catalog"]["tables"][0]["columns"][1]["type"] = dtype
    read.update(type=row_type(f.scope))
    scan = lower(f.raw)["plan"]["nodes"][0]
    key = {"column": "1", "ascending": True, "nulls_first": True}
    sort = f.wrap("Sort", f.scope, {"phase": "Intermediate", "order": [key]}, [{"role": "limit", "root": None}])
    project = f.wrap("Map", f.scope, {"need_to_push": False, "definitions": []})
    for node in (read, sort, project):
        node.update(stage_id=19 if node is project else 8, physical_properties_present=True, complete=False)
    f.raw.update(stage_graph_present=True, logical_complete=False)
    connection = {"from": 8, "to": 19, "output_index": 0, "kind": "Merge", "used_ids": ["1"]}
    f.raw["stage_graph"].update(stage_ids=[8, 19], connections=[connection])
    stages = [{"id": "s0", "inputs": [], "nodes": [read["id"], sort["id"]], "source_storage": scan["storage"],
               "outputs": [{"index": 0, "node": sort["id"]}]},
              {"id": "s1", "inputs": [sort["id"]], "nodes": [project["id"], root["id"]], "source_storage": None,
               "outputs": [{"index": 0, "node": root["id"]}]}]
    edge = {"id": "e0", "producer": "s0", "producer_output": 0, "consumer": "s1", "consumer_input": 0,
            "occurrence": 0, "kind": "merge", "order": [dict(key)]}
    f.raw["execution"] = {"reads": {read["id"]: scan}, "graph": {
        "assumptions": [], "root_stage": "s1", "stages": stages, "edges": [edge]}}
    return f.raw, connection, edge


class NativeRouteTest(unittest.TestCase):
    def test_merge_uses_the_producer_type_without_changing_the_capture(self):
        for dtype in ("Float", "Double", "Int32"):
            with self.subTest(dtype=dtype):
                raw, _, edge = ordered_stream(dtype)
                original = copy.deepcopy(raw)
                plan = Lowerer(raw, endpoint=True).run(parsed=True)
                output, = plan.stage_graph.stages[0].outputs
                producer = plan.plan.node_map()[output.node]
                merge, = plan.stage_graph.edges
                self.assertEqual(merge.order, producer.order)
                self.assertEqual(merge.order[0].comparison, FLOAT_ORDER_COMPARISON.get(dtype))
                self.assertEqual(raw, original)
                if dtype == "Double":
                    edge["order"][0]["comparison"] = "binary64_total_v1"
                    self.assertEqual(Lowerer(raw, endpoint=True).run(parsed=True), plan)

    def test_merge_rejects_stale_columns_and_unjustified_comparators(self):
        for field, value in (("column", "0"), ("nulls_first", False), ("comparison", "binary64_total_v1"),
                             ("comparison", None)):
            raw, _, edge = ordered_stream("Float")
            edge["order"][0][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(AdapterError):
                lower(raw)

    def test_shuffle_binds_hash_mode_key_order_and_used_columns(self):
        raw, connection, edge = ordered_stream("Int32")
        connection.update(kind="HashShuffle", keys=["0", "1"], used_ids=["1", "0"], hash_function=2, use_spilling=False)
        del edge["order"]
        edge.update(kind="hash_shuffle", keys=["0", "1"], hash_function="HashV2", use_spilling=False)
        self.assertEqual(lower(raw)["stage_graph"]["edges"][0]["keys"], ["0", "1"])
        for field, value in (("used_ids", ["0"]), ("used_ids", ["0", "1", "1"]), ("keys", ["1", "0"]),
                             ("hash_function", 0), ("hash_function", True), ("use_spilling", 0), ("from", 19)):
            with self.subTest(field=field, value=value), self.assertRaises(AdapterError):
                changed = copy.deepcopy(raw)
                changed["stage_graph"]["connections"][0][field] = value
                lower(changed)
