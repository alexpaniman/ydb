"""An archive mutation must pass the native reader and an unchanged control."""

from collections import Counter
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from native_adapter.archive import AdapterError
from native_adapter.tests.test_adapter import Fixture, hx
from offline.corpus import OfflineError, digest, read_json
from offline.history import native, native_edits
from offline.history.native_cases import DATABASES, EXPERIMENTS, STAGES, Experiment
from offline.history.outcome import comparison_outcome, with_control
from offline.history.runner import run_history


SOLVER = os.environ.get("RBO_Z3")


def fixture(root):
    """Two copies of the same captured x > 10 program at one logical stage."""
    query = "Filter-01.sql"
    directory = root / "logical" / query
    directory.mkdir(parents=True)
    (root / "queries").mkdir()
    (root / "schema.sql").write_text("CREATE TABLE t (k Int32, x Int32, PRIMARY KEY (k));")
    sql = root / "queries" / query
    sql.write_text("SELECT k AS key, x AS value FROM t WHERE x > 10;")
    (root / "inputs.json").write_text(json.dumps({query: {"sha256": digest(sql)}}))
    plan = Fixture().raw
    plan["catalog"]["tables"][0]["name"] = "path:/Root/t;"
    plan["operators"][2]["fields"]["table_identity"] = "path:/Root/t;"
    boundaries = []
    for index, role in enumerate(("Initial", "Prefix")):
        name = f"native-structure-{index}.json"
        (directory / name).write_text(json.dumps(plan))
        boundaries.append(dict(boundary=role, root_count=1, root_ordinal=0, result_count=1, result_ordinal=0,
                               native_structure=name, native_structure_error=""))
    boundaries[1]["completed_stage"] = STAGES["logical"]
    record = dict(query_path=query, query_mode="generic", requested_stage=STAGES["logical"], boundaries=boundaries)
    (directory / "attempt.json").write_text(json.dumps(record))
    return directory


def inclusive(raw):
    op, = (e for e in raw["expressions"] if e["content_hex"] == hx(">") and e["kind"] == "Callable")
    op["content_hex"] = hx(">=")
    return op["id"]


class NativeHistoryTest(unittest.TestCase):
    def test_inventory_and_sql(self):
        from tools.regression_inputs import prepare
        names = {t.name for t in EXPERIMENTS}
        self.assertEqual(len(names), len(EXPERIMENTS))
        self.assertEqual(DATABASES.keys(), {t.name for t in EXPERIMENTS if t.expected == "DETECTED"})
        stages = Counter(stage for test in EXPERIMENTS if test.edit for stage in test.stages)
        self.assertEqual(stages, {"logical": 13, "cbo": 15, "final": 18})
        self.assertEqual(Counter(t.expected for t in EXPERIMENTS if not t.edit),
                         {"DETECTED": 5, "EQUIVALENT": 7, "SCHEMA_MISMATCH": 1, "DOMAIN_EXCLUSION": 1})
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            prepare(root, "optimizer-history")
            inputs = read_json(root / "inputs.json")
            self.assertEqual(inputs.keys(), {t.query + ".sql" for t in EXPERIMENTS})
            for name, metadata in inputs.items():
                self.assertEqual(metadata["sha256"], digest(root / "queries" / name))

    def test_only_the_identified_pre_layout_refusal_is_an_archive_gap(self):
        error = "StageGraph relies on an unsupported source co-partitioning assumption from shuffle elimination"
        table = {"name": "Mod"}
        catalog = {"tables": [table]}
        before = SimpleNamespace(raw={"catalog": catalog})
        after = SimpleNamespace(raw={"catalog": catalog, "execution_error": error})
        self.assertTrue(native._legacy_storage_capture(before, after))
        for change in ({"execution": {}}, {"execution_error": "other"}, {"catalog": {"tables": []}}):
            with self.subTest(change=change):
                self.assertFalse(native._legacy_storage_capture(before, SimpleNamespace(raw=after.raw | change)))
        table["modulo_column_shards"] = {"count": 2, "keys": ["a"]}
        self.assertFalse(native._legacy_storage_capture(before, after))

    def test_inference_requires_two_comparisons_to_the_same_column(self):
        registry = [dict(id=alias + col, alias_hex=hx(alias), column_hex=hx(col))
                    for alias in "abc" for col in ("id", "k")]
        registry.append(dict(id="other", alias_hex=hx("b"), column_hex=hx("k")))

        def pair(left, right):
            return dict(left=left, right=right, equal_nulls=False)

        def join(name, children, *pairs):
            return dict(id=name, kind="Join", children=children, fields=dict(join_kind="Inner", keys=list(pairs)))

        # Reverse both join sides relative to the written SQL.
        for rhs in ("bk", "other", "bid"):
            lower = join("j", ["c", "a"], pair("cid", "aid"))
            upper = join("k", ["b", "j"], pair("bk", "ak"), pair(rhs, "ck"))
            raw = dict(registry=registry, operators=[upper, lower])
            if rhs == "bk":
                self.assertEqual(native_edits.infer_integer_equality(raw), "j")
                self.assertEqual(lower["fields"]["keys"], [pair("cid", "aid"), pair("ck", "ak")])
                self.assertEqual(len(upper["fields"]["keys"]), 2)
            else:
                with self.assertRaises(AdapterError):
                    native_edits.infer_integer_equality(raw)
                self.assertEqual(lower["fields"]["keys"], [pair("cid", "aid")])

    def test_only_a_proved_baseline_can_earn_a_detection(self):
        for status in ("UNSUPPORTED", "COUNTEREXAMPLE", "UNKNOWN", "SCHEMA_MISMATCH"):
            for side in ("verdict", "explicit"):
                control = {s: {"status": status if s == side else "VERIFIED_BOUNDED"} for s in ("verdict", "explicit")}
                self.assertEqual(with_control("DETECTED", control), "CONTROL_FAILED")

    def test_domain_gap_must_be_the_same_unwrap_exclusion_in_both_runs(self):
        gap = {"status": "UNKNOWN", "in_domain_proof_method": "smt",
               "reason": "a model-domain exclusion is reachable within the bound (a required unwrap may receive NULL)"}
        evidence = {"verdict": gap, "explicit": gap}
        self.assertEqual(comparison_outcome(evidence, None), "DOMAIN_EXCLUSION")
        for side in evidence:
            for other in (dict(gap, reason="timeout"), dict(gap, in_domain_proof_method=None),
                          {"status": "VERIFIED_BOUNDED"}, {"status": "UNSUPPORTED"}):
                result = {**evidence, side: other}
                self.assertNotEqual(comparison_outcome(result, None), "DOMAIN_EXCLUSION")

    def test_input_identity_and_stage_are_checked(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            path = fixture(root)
            record = read_json(path / "attempt.json")
            metadata = read_json(root / "inputs.json")

            def load():
                return native._load(root, "logical", "Filter-01", metadata)

            load()
            for field, value in (("requested_stage", "Invoke CBO"), ("query_path", "other.sql")):
                (path / "attempt.json").write_text(json.dumps({**record, field: value}))
                with self.assertRaises(AdapterError):
                    load()
            for key, value in (("native_structure", "native-structure-0.json"), ("result_count", True),
                               ("completed_stage", STAGES["cbo"])):
                bad = dict(record)
                bad["boundaries"] = [record["boundaries"][0], {**record["boundaries"][1], key: value}]
                (path / "attempt.json").write_text(json.dumps(bad))
                with self.assertRaises(AdapterError):
                    load()
            (path / "attempt.json").write_text(json.dumps(record))
            (root / "queries" / path.name).write_text("SELECT 1;")
            with self.assertRaisesRegex(AdapterError, "changed SQL"):
                load()

    def test_ambiguous_edits_cannot_silently_change_a_different_node(self):
        raw = {"operators": [{"kind": "Join", "fields": {"join_kind": "Left"}}] * 2}
        with self.assertRaisesRegex(AdapterError, "exactly one"):
            native_edits.null_rejecting(raw)

    def test_hash_edit_needs_a_driving_lookup_and_consistent_native_algorithm(self):
        shuffle = dict(id="e", kind="hash_shuffle", producer="r", producer_output=0, consumer="join",
                       keys=["k"], hash_function="ColumnShardHashV1")
        connection = {"kind": "HashShuffle", "from": 2, "to": 3, "output_index": 0, "keys": ["k"], "hash_function": 1}
        edges = [shuffle, dict(kind="map", producer="lookup", consumer="join")]
        raw = dict(execution=dict(graph=dict(edges=edges, stages=[dict(id=k) for k in ("s", "lookup", "r", "join")])),
                   stage_graph=dict(stage_ids=[0, 1, 2, 3], connections=[connection]))
        with self.assertRaisesRegex(AdapterError, "driving StreamLookup"):
            native_edits.lose_lookup_hash(raw)
        edges.append(dict(kind="stream_lookup", producer="s", consumer="lookup"))
        connection["hash_function"] = 2
        with self.assertRaisesRegex(AdapterError, "native ColumnShardHashV1"):
            native_edits.lose_lookup_hash(raw)
        connection["hash_function"] = 1
        self.assertEqual(native_edits.lose_lookup_hash(raw), "e")
        self.assertEqual((shuffle["hash_function"], connection["hash_function"]), ("HashV2", 2))

    def test_reordered_join_needs_the_filter_on_the_grouped_column(self):
        expressions = [
            dict(id="test", kind="Lambda", children=["args", "eq"]),
            dict(id="eq", kind="Callable", content_hex=hx("=="), children=["l", "r"]),
            dict(id="l", kind="Callable", content_hex=hx("Member"), children=["row", "x"]),
            dict(id="r", kind="Callable", content_hex=hx("Member"), children=["row", "y"]),
            dict(id="x", kind="Atom", content_hex=hx("minimum")),
            dict(id="y", kind="Atom", content_hex=hx("third")),
        ]
        parent = dict(id="parent", kind="Map", children=["test_rows"])
        predicate = dict(id="test_rows", kind="Filter", children=["join"],
                         expressions=[dict(role="predicate", root="test")])
        join = dict(id="join", kind="Join", fields=dict(join_kind="Left", keys=[]), children=["other", "agg"])
        group = dict(id="agg", kind="Aggregate", fields=dict(traits=[dict(function="min", output="minimum")]),
                     children=["source"])
        raw = dict(operators=[parent, predicate, join, group], expressions=expressions,
                   registry=[dict(id="third", alias_hex=hx("c"), column_hex=hx("id"))])
        expressions[-1]["content_hex"] = hx("unrelated")
        with self.assertRaisesRegex(AdapterError, "unexpected residual"):
            native_edits.lose_grouped_equality(raw)
        expressions[-1]["content_hex"] = hx("third")
        self.assertEqual(native_edits.lose_grouped_equality(raw), "test_rows")
        self.assertEqual(parent["children"], ["join"])
        self.assertEqual(raw["operators"], [parent, join, group])

    def test_late_cast_updates_both_copies_of_the_route(self):
        graph = {"stages": [
            {"id": "s0", "source_storage": "column", "nodes": ["read", "cast"], "outputs": [{"index": 0, "node": "cast"}]},
            {"id": "s1", "source_storage": None, "nodes": ["join"]}],
            "edges": [{"kind": "hash_shuffle", "keys": ["new"], "producer": "s0", "consumer": "s1",
                       "id": "e", "producer_output": 0, "consumer_input": 1}]}
        stages = {"stage_ids": [17, 18], "connections": [
            {"from": 17, "to": 18, "kind": "HashShuffle", "keys": ["new"], "used_ids": ["new"], "output_index": 0}]}
        raw = {"stage_graph": stages, "execution": {"graph": graph}, "operators": [
            {"kind": "Read", "id": "read", "fields": {"columns": [{"id": "old"}]}},
            {"kind": "Map", "id": "cast", "stage_id": 17, "fields": {"definitions": [{"output": "new"}]}},
            {"kind": "Join", "id": "join"}]}
        self.assertEqual(native_edits.late_cast(raw), "e")
        self.assertEqual(graph["edges"][0]["keys"], ["old"])
        self.assertEqual(stages["connections"][0]["keys"], ["old"])
        self.assertEqual(stages["connections"][1]["from"], stages["connections"][0]["to"])
        self.assertEqual(graph["edges"][0]["consumer"], graph["stages"][2]["id"])
        self.assertEqual(graph["stages"][2]["nodes"], ["cast"])
        self.assertEqual(graph["edges"][1]["consumer_input"], 1)
        self.assertEqual(graph["edges"][1]["kind"], "map")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_native_injection_replays_and_keeps_source_archives(self):
        test = Experiment("inclusive", "Filter-01", ("logical",), "include the endpoint", inclusive)
        with tempfile.TemporaryDirectory() as work, patch.object(native, "EXPERIMENTS", (test,)), patch.dict(
                DATABASES, {"inclusive": {"t": [{"k": 1, "x": 10}]}}, clear=True):
            root = Path(work)
            directory = fixture(root)
            path = directory / "native-structure-1.json"
            original = digest(path)
            report = root / "result.json"
            with self.assertRaisesRegex(OfflineError, "unknown native experiment"):
                run_history(report, Path(SOLVER), native_captures=root, selected=["unknown"])
            summary = run_history(report, Path(SOLVER), native_captures=root, selected=["inclusive"])
            self.assertTrue(summary["passed"], summary)
            self.assertEqual(summary["injected"], {"DETECTED": 1})
            self.assertEqual(summary["unmodified"], {})
            row, = read_json(report)["results"]
            self.assertEqual(row["sha256"]["candidate"], original)
            self.assertEqual(original, digest(path))
            self.assertNotEqual(row["edited_sha256"], original)
            self.assertEqual(row["control"]["explicit"]["status"], "VERIFIED_BOUNDED")
            self.assertEqual(row["fixed_replay"]["status"], "COUNTEREXAMPLE")
            self.assertEqual(row["replay"], "COUNTEREXAMPLE")
            self.assertEqual([(r["row_bound"], r["status"]) for r in row["structural_checks"]],
                             [(3, "DECLINED"), (10**18, "DECLINED")])
