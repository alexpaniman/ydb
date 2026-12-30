"""An archive mutation must pass the native reader and an unchanged control."""

from collections import Counter
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from native_adapter.archive import AdapterError
from native_adapter.tests.test_adapter import Fixture, hx
from offline.corpus import OfflineError, digest, read_json
from offline.history import native, native_edits
from offline.history.native_cases import DATABASES, EXPERIMENTS, STAGES, Experiment
from offline.history.outcome import with_control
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
        self.assertEqual(sum(len(t.stages) for t in EXPERIMENTS if t.edit), 24)
        self.assertEqual(Counter(t.expected for t in EXPERIMENTS if not t.edit),
                         {"DETECTED": 4, "EQUIVALENT": 5, "SCHEMA_MISMATCH": 1, "OUTSIDE": 1})
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            prepare(root, "optimizer-history")
            inputs = read_json(root / "inputs.json")
            self.assertEqual(inputs.keys(), {t.query + ".sql" for t in EXPERIMENTS})
            for name, metadata in inputs.items():
                self.assertEqual(metadata["sha256"], digest(root / "queries" / name))

    def test_only_a_proved_baseline_can_earn_a_detection(self):
        for status in ("UNSUPPORTED", "COUNTEREXAMPLE", "UNKNOWN", "SCHEMA_MISMATCH"):
            for side in ("verdict", "explicit"):
                control = {s: {"status": status if s == side else "VERIFIED_BOUNDED"} for s in ("verdict", "explicit")}
                self.assertEqual(with_control("DETECTED", control), "CONTROL_FAILED")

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
