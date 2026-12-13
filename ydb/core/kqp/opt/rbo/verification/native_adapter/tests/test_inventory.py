import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from native_adapter.archive import AdapterError, NativeArchive
from native_adapter.inventory import compare, inventory
from .test_adapter import Fixture


class InventoryTest(unittest.TestCase):
    def test_shapes_track_literals_multiplicity_and_site(self):
        old = Fixture().raw
        new = copy.deepcopy(old)
        predicate, = new["operators"][1]["expressions"]
        new["operators"][1]["expressions"].append({**predicate, "role": "second_predicate"})
        rows = compare(NativeArchive(old), NativeArchive(new))
        self.assertEqual({r["change"] for r in rows}, {"more_sites"})
        self.assertEqual(next(r["result"] for r in rows if r["call"] == ">"), "Bool")
        predicate["role"] = "new_role"
        new["operators"][1]["expressions"].pop()
        self.assertEqual({r["change"] for r in compare(NativeArchive(old), NativeArchive(new))}, {"site_changed"})
        literal = next(n for n in new["expressions"] if bytes.fromhex(n["content_hex"]) == b"10")
        literal["content_hex"] = "3131"
        rows = compare(NativeArchive(old), NativeArchive(new))
        self.assertEqual({r["change"] for r in rows if r["call"] == ">"}, {"introduced", "removed"})

    def test_rule_attribution_requires_adjacent_consistent_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = []
            events = [{"name": "First", "stage": "Test", "kind": "RULE_APPLICATION", "ordinal": 1},
                      {"name": "Second", "stage": "Test", "kind": "ATOMIC_STAGE_COMMIT", "ordinal": 2}]
            for i in (1, 2):
                directory = root / str(i)
                directory.mkdir()
                boundaries = []
                for j, side in enumerate(("Initial", "Prefix")):
                    name = f"native-structure-{j}.json"
                    (directory / name).write_text(json.dumps(Fixture().raw))
                    boundaries.append({"boundary": side, "result_ordinal": 0, "root_ordinal": 0, "root_count": 1,
                                       "result_count": 1, "native_structure": name, "native_structure_error": "",
                                       "transformation_count": i * j, "events": events[:i * j]})
                path = directory / "attempt.json"
                path.write_text(json.dumps({"query_path": "test.yql", "requested_ordinal": i, "boundaries": boundaries}))
                paths.append(path)
            self.assertIsNone(inventory(paths[1])["pairs"][0]["event"])
            self.assertEqual(inventory(paths[1], paths[0])["pairs"][0]["event"], events[1])
            record = json.loads(paths[1].read_text())
            record["boundaries"][1]["events"][0]["name"] = "Different"
            paths[1].write_text(json.dumps(record))
            with self.assertRaisesRegex(AdapterError, "divergent"):
                inventory(paths[1], paths[0])

    def test_selected_ordinal_in_a_later_root(self):
        events = [{"name": "Push", "stage": "Test", "kind": "RULE_APPLICATION", "ordinal": i} for i in (1, 2)]
        with tempfile.TemporaryDirectory() as tmp:
            paths = []
            for ordinal in (1, 2):
                directory = Path(tmp) / str(ordinal)
                directory.mkdir()
                boundaries = []
                for i, side in enumerate(("Initial", "Initial", "Initial", "Final", "Prefix")):
                    name = f"native-structure-{i}.json"
                    (directory / name).write_text(json.dumps(Fixture().raw))
                    root = i % 3
                    history = events[:ordinal] if side == "Prefix" else []
                    boundaries.append({"boundary": side, "root_ordinal": root, "root_count": 3,
                                       "result_ordinal": 2 - root, "result_count": 3, "native_structure": name,
                                       "native_structure_error": "", "transformation_count": len(history), "events": history})
                record = {"query_path": "test.yql", "requested_root": 1, "requested_ordinal": ordinal,
                          "preparation_succeeded": False, "boundaries": boundaries}
                path = directory / "attempt.json"
                path.write_text(json.dumps(record))
                paths.append(path)
            # The frozen Initial predates earlier roots' rewrites to shared nodes.
            self.assertIsNone(inventory(paths[0])["pairs"][0]["event"])
            with self.assertRaisesRegex(AdapterError, "lacks a before-plan"):
                inventory(paths[0], files_only=True)
            first = json.loads(paths[0].read_text())
            entry = paths[0].parent / "native-root-input-1.json"
            entry.write_text(json.dumps(Fixture().drop_filter()))
            metadata = {"file": entry.name, "sha256": hashlib.sha256(entry.read_bytes()).hexdigest()}
            for bad in ({"error": "missing catalog"}, {**metadata, "file": "native-structure-1.json"},
                        {**metadata, "file": "../" + entry.name}, {**metadata, "sha256": "0" * 64}):
                first["boundaries"][-1]["native_root_input"] = bad
                paths[0].write_text(json.dumps(first))
                with self.assertRaisesRegex(AdapterError, "native root input"):
                    inventory(paths[0], files_only=True)
            first["boundaries"][-1]["native_root_input"] = metadata
            paths[0].write_text(json.dumps(first))
            first_pair, = inventory(paths[0], files_only=True)["pairs"]
            self.assertEqual(first_pair["event"], events[0])
            self.assertEqual(first_pair["paths"]["before"], entry)
            self.assertEqual(first_pair["paths"]["observation"].name, "native-structure-1.json")
            self.assertNotEqual(first_pair["hashes"]["before"], first_pair["hashes"]["observation"])
            self.assertEqual(inventory(paths[0])["pairs"][0]["before_sha256"], metadata["sha256"])
            for original, index, path in ((first, 1, paths[0]), (record, -1, paths[1])):
                changed = copy.deepcopy(original)
                changed["boundaries"][index]["native_root_input"] = metadata
                path.write_text(json.dumps(changed))
                with self.assertRaisesRegex(AdapterError, "unexpected native root input"):
                    inventory(path)
                path.write_text(json.dumps(original))
            pair, = inventory(paths[1], paths[0])["pairs"]
            self.assertEqual((pair["root"], pair["result"], pair["event"]), (1, 1, events[1]))
            for field, value in (("requested_root", 2), ("requested_ordinal", 3), ("preparation_succeeded", True)):
                paths[1].write_text(json.dumps({**record, field: value}))
                with self.assertRaises(AdapterError):
                    inventory(paths[1])
            paths[1].write_text(json.dumps(record))
            sibling = paths[1].parent / boundaries[3]["native_structure"]
            sibling.write_text(sibling.read_text() + "\n")
            with self.assertRaisesRegex(AdapterError, "sibling"):
                inventory(paths[1], paths[0])
            # A legacy attempt cannot opt in to accepting missing later roots.
            del record["requested_root"]
            paths[1].write_text(json.dumps(record))
            with self.assertRaisesRegex(AdapterError, "incomplete capture"):
                inventory(paths[1])
