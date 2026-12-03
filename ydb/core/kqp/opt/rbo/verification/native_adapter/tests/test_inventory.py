import copy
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
