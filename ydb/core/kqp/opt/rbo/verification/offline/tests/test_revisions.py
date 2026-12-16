"""Denominators, input integrity, and selection for revision comparisons."""

from pathlib import Path
import tempfile
import unittest

from offline.corpus import OfflineError, atomic_json, digest, load_corpus, read_json
from tools.capture_stage import identities
from tools.compare_revisions import import_stages
from tools.generate_rules import generate


class RevisionTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.inputs = self.root / "inputs"
        (self.inputs / "queries").mkdir(parents=True)
        (self.inputs / "schema.sql").write_text("CREATE TABLE t(k Int64);")
        (self.inputs / "queries/q.sql").write_text("SELECT k FROM t;")
        self.base = self.archive("a")

    def archive(self, version, *, initial=1, final=2, rule="r"):
        folder = self.root / version
        path = folder / "captures/q.sql"
        path.mkdir(parents=True)
        event = dict(name=rule, ordinal=1, stage="s", kind="RULE_APPLICATION")
        common = dict(root_count=1, root_ordinal=0, result_ordinal=0, result_count=1)
        record = dict(query_path="q.sql", query_mode="generic", benchmark_column_store=False, language_version=1,
                      requested_stage="s", boundaries=[
                          dict(common, boundary="Initial", native_structure="i.json", events=[], transformation_count=0),
                          dict(common, boundary="Prefix", native_structure="f.json", completed_stage="s",
                               events=[event], transformation_count=1)])
        atomic_json(path / "attempt.json", record)
        atomic_json(path / "i.json", {"node": initial})
        atomic_json(path / "f.json", {"node": final})
        atomic_json(folder / "campaign.json", dict(identities(self.inputs), stage="s", query_mode="generic",
                    capture_binary_sha256=version * 64, source_revision=version * 40,
                    files={"q.sql": {p.name: digest(p) for p in path.iterdir()}}))
        return folder

    def compare(self, version, **kwargs):
        return import_stages(self.inputs, self.archive(version, **kwargs), self.base, self.root / ("out-" + version))

    def test_selects_history_or_plan_difference(self):
        self.assertEqual(self.compare("b")["unchanged"], ["q.sql"])
        self.assertEqual(self.compare("c", rule="other")["imported"], 2)
        self.assertTrue(self.compare("d", final=3)["selected"]["q.sql"][0]["plan_changed"])
        case, stage = load_corpus(self.root / "out-d")["cases"]
        self.assertEqual(case["provenance"]["base"]["source_revision"], "a" * 40)
        self.assertNotEqual(case["inputs"]["before"]["sha256"], stage["inputs"]["before"]["sha256"])
        self.assertEqual(case["inputs"]["observation"]["sha256"], stage["inputs"]["before"]["sha256"])

    def test_different_initial_or_lost_root_retains_only_candidate(self):
        for version in ("b", "c"):
            if version == "c":
                (self.base / "captures/q.sql/attempt.json").unlink()
            result = self.compare(version, initial=3)
            self.assertIn("q.sql", result["capture_gaps"])
            self.assertEqual(result["imported"], 1)
            self.assertEqual(load_corpus(self.root / ("out-" + version))["cases"][0]["id"], "stage.q.sql.r0")

    def test_intermediate_change_is_caught_even_when_undone(self):
        candidate = self.archive("b")

        def trace(folder, middle):
            root = folder / "captures/q.sql"
            attempt = read_json(root / "attempt.json")
            boundary = attempt["boundaries"][1]
            first, = boundary["events"]
            second = dict(first, ordinal=2, name="undo")
            boundary.update(transformation_count=2, events=[first, second])
            atomic_json(root / "attempt.json", attempt)
            campaign = read_json(folder / "campaign.json")
            files = campaign["files"]["q.sql"]
            files["attempt.json"] = digest(root / "attempt.json")
            atomic_json(folder / "campaign.json", campaign)
            steps = {}
            for event, previous, current in ((first, files["i.json"], middle), (second, middle, files["f.json"])):
                steps["q.sql", 0, event["ordinal"]] = dict(provenance=dict(event=event, result_ordinal=0),
                    inputs=dict(before=dict(sha256=previous), after=dict(sha256=current),
                                observation=dict(sha256=files["i.json"])))
            return steps

        traces = dict(base=trace(self.base, "a" * 64), candidate=trace(candidate, "b" * 64))
        normal = import_stages(self.inputs, candidate, self.base, self.root / "normal")
        self.assertEqual(normal["unchanged"], ["q.sql"])
        checked = import_stages(self.inputs, candidate, self.base, self.root / "checked", traces=traces)
        change, = checked["selected"]["q.sql"]
        self.assertFalse(change["plan_changed"])
        self.assertNotEqual(change["base_steps"][0], change["candidate_steps"][0])
        del traces["candidate"]["q.sql", 0, 1]
        partial = import_stages(self.inputs, candidate, self.base, self.root / "partial", traces=traces)
        self.assertIn("q.sql", partial["capture_gaps"])
        self.assertEqual(partial["imported"], 2)

    def test_tampering_is_not_unchanged(self):
        altered = self.archive("b")
        atomic_json(altered / "captures/q.sql/f.json", {"node": 55})
        summary = import_stages(self.inputs, altered, self.base, self.root / "out")
        self.assertEqual(summary["unchanged"], [])
        self.assertIn("q.sql", summary["capture_gaps"])
        (self.inputs / "schema.sql").write_text("changed")
        with self.assertRaisesRegex(OfflineError, "schema"):
            self.compare("c")

    def test_generated_inputs(self):
        manifest = generate(self.root / "generated")
        self.assertEqual(len({case["sha256"] for case in manifest.values()}), 2304)
        self.assertEqual({case["family"] for case in manifest.values()},
                         {"membership", "outer_join", "scalar", "top", "grouped", "correlated"})

    def test_scalar_limits_slice_the_result_outside_the_correlated_lookup(self):
        directory = self.root / "limits"
        manifest = generate(directory, scalar_limits=True)
        self.assertEqual(len({case["sha256"] for case in manifest.values()}), 102)
        self.assertEqual(manifest["skip-16-13.sql"]["link"], "l.k = r.id")
        query = (directory / "queries" / "skip-16-13.sql").read_text()
        self.assertIn("r.v IS NOT NULL) AS x", query)
        self.assertTrue(query.endswith("ORDER BY l.id DESC LIMIT 1 OFFSET 1;\n"))
        self.assertNotIn("output-16-12.sql", manifest)
