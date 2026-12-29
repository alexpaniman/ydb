"""Import and replay checked adjacent native rule events."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from native_adapter.tests.test_adapter import Fixture
from native_adapter.tests.test_contracts import filtered
from offline.corpus import OfflineError, atomic_json, digest, load_corpus, read_json
from offline.rules import import_rules, report, select
from offline.runner import Limits, _checked_claim, run_corpus


SOLVER = os.environ.get("RBO_Z3")
PROVENANCE = {"export_kind": "synthetic", "description": "illustrative rule events"}


class GroupingInputTest(unittest.TestCase):
    def test_generated_totals_contrast_unique_and_repeated_values(self):
        from tools.regression_inputs import grouping_examples

        examples = list(grouping_examples())
        self.assertEqual(len(set(examples)), 18)
        self.assertEqual(sum("COUNT(DISTINCT id)" in q for q in examples), 3)
        self.assertEqual(sum("COUNT(DISTINCT b)" in q for q in examples), 3)
        self.assertIn("GROUP BY GROUPING SETS ((a, b), (a), (), ())", examples[10])
        self.assertIn("COUNT(DISTINCT b) AS n FROM `/Root/GroupingKeys` GROUP BY ROLLUP(a)", examples[15])


class DecimalSumInputTest(unittest.TestCase):
    def test_outer_side_controls_and_shared_reductions(self):
        from tools.regression_inputs import prepare

        with tempfile.TemporaryDirectory() as work:
            path = Path(work)
            prepare(path, "decimal-sums")
            inputs = read_json(path / "inputs.json")
            self.assertEqual(len(inputs), 15)
            for name, metadata in inputs.items():
                self.assertEqual(metadata["sha256"], digest(path / "queries" / name))

            def query(family, number):
                return (path / "queries" / f"Generated{family}Sum-{number:02}.sql").read_text()

            self.assertIn("AS a LEFT JOIN `/Root/b`", query("Outer", 1))
            self.assertIn("AS b LEFT JOIN `/Root/a`", query("Outer", 3))
            self.assertIn("AS b RIGHT JOIN `/Root/a`", query("Outer", 7))
            self.assertIn("AS b FULL JOIN `/Root/a`", query("Outer", 11))
            self.assertEqual(query("Shared", 2).count("SUM(v)"), 1)
            self.assertEqual(query("Shared", 2).count("FROM $s"), 2)
            self.assertEqual(query("Shared", 3).count("SUM(v)"), 2)


class RegressionInputTest(unittest.TestCase):
    def test_receipt_requires_exact_acknowledgement_for_both_conditional_directions(self):
        contract = dict(sha256="a" * 64, functions=[{"name": "Example.Score", "blocks": False}])
        report = {"assumed_total_udfs": contract, "assumptions": [{"kind": "total_deterministic_udfs", **contract}]}
        for base in ("VERIFIED_BOUNDED", "COUNTEREXAMPLE"):
            verdict = {**report, "status": base + "_CONDITIONAL"}
            self.assertEqual(_checked_claim(verdict, contract)["status"], base)
            self.assertEqual(verdict["status"], base + "_CONDITIONAL")
            for corrupted, expected in (
                (verdict, None),
                (dict(verdict, status=base), contract),
                (dict(verdict, assumptions=[]), contract),
                (dict(verdict, assumed_total_udfs=None), contract),
                ({"status": base + "_CONDITIONAL"}, None),
                (verdict, dict(contract, functions=[{"name": "Example.Score", "blocks": 0}])),
            ):
                with self.assertRaises(OfflineError):
                    _checked_claim(corrupted, expected)

    def test_verifier_cases_are_independent_of_optimizer_test_files(self):
        from tools import regression_inputs as inputs

        for suite, count in (("sets", 19), ("grouped-distinct", 23), ("grouping", 25), ("decimal-joins", 41),
                             ("decimal-ranges-row", 20), ("decimal-ranges-column", 20), ("exclusive-ranges", 32)):
            with self.subTest(suite=suite), tempfile.TemporaryDirectory() as work:
                path = Path(work)
                with patch.object(inputs, "RBO", path / "absent"):
                    inputs.prepare(path, suite)
                cases = read_json(path / "inputs.json")
                self.assertEqual(len(cases), count)
                self.assertIn("CREATE TABLE", (path / "schema.sql").read_text())
                for name, meta in cases.items():
                    source = Path(inputs.__file__).parents[1] / meta["source"]
                    self.assertTrue(source.is_file(), meta["source"])
                    sql = path / "queries" / name
                    self.assertEqual(digest(sql), meta["sha256"])
                    self.assertIn("SELECT ", sql.read_text().upper())

    def test_tagged_inputs_keep_sql_statements_and_reject_duplicate_cases(self):
        from tools.regression_inputs import saved_inputs

        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "sample.sql"
            schema = "CREATE TABLE t (k Int32);"
            query = "PRAGMA YqlSelect = 'force';\nSELECT k FROM t INTERSECT SELECT 0 + 1;"
            case = f"\n-- Example-01\n{query}\n"
            path.write_text(schema + case)
            self.assertEqual(saved_inputs(path), (schema, {"Example-01.sql": query}))
            for bad in (schema, schema + case + case, schema + "\n-- Empty-01\n"):
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    saved_inputs(path)


class RuleTest(unittest.TestCase):
    def test_sweep_cache_rechecks_source_even_when_size_and_time_match(self):
        from offline.cached_native import command, sweep_cache

        with sweep_cache(8) as cache:
            # Run the same command against a tiny adapter. Prepare it in a
            # separate prefix to exercise the real cache writer.
            entry = self.root / "native_adapter"
            entry.mkdir()
            (entry / "__init__.py").write_text("")
            module = entry / "cli.py"
            module.write_text("def main(): print('old')\n")
            stat = module.stat()
            root = Path(__file__).resolve().parents[2]
            env = {**os.environ, "PYTHONPATH": os.pathsep.join(map(str, (self.root.resolve(), root)))}
            prefix = cache / "fixture"

            def invoke(*args):
                return subprocess.check_output([*command(prefix), *args], cwd=self.root, env=env, text=True)

            invoke("--prepare")
            pyc, = [p for p in prefix.rglob("cli.*.pyc") if str(self.root.resolve()) in str(p)]
            self.assertEqual(int.from_bytes(pyc.read_bytes()[4:8], "little"), 3)
            self.assertEqual(invoke(), "old\n")
            module.write_text("def main(): print('new')\n")
            os.utime(module, ns=(stat.st_atime_ns, stat.st_mtime_ns))
            self.assertEqual(invoke(), "new\n")
        self.assertFalse(cache.exists())
        self.assertEqual(invoke(), "new\n")

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.queries = self.root / "queries"
        self.queries.mkdir()
        (self.queries / "sample.sql").write_text("SELECT k, x FROM T WHERE x > 10;")
        self.captures = self.root / "capture"
        self.corpus = self.root / "corpus"
        self.events = [{"ordinal": n, "name": name, "stage": "Example", "kind": "RULE_APPLICATION"}
                       for n, name in enumerate(("Visit", "Change"), 1)]
        for n in (1, 2, None):
            self.record(n)

    def record(self, ordinal, *, initial=None, final=None, events=None):
        directory = self.captures / (f"step-{ordinal:02d}" if ordinal else "history") / "sample.sql"
        directory.mkdir(parents=True, exist_ok=True)
        for i, raw in enumerate((initial, final)):
            atomic_json(directory / f"native-structure-{i}.json", raw or Fixture().raw)
        events = events or self.events[:ordinal]
        base = dict(root_count=1, root_ordinal=0, result_count=1, result_ordinal=0, native_structure_error="")
        record = {"query_path": "sample.sql", "requested_ordinal": ordinal or 999, "boundaries": [
            dict(base, boundary="Initial", native_structure="native-structure-0.json", events=[], transformation_count=0),
            dict(base, boundary="Prefix" if ordinal else "Final", native_structure="native-structure-1.json",
                 events=events, transformation_count=len(events))]}
        atomic_json(directory / "attempt.json", record)

    def ingest(self):
        return import_rules(self.corpus, self.captures, self.queries, "unit", PROVENANCE)

    def verify_prefix(self, *args):
        from native_adapter.cli import main
        with redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()) as err:
            rc = main(["verify", *map(str, args), "--solver", SOLVER or "unused"])
        return rc, json.loads(out.getvalue() + err.getvalue())

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_prefix_command_uses_the_previous_prefix_and_keeps_initial_observation(self):
        self.record(1, final=Fixture().drop_filter())
        self.record(2, final=Fixture().drop_filter())
        first = self.captures / "step-01/sample.sql"
        second = self.captures / "step-02/sample.sql"
        rc, result = self.verify_prefix("--prefix", second / "attempt.json", "--previous", first,
                                        "--row-bounds", 1, 2)
        self.assertEqual(rc, 0, result)
        self.assertEqual([r["row_bound"] for r in result["results"]], [1, 2])
        for row in result["results"]:
            self.assertEqual(row["status"], "VERIFIED_BOUNDED")
            self.assertEqual(row["rewrite"], {"query": "sample.sql", "event": self.events[1],
                                              "root_ordinal": 0, "result_ordinal": 0})
            self.assertEqual(row["native_structure_sha256"], {
                "before": digest(first / "native-structure-1.json"),
                "after": digest(second / "native-structure-1.json"),
                "observation": digest(second / "native-structure-0.json")})

    def test_prefix_command_rejects_missing_or_ambiguous_evidence(self):
        first = self.captures / "step-01/sample.sql"
        second = self.captures / "step-02/sample.sql"
        for args in (("--previous", first), ("--prefix", second), ("--prefix", first, "--previous", first),
                     ("--prefix", first, "--observation", first), ("--prefix", first, "x", "y")):
            rc, result = self.verify_prefix(*args)
            self.assertEqual((rc, result["status"]), (2, "INVALID_ARGUMENT"), result)
        attempt = first / "attempt.json"
        record = read_json(attempt)
        record["boundaries"][1]["native_structure"] = record["boundaries"][0]["native_structure"]
        atomic_json(attempt, record)
        self.assertEqual(self.verify_prefix("--prefix", first)[1]["status"], "INVALID_ARGUMENT")

    def test_prefix_command_pins_bytes_across_resolution_and_proof(self):
        from native_adapter.inventory import resolve_rewrite
        first = self.captures / "step-01/sample.sql"

        def changed(prefix, previous):
            selection = resolve_rewrite(prefix, previous)
            atomic_json(first / "native-structure-1.json", Fixture().drop_filter())
            return selection

        with patch("native_adapter.inventory.resolve_rewrite", side_effect=changed):
            rc, result = self.verify_prefix("--prefix", first, "--explicit-rows")
        self.assertEqual((rc, result["status"]), (2, "UNSUPPORTED"), result)
        self.assertIn("changed after resolving", result["reason"])

    def test_prefix_command_rejects_malformed_selected_archives_during_verification(self):
        first = self.captures / "step-01/sample.sql"
        after = first / "native-structure-1.json"
        after.write_text('{"operators": [], "operators": []}')
        rc, result = self.verify_prefix("--prefix", first)
        self.assertEqual((rc, result["status"]), (2, "UNSUPPORTED"), result)
        self.assertIn("duplicate JSON key", result["reason"])
        # A corpus import has no immediate solver pass, so it must still
        # validate the selected archives before admitting either event.
        with self.assertRaisesRegex(OfflineError, "no importable comparisons.*duplicate JSON key"):
            self.ingest()

    def test_hash_and_event_continuity_are_required(self):
        self.record(2, initial=Fixture().drop_filter())
        (self.queries / "missing.sql").write_text("SELECT 1;")
        info = self.ingest()
        self.assertEqual(info["imported"], 1)
        self.assertEqual(set(info["capture_gaps"]), {"unit.sample.sql.r0.e002", "missing.sql"})
        self.assertEqual(len(select(self.corpus, stage="Example")), 1)
        with self.assertRaises(OfflineError):
            select(self.corpus, rule="Change")
        with self.assertRaises(OfflineError):
            self.ingest()

    def test_final_history_must_match_each_prefix(self):
        self.record(2, events=[self.events[0], self.events[1] | {"name": "Other"}])
        info = self.ingest()
        self.assertIn("diverges", info["capture_gaps"]["unit.sample.sql.r0.e002"])
        self.assertEqual(info["imported"], 1)

    def test_inactive_physical_rule_stage_does_not_make_cbo_logical(self):
        self.events[1]["stage"] = "Invoke CBO"
        for n in (1, 2, None):
            self.record(n)
        self.ingest()
        phases = [case["provenance"]["phase"] for case in load_corpus(self.corpus)["cases"]]
        self.assertEqual(phases, ["logical", "post_logical"])

    def test_import_pins_campaign_sql_and_schema(self):
        query = self.queries / "sample.sql"
        schema = self.root / "schema.sql"
        schema.write_text("CREATE TABLE T (k Int32, x Int32, PRIMARY KEY (k));")
        campaign = {"capture_binary_sha256": "a" * 64, "query_mode": "generic",
                    "query_sha256": {query.name: digest(query)}, "schema_sha256": digest(schema)}
        atomic_json(self.captures / "campaign.json", campaign)
        original = query.read_text()
        query.write_text("SELECT 1;")
        with self.assertRaisesRegex(OfflineError, "SQL files"):
            self.ingest()
        query.write_text(original)
        for path in self.captures.glob("*/*/attempt.json"):
            atomic_json(path, {**read_json(path), "query_mode": "generic"})
        self.assertEqual(self.ingest()["imported"], 2)
        case = load_corpus(self.corpus)["cases"][0]
        self.assertEqual(case["provenance"]["schema_sha256"], digest(schema))

    def test_capture_driver_retires_only_completed_queries(self):
        from tools.capture_rules import capture

        schema = self.root / "schema.sql"
        schema.write_text("CREATE TABLE T (k Int32, x Int32, PRIMARY KEY (k));")
        (self.queries / "single.sql").write_text("SELECT k FROM T;")
        output = self.root / "prepared"
        calls = []

        def fake(command, **kwargs):
            def value(flag):
                return command[command.index(flag) + 1]
            source = Path(value("--query-dir"))
            target = Path(value("--rbo-transformation-prefix-output"))
            ordinal = int(value("--rbo-transformation-prefix-ordinal"))
            calls.append((ordinal, sorted(p.name for p in source.iterdir())))
            for path in source.iterdir():
                folder = target / path.name
                folder.mkdir(parents=True)
                base = self.captures / target.name / "sample.sql"
                record = read_json(base / "attempt.json")
                record.update(query_mode="generic", query_path=str(path), requested_ordinal=ordinal)
                if path.name == "single.sql":
                    record["boundaries"][-1].update(events=self.events[:1], transformation_count=1)
                for item in record["boundaries"]:
                    atomic_json(folder / item["native_structure"], Fixture().raw)
                atomic_json(folder / "attempt.json", record)
            return unittest.mock.Mock(returncode=0)

        with patch("tools.capture_rules.subprocess.run", side_effect=fake), patch("builtins.print"):
            capture(schema, self.root, output, "generic", "b" * 40)
        self.assertEqual(calls, [(100000, ["sample.sql", "single.sql"]), (1, ["sample.sql", "single.sql"]),
                                 (2, ["sample.sql"])])
        result = import_rules(self.corpus, output, self.queries, "tests", read_json(output / "provenance.json"))
        self.assertEqual(result["imported"], 3)
        self.assertFalse(result["capture_gaps"])

    def multi_root_capture(self):
        for path in self.captures.glob("*/*/attempt.json"):
            record = read_json(path)
            a, b = record["boundaries"]

            def at(item, slot):
                index = slot + (0 if item["boundary"] == "Initial" else 2)
                return dict(item, root_count=2, result_count=2, root_ordinal=slot, result_ordinal=slot,
                            native_structure=f"native-structure-{index}.json")

            def write(target, *items, **kwargs):
                target.parent.mkdir(parents=True, exist_ok=True)
                for item in items:
                    atomic_json(target.parent / item["native_structure"], Fixture().raw)
                atomic_json(target, dict(record, boundaries=items, **kwargs))

            if b["boundary"] == "Final":
                write(path, at(a, 0), at(a, 1), at(b, 0), at(b, 1))
            else:
                complete = dict(at(b, 0), boundary="Final", events=[], transformation_count=0)
                for slot in (0, 1):
                    target = self.captures / f"root-{slot:02d}" / path.relative_to(self.captures)
                    write(target, at(a, 0), at(a, 1), *([complete] if slot else []), at(b, slot),
                          requested_root=slot, preparation_succeeded=False)
        return self.captures / "root-01" / "step-01" / "sample.sql"

    def test_multi_root_requires_adjacent_captures_after_previous_root_finished(self):
        self.multi_root_capture()
        info = self.ingest()
        self.assertEqual(info["imported"], 3, info)
        self.assertEqual(list(info["capture_gaps"]), ["unit.sample.sql.r1.e001"])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_first_rule_uses_root_entry_even_if_initial_matches_prefix(self):
        folder = self.multi_root_capture()
        record = read_json(folder / "attempt.json")
        entry = folder / "native-root-input-1.json"
        atomic_json(entry, Fixture().drop_filter())
        record["boundaries"][-1]["native_root_input"] = {"file": entry.name, "sha256": digest(entry)}
        atomic_json(folder / "attempt.json", record)
        info = self.ingest()
        self.assertEqual(info["imported"], 4, info)
        self.assertFalse(info["capture_gaps"])
        cases = {case["id"]: case["inputs"] for case in load_corpus(self.corpus)["cases"]}
        first = "unit.sample.sql.r1.e001"
        self.assertEqual(cases[first]["before"]["sha256"], digest(entry))
        self.assertEqual(cases[first]["observation"]["sha256"], cases[first]["after"]["sha256"])
        self.assertEqual(cases["unit.sample.sql.r1.e002"]["before"]["sha256"], cases[first]["after"]["sha256"])
        # Comparing Initial with Prefix would certify an identity. The
        # actual first rewrite adds a filter and must produce a witness.
        summary = run_corpus(self.corpus, self.root / "check", Path(SOLVER),
                             verifier_root=Path(__file__).resolve().parents[2], limits=Limits(rows=2))
        self.assertEqual(summary["counts"], {"COUNTEREXAMPLE": 1, "VERIFIED_BOUNDED": 3})
        rc, result = self.verify_prefix("--prefix", folder, "--rows", 2, "--explicit-rows")
        self.assertEqual((rc, result["status"]), (1, "COUNTEREXAMPLE"), result)
        self.assertEqual(result["native_structure_sha256"]["before"], digest(entry))
        self.assertEqual(result["rewrite"]["root_ordinal"], 1)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_explicit_replay_compares_the_original_pair_and_records_the_mode(self):
        from offline.cli import main

        self.ingest()
        direct, ordinary = self.root / "direct", self.root / "ordinary"
        for path, spec, extra in ((direct, "0/2", ["--explicit-rows", "--emit-smt"]), (ordinary, "1/2", [])):
            with patch("builtins.print"):
                code = main(["run", str(self.corpus), "--solver", SOLVER, "--shard", spec,
                             "--output", str(path), *extra])
            self.assertEqual(code, 0)
        self.assertTrue(read_json(direct / "configuration.json")["comparison"]["explicit_rows"])
        receipt, = direct.glob("*/receipt.json")
        verdict = read_json(receipt)["verdict"]
        self.assertEqual(verdict["status"], "VERIFIED_BOUNDED")
        self.assertIs(verdict["explicit_rows"], True)
        self.assertEqual(verdict["proof_method"], "smt")
        self.assertTrue(receipt.with_name("obligation.smt2").stat().st_size)
        with self.assertRaisesRegex(OfflineError, "different"):
            report(self.corpus, [direct, ordinary])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_explicit_run_ignores_saved_intermediate_proof_links(self):
        from offline.corpus import import_case

        original, middle = self.root / "original.json", self.root / "middle.json"
        atomic_json(original, Fixture().raw)
        atomic_json(middle, {"uninterpreted": "this archive cannot be a proof step"})
        import_case(self.corpus, "direct", {"export_kind": "synthetic", "description": "Direct comparison"},
                    scope="native-pair", before=original, after=original, observation=original, via=(middle,))
        output = self.root / "check"
        summary = run_corpus(self.corpus, output, Path(SOLVER), verifier_root=Path(__file__).resolve().parents[2],
                             limits=Limits(), explicit_rows=True)
        self.assertEqual(summary["counts"], {"VERIFIED_BOUNDED": 1})
        command = json.loads((output / "direct/command.json").read_bytes())
        self.assertIn("--explicit-rows", command)
        self.assertNotIn("--via", command)
        self.assertEqual(read_json(output / "direct/receipt.json")["verdict"]["proof_method"], "smt")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_merge_independent_shards(self):
        self.ingest()

        def part(spec):
            output = self.root / spec.replace("/", "-")
            run_corpus(self.corpus, output, Path(SOLVER), verifier_root=Path(__file__).resolve().parents[2],
                       limits=Limits(), shard=spec)
            return output

        summary = report(self.corpus, [part("0/2"), part("1/2")])
        self.assertEqual(summary["counts"], {"VERIFIED_BOUNDED": 2})
        self.assertEqual(summary["not_run"], 0)
        for spec in ("1", "3/2", "0/3", "-1/1", "0/0"):
            with self.assertRaisesRegex(OfflineError, "--shard"):
                part(spec)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_sweep_counts_changed_logical_including_unsupported(self):
        from offline.cli import main
        from offline.sweep import sweep

        self.record(2, final=filtered())
        self.ingest()
        output = self.root / "sweep"
        with patch("builtins.print"):
            code = main(["sweep", str(self.corpus), "--output", str(output), "--solver", SOLVER,
                         "--minimum-proof-percent", "50"])
        self.assertEqual(code, 1)
        result = read_json(output / "sweep.json")
        self.assertEqual(result["logical"]["proof_percent"], 50)
        self.assertEqual(result["changed_logical"]["proof_percent"], 0)
        self.assertEqual(result["counts"], {"UNSUPPORTED": 1, "VERIFIED_BOUNDED": 1})
        self.assertFalse(result["meets_coverage"])
        self.assertEqual(result["settings"]["limits"]["solver_ms"], 45000)
        with self.assertRaisesRegex(OfflineError, "distinct"):
            sweep([self.corpus, self.corpus], output, Path(SOLVER), Limits(), 1, 50)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_select_report_and_pin_user_assumptions(self):
        self.record(2, final=filtered())
        self.assertEqual(self.ingest()["capture_gaps"], {})
        keys = select(self.corpus, rule="Change")
        self.assertEqual(keys, select(self.corpus, changed_only=True))
        self.assertEqual(len(load_corpus(self.corpus)["cases"]), 2)

        def run(name, **kwargs):
            path = self.root / name
            run_corpus(self.corpus, path, Path(SOLVER), verifier_root=Path(__file__).resolve().parents[2],
                       limits=Limits(), selected=keys, **kwargs)
            return path

        first = run("plain")
        summary = report(self.corpus, [first])
        self.assertEqual(summary["counts"], {"UNSUPPORTED": 1})
        self.assertEqual(summary["not_run"], 1)
        self.assertTrue(summary["rejected_signatures"])
        assumptions = self.root / "trusted.json"
        atomic_json(assumptions, {"format": "total-deterministic-udfs-v1", "functions": [
            dict(name="Example.Score", args=["Int32"], result="Int32?", automap=True, blocks=False)]})
        second = run("assumed", assume_total_udfs=assumptions)
        summary = report(self.corpus, [second])
        self.assertEqual(summary["changed"], {"VERIFIED_BOUNDED_CONDITIONAL": 1}, summary)
        self.assertIn("assumed_total_udfs", summary["settings"])
        with self.assertRaisesRegex(OfflineError, "different"):
            report(self.corpus, [first, second])
        with self.assertRaisesRegex(OfflineError, "repeated"):
            report(self.corpus, [first, first])
        atomic_json(second / "udfs.json", {**read_json(assumptions), "functions": [
            dict(name="Other.Score", args=["Int32"], result="Int32?", automap=True, blocks=False)]})
        with self.assertRaisesRegex(OfflineError, "assumptions changed"):
            report(self.corpus, [second])
