"""Batch checks must agree with fresh requests and must pin every plan."""

import hashlib
import io
from itertools import product
import json
import os
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from native_adapter import verify_corpus
from native_adapter.cli import main, load_for_verification
from native_adapter.tests.test_adapter import Fixture
from offline.corpus import OfflineError, import_case


SOLVER = os.environ.get("RBO_Z3")


def invoke(*args):
    out = io.StringIO()
    with redirect_stdout(out), redirect_stderr(out):
        code = main(list(map(str, args)))
    return code, json.loads(out.getvalue())


class CorpusTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        self.corpus = root / "corpus"
        fixture = Fixture()
        self.original = root / "original.json"
        self.original.write_text(json.dumps(fixture.raw))
        self.changed = root / "changed.json"
        self.changed.write_text(json.dumps(fixture.drop_filter()))

    def add(self, name, before, after, *, rule="Example", **extra):
        provenance = {"export_kind": "synthetic", "description": "test scan",
                      "event": {"stage": "Filters", "name": rule}}
        return import_case(self.corpus, name, provenance, scope="native-pair", before=before, after=after,
                           observation=before, **extra)

    def test_cache_pins_each_file_and_separates_decoding_modes(self):
        copy = self.original.with_name("copy.json")
        copy.write_bytes(self.original.read_bytes())
        digest = hashlib.sha256(copy.read_bytes()).hexdigest()
        expected = {self.original: digest, copy: digest}
        cache = verify_corpus.PlanCache()
        with patch.object(verify_corpus, "load_for_verification", wraps=load_for_verification) as decode:
            left = cache.load(self.original, expected=expected, allow_native_context=True)
            self.assertIs(cache.load(copy, expected=expected, allow_native_context=True)[0], left[0])
            self.assertEqual(decode.call_count, 1)
            cache.load(copy, expected=expected, observation=True)
            cache.load(copy, expected=expected, allow_native_context=True, explicit_rows=True)
            self.assertEqual(decode.call_count, 3)
            copy.write_bytes(self.changed.read_bytes())
            with self.assertRaisesRegex(OfflineError, "changed before reuse"):
                cache.load(copy, expected=expected, allow_native_context=True)
            with self.assertRaisesRegex(OfflineError, "changed during decoding"):
                verify_corpus.PlanCache().load(copy, expected=expected)

    def test_invalid_selection_or_artifact_cannot_publish_partial_results(self):
        self.add("valid", self.original, self.original)
        damaged = self.add("invalid", self.changed, self.changed)
        for select in (["--rule", "Absent"], ["--case", "valid", "--case", "missing"]):
            code, result = invoke("verify-corpus", self.corpus, "--solver", "unused", *select)
            self.assertEqual((code, result["status"]), (2, "INVALID_ARGUMENT"))
        path = self.corpus / damaged["inputs"]["after"]["path"]
        path.write_bytes(self.original.read_bytes())
        for workers in (1, 2):
            for selection in ([], ["--case", "valid"]):
                code, result = invoke("verify-corpus", self.corpus, "--solver", "unused",
                                      "--workers", workers, *selection)
                self.assertEqual((code, result["status"]), (2, "INVALID_ARGUMENT"))
                self.assertNotIn("results", result)

    def test_initial_observation_reuses_before_but_checks_both_files(self):
        case = self.add("same", self.original, self.original)
        job = (self.corpus, [case], ["--rows", "2", "--solver", "unused"])
        with patch.object(verify_corpus, "load_for_verification", wraps=load_for_verification) as decode:
            (code, row), = verify_corpus._check_group(job)
        self.assertEqual(code, 0)
        hashes = row["verdict"]["native_structure_sha256"]
        self.assertEqual(hashes["observation"], hashes["before"])
        self.assertEqual(decode.call_count, 1)
        self.assertFalse(decode.call_args.kwargs["observation"])
        # Simulate replacement after manifest validation.
        path = self.corpus / case["inputs"]["observation"]["path"]
        path.write_bytes(self.changed.read_bytes())
        with self.assertRaisesRegex(OfflineError, "changed before reuse"):
            verify_corpus._check_group(job)

    def test_chain_order_keeps_branches_cycles_and_repeated_cases(self):
        edges = ["bc", "ab", "cd", "be", "ab", "ff", "xy", "yx", "hi", "gh"]
        cases = [{"id": i, "inputs": {"before": {"sha256": a}, "after": {"sha256": b}}}
                 for i, (a, b) in enumerate(edges)]
        ordered = [case["id"] for case in verify_corpus._chain_order(cases)]
        self.assertCountEqual(ordered, range(len(edges)))
        self.assertEqual(ordered[:3], [1, 0, 2])
        self.assertEqual(ordered.index(8), ordered.index(9) + 1)

    def test_chain_order_keeps_every_edge_of_small_multigraphs(self):
        # A digest can have many independent outgoing edges, even when
        # it also appears as a successor inside a cycle.
        edges = [{"inputs": {"before": {"sha256": a}, "after": {"sha256": b}}}
                 for a, b in product("abc", repeat=2)]
        for graph in product(edges, repeat=4):
            cases = [dict(edge, id=i) for i, edge in enumerate(graph)]
            self.assertEqual(sorted(c["id"] for c in verify_corpus._chain_order(cases)), [0, 1, 2, 3])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_scrambled_chain_decodes_each_plan_once_and_keeps_manifest_order(self):
        # Whitespace makes the archives byte-distinct while retaining the
        # same valid rewrite and one shared observation for every step.
        plans = []
        for i in range(8):
            path = self.original.with_name(f"step-{i}.json")
            path.write_bytes(self.original.read_bytes() + b" " * i)
            plans.append(path)
        provenance = {"export_kind": "synthetic", "description": "chain"}
        names = []
        for i in (0, 4, 2, 6, 1, 5, 3):
            name = f"case-{len(names)}"
            names.append(name)
            import_case(self.corpus, name, provenance, scope="native-pair", before=plans[i],
                        after=plans[i + 1], observation=plans[0])
        with patch.object(verify_corpus, "load_for_verification", wraps=load_for_verification) as decode:
            code, result = invoke("verify-corpus", self.corpus, "--solver", SOLVER, "--workers", 2)
        self.assertEqual(code, 0)
        self.assertEqual([row["case_id"] for row in result["results"]], names)
        self.assertEqual(sum(not c.kwargs["observation"] for c in decode.call_args_list), len(plans))
        self.assertEqual(sum(c.kwargs["observation"] for c in decode.call_args_list), 1)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_bound_sweeps_preserve_individual_proofs_and_witness_sizes(self):
        entries = [self.add("a-same", self.original, self.original),
                   self.add("b-changed", self.changed, self.original)]
        for bounds, mode in (([2, 10**18, 2], []), ([2, 0], ["--explicit-rows"])):
            flags = ["--solver", SOLVER, "--explain-proof", "--row-bounds", *bounds, *mode]
            code, result = invoke("verify-corpus", self.corpus, "--workers", 2, *flags)
            self.assertEqual(code, 1)
            self.assertEqual(result["row_bounds"], list(dict.fromkeys(bounds)))
            self.assertEqual(result["counts_by_bound"]["2"], {"VERIFIED_BOUNDED": 1, "COUNTEREXAMPLE": 1})
            self.assertEqual(len(result["results"]), len(entries))
            for entry, row in zip(entries, result["results"]):
                self.assertEqual(row["case_id"], entry["id"])
                paths = {k: self.corpus / v["path"] for k, v in entry["inputs"].items()}
                _, expected = invoke("verify", paths["before"], paths["after"],
                                     "--observation", paths["observation"], *flags)
                self.assertEqual(row["verdict"], expected)
            if mode:
                self.assertEqual(result["counts_by_bound"]["0"], {"VERIFIED_BOUNDED": 2})
                first = result["results"][0]["verdict"]["results"][0]
                self.assertEqual(first["proof_evidence"]["origin"], "symbolic_rows")
            else:
                self.assertEqual(result["counts_by_bound"][str(10**18)], result["counts_by_bound"]["2"])
                inherited, direct = result["results"][0]["verdict"]["results"]
                self.assertEqual(inherited["implied_by_row_bound"], 10**18)
                self.assertEqual(inherited["proof_origin"], "inherited")
                self.assertEqual(inherited["proof_evidence"], direct["proof_evidence"])
                self.assertEqual(direct["proof_evidence"]["bounds"]["row_bound"], 10**18)
                self.assertEqual(result["results"][1]["verdict"]["results"][1]["witness_row_bound"], 1)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_materialized_results_match_fresh_commands_in_manifest_order(self):
        entries = [
            self.add("a", self.original, self.original, rule="Copy"),
            self.add("b", self.changed, self.original),
            self.add("c", self.original, self.changed),
        ]
        flags = ["--solver", SOLVER, "--rows", "2"]
        for mode in ([], ["--explicit-rows"], ["--search-scalar-witness"], ["--explain-proof"]):
            expected = []
            for entry in entries:
                paths = {k: self.corpus / v["path"] for k, v in entry["inputs"].items()}
                _, verdict = invoke("verify", paths["before"], paths["after"], "--observation", paths["observation"],
                                    *flags, *mode)
                expected.append({"case_id": entry["id"], "case_sha256": entry["sha256"], "verdict": verdict})
            for workers in (1, 2):
                code, result = invoke("verify-corpus", self.corpus, *flags, *mode, "--workers", workers)
                self.assertEqual(code, 1)
                self.assertEqual(result["counts"], {"VERIFIED_BOUNDED": 1, "COUNTEREXAMPLE": 2})
                self.assertEqual(result["results"], expected)
        code, result = invoke("verify-corpus", self.corpus, *flags, "--rule", "Copy", "--stage", "Filters")
        self.assertEqual((code, result["counts"]), (0, {"VERIFIED_BOUNDED": 1}))
        code, result = invoke("verify-corpus", self.corpus, *flags, "--changed-only")
        self.assertEqual((code, result["counts"]), (1, {"COUNTEREXAMPLE": 2}))
