"""A matched refusal, a schema change and a replayed difference are distinct results."""

from collections import Counter
import os
from pathlib import Path
import tempfile
import unittest

from offline.corpus import OfflineError, read_json
from offline.history.outcome import _structural_check
from offline.history.runner import cases, classify, run_history
from rbo_verifier import bundle, verify
from rbo_verifier.conditional_proofs import verify_logical_inputs
from rbo_verifier.conditions import Condition
from rbo_verifier.ir import SnapshotError, validate_snapshot


SOLVER = os.environ.get("RBO_Z3")


class HistoricalMutationsTest(unittest.TestCase):
    def test_issue_crosswalk_and_control_counts(self):
        manual = Path(__file__).resolve().parents[2] / "HISTORICAL_MUTATIONS.md"
        # Source-only releases can omit the developer manual.
        if manual.exists():
            contents = manual.read_text(encoding="utf-8")
            for case in cases():
                self.assertIn(case.name, contents)
            for outcome, count in Counter(c.expected for c in cases()).items():
                self.assertIn(f"| `{outcome}` | {count} |", contents)

    def test_only_declared_admission_gaps_can_fail_validation(self):
        for case in cases():
            with self.subTest(case=case.name):
                validate_snapshot(case.before)
                if case.control:
                    validate_snapshot(case.control)
                if case.rejection:
                    with self.assertRaises(SnapshotError) as error:
                        validate_snapshot(case.after)
                    self.assertIn(case.rejection, str(error.exception))
                else:
                    validate_snapshot(case.after)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_early_evaluation_needs_two_exclusions_and_a_confirmed_timing_input(self):
        from offline.history.runner import run_case

        trials = [case for case in cases() if case.expected == "TIMING_HAZARD"]
        self.assertEqual({case.name for case in trials}, {"discarded-unwrap", "filtered-unwrap"})
        for case in trials:
            result = run_case(case, SOLVER, 5000)
            self.assertEqual(result["outcome"], "TIMING_HAZARD")
            example = result["unwrap_timing_example"]
            values = [r["s"] for r in sorted(example["witness"]["items"], key=lambda r: r["id"])]
            self.assertIsNone(values[-1])
            if case.name == "discarded-unwrap":
                self.assertEqual(len(values), 2)
                self.assertIsNotNone(values[0])
            for bad in (None, dict(example, witness={}), dict(example, eager_failure_sides=["before"]),
                        dict(example, returned_failure_sides=["after"])):
                self.assertEqual(classify(case, dict(result, unwrap_timing_example=bad)), "DOMAIN_EXCLUSION")
            self.assertNotEqual(classify(case, dict(result, explicit={"status": "UNSUPPORTED"})), "TIMING_HAZARD")

    def test_no_inapplicable_shortcut_can_prove_the_injected_change(self):
        # The suite's fixed witnesses use no more than two slots per table.
        # Eight exceeds every group in these examples. The scalar premise
        # applies only to physical pairs here, all without scalar subplans.
        for case in cases():
            if case.expected != "DETECTED":
                continue
            before, after = case.before, case.after
            for condition in Condition:
                with self.subTest(case=case.name, condition=condition.name):
                    options = {"group_limit": 8} if condition is Condition.GROUP else {}
                    if after.stage_graph and condition.accepts_capture:
                        self.assertFalse(before.plan.subplans)
                        result, = bundle.verify_inputs(((before, after),), case.rows, condition, **options)
                        self.assertFalse(result["proved"])
                    elif not after.stage_graph and condition.accepts_pair and condition is not Condition.SCHEDULE:
                        proof = verify_logical_inputs(before, after, before, case.rows, condition, **options)
                        self.assertFalse(proof.proved)

    def test_structural_probe_recognizes_an_actual_equivalence_certificate(self):
        pair = next(c for c in cases() if c.name == "missing-hyperedge")
        # Feed the probe an unchanged comparison to exercise its alarm.
        check = _structural_check(pair.before, pair.before, 10**18, 5000)
        self.assertEqual(check["status"], "CONFLICT")
        self.assertTrue(check["proof_method"])

    def test_no_credit_for_timeout_contradiction_or_wrong_error(self):
        target = next(c for c in cases() if c.name == "empty-consumer")
        success = {"status": "COUNTEREXAMPLE", "witness_error_side": "after", "row_bound": 2}
        checks = [{"row_bound": n, "status": "DECLINED"} for n in (3, 10**18)]
        pair = {"verdict": success, "explicit": success, "replay_source": "verdict",
                "replay": "COUNTEREXAMPLE", "fixed_replay": success, "structural_checks": checks}
        self.assertEqual(classify(target, pair), "DETECTED")
        for incomplete in ([], checks[:1], checks[:1] * 2):
            self.assertEqual(classify(target, dict(pair, structural_checks=incomplete)), "UNCONFIRMED")
        for flag, expected in (("CONFLICT", "CONFLICT"), ("INCONCLUSIVE", "UNCONFIRMED")):
            trial = dict(pair, structural_checks=[checks[0], dict(checks[1], status=flag)])
            self.assertEqual(classify(target, trial), expected)
        self.assertEqual(classify(target, dict(pair, explicit={"status": "VERIFIED_BOUNDED"})), "CONFLICT")
        for field in ("explicit", "fixed_replay"):
            self.assertEqual(classify(target, dict(pair, **{field: {"status": "UNKNOWN"}})), "UNCONFIRMED")
            bad = dict(success, witness_error_side="before")
            self.assertEqual(classify(target, dict(pair, **{field: bad})), "WRONG_ERROR_SIDE")
        self.assertEqual(classify(target, dict(pair, replay_source="explicit")), "UNCONFIRMED")

    def test_hash_split_requires_actual_dq_evidence_in_both_runs_and_both_replays(self):
        self.check_routing("full-null-group", "dq_hash_v2_two_tasks", "column_shard_two_tasks")
        self.check_routing("storage-shuffle", "column_shard_two_tasks", "dq_hash_v2_two_tasks")

    def check_routing(self, name, route, other):
        target = next(c for c in cases() if c.name == name)
        result = {"status": "COUNTEREXAMPLE", "row_bound": 2, "witness_routing": route}
        checks = [{"row_bound": n, "status": "DECLINED"} for n in (3, 10**18)]
        pair = {"kind": target.name, "verdict": result, "explicit": result, "replay_source": "verdict",
                "replay": "COUNTEREXAMPLE", "replay_routing": route, "fixed_replay": result, "structural_checks": checks}
        self.assertEqual(classify(target, pair), "DETECTED")
        for field in ("explicit", "verdict", "fixed_replay"):
            changed = dict(pair, **{field: dict(result, witness_routing="symbolic_tasks")})
            self.assertEqual(classify(target, changed), "UNCONFIRMED")
        self.assertEqual(classify(target, dict(pair, replay_routing=None)), "UNCONFIRMED")
        self.assertEqual(classify(target, dict(pair, replay_routing=other)), "UNCONFIRMED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_lossy_join_closure_has_exact_witness_with_two_slots_available(self):
        case = next(c for c in cases() if c.name == "lossy-closure")
        p = verify.build_transformation_pair_problem(case.before, case.after, 2, 5000,
                                                     observation_snapshot=case.before, explicit_rows=True)
        self.assertIn("shared_arithmetic_calls", [b.name for proof in p.sufficient_proofs for b in proof.checks])
        result = verify.solve(p, SOLVER, timeout_ms=5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness_method, "disjoint_outcomes")
        a, b, c = (result.witness[name] for name in ("a", "b", "c"))
        self.assertEqual((len(a), len(b), len(c)), (1, 1, 1))
        self.assertEqual({a[0]["ak"], c[0]["ck"]}, {2**53, 2**53 + 1})
        self.assertEqual(b[0]["bk"], {"bits": "4340000000000000"})

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_historical_ledger_and_fixed_inputs(self):
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / "results.json"
            with self.assertRaisesRegex(OfflineError, "unknown historical case"):
                run_history(output, Path(SOLVER), selected=["unknown"])
            summary = run_history(output, Path(SOLVER))
            self.assertTrue(summary["passed"], summary)
            report = read_json(output)
            self.assertEqual(report["counts"], dict(Counter(c.expected for c in cases())))
            for item in report["results"]:
                self.assertEqual(item["control"]["verdict"]["status"], "VERIFIED_BOUNDED")
                self.assertEqual(item["control"]["explicit"]["status"], "VERIFIED_BOUNDED")
                if item["outcome"] == "DETECTED":
                    self.assertEqual(item["fixed_replay"]["status"], "COUNTEREXAMPLE")
                    probes = item["structural_checks"]
                    self.assertEqual([c["row_bound"] for c in probes], [3, 10**18])
                    for probe in probes:
                        self.assertEqual(probe["status"], "DECLINED")
                        self.assertEqual("bundle_proved" in probe, item["endpoint"])
                        self.assertFalse(probe.get("bundle_proved"))
            with self.assertRaisesRegex(OfflineError, "new historical report"):
                run_history(output, Path(SOLVER))
