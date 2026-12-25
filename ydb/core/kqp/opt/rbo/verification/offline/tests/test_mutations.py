"""Cross-check injected bugs against fresh row models."""

from collections import Counter
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock

from offline.corpus import OfflineError, import_case, atomic_json, read_json
from offline.mutations import check, control_difference, controls, mutations, run_mutations, _outcome
from offline.witness import bind_witness
from native_adapter.lower import lower
from native_adapter.tests.test_adapter import Fixture, row_type
from native_adapter.tests.test_udfs import Calls
from rbo_verifier.ir import parse_snapshot
from rbo_verifier.verify import Result, build_transformation_pair_problem, replay_input, solve


SOLVER = os.environ.get("RBO_Z3")


def double_filter(predicate):
    f = Fixture()
    calls = Calls(f)
    f.scope["1"] = "Double", False
    f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Double"
    f.raw["operators"][1]["type"] = f.raw["operators"][2]["type"] = row_type(f.scope)
    f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(
        lambda row: predicate(f, calls, f.member(row, "1")), calls.annotation("Bool"))
    return parse_snapshot(lower(f.raw))


class MutationTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_double_filter_change_requires_zero_in_the_sample(self):
        def plan(operator):
            def condition(f, calls, x):
                value = f.call(operator, [x, calls.literal("Double", "1.0")], calls.annotation("Double"))
                return f.call(">", [value, calls.literal("Double", "0.0")], calls.annotation("Bool"))

            return double_filter(condition)

        before, after = plan("+"), plan("*")
        problem = build_transformation_pair_problem(
            before, after, 1, 5000, observation_snapshot=before, explicit_rows=True)
        result = solve(problem, SOLVER, 1, 5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness_method, "binary64_ground_replay")
        self.assertEqual(result.witness["T"][0]["x"], {"bits": "0000000000000000"})

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_removed_double_remainder_filter_has_a_replayable_witness(self):
        def condition(f, calls, x):
            divisor = calls.literal("Double", "2.0")
            value = f.call("%", [x, divisor], calls.annotation("Double"))
            return f.call(">", [value, calls.literal("Double", "0.0")], calls.annotation("Bool"))

        original = double_filter(condition)
        removed = next(m for m in mutations(original) if m.kind == "remove_filter")
        report = check(original, removed, original, 1, SOLVER, 5000)
        self.assertEqual(_outcome(report), "DETECTED", report)
        verdict = report["verdict"]
        self.assertEqual(verdict["witness_method"], "binary64_ground_replay")
        row, = verdict["witness"]["T"]
        self.assertIn(row["x"]["bits"], ("4000000000000000", "4010000000000000"))
        for value, expected in (("0000000000000000", "COUNTEREXAMPLE"), ("3ff0000000000000", "UNKNOWN")):
            p = build_transformation_pair_problem(
                original, removed.after, 1, 5000, observation_snapshot=original, explicit_rows=True)
            result = replay_input(p, SOLVER, {"T": [{"k": 31, "x": {"bits": value}}]}, timeout_ms=5000)
            self.assertEqual(result.status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_disjoint_witness_replays_exact_double_bits(self):
        original = double_filter(lambda f, calls, x: calls.apply("Math.IsNaN", ("Double",), "Bool", [x]))
        removed = next(m for m in mutations(original) if m.kind == "remove_filter")
        report = check(original, removed, original, 1, SOLVER, 5000)
        self.assertEqual(_outcome(report), "DETECTED", report)
        self.assertEqual(report["verdict"]["witness_method"], "disjoint_outcomes")

        def fresh():
            return build_transformation_pair_problem(
                original, removed.after, 1, 5000, observation_snapshot=original, explicit_rows=True)

        def replay_bits(bits):
            return replay_input(fresh(), SOLVER, {"T": [{"k": 1, "x": {"bits": bits}}]}, timeout_ms=5000)

        for invalid in (0, 0.0, "0", {"bits": "0"}, {"bits": "A" * 16}, {"bits": "0" * 16, "extra": 0}):
            with self.assertRaises(OfflineError):
                bind_witness(fresh(), {"T": [{"k": 1, "x": invalid}]})
        for bits in ("0000000000000000", "8000000000000000", "fff0000000000000"):
            result = replay_bits(bits)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertEqual(result.witness["T"][0]["x"], {"bits": bits})
        # A NaN passes both filters, including one with a noncanonical payload.
        self.assertEqual(replay_bits("fff8000000001234").status, "WITNESS_NOT_REPRODUCED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_function_independent_witness_replays_with_exact_scalar_parameter(self):
        f = Fixture()
        calls = Calls(f)

        def condition(row):
            param = f.call("Parameter", [calls.atom("$text"), calls.desc("String")], calls.annotation("String"))
            date = calls.parsed_date(calls.literal("String", "%Y%m%d"), param, if_present=True)
            flag = calls.annotation("Bool")
            anchor = f.call("==", [param, calls.literal("String", "20240229")], flag)
            same = f.call("IsNotDistinctFrom", [date, date], flag)
            return f.call("And", [anchor, same], flag)

        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, calls.annotation("Bool"))
        original = parse_snapshot(lower(f.raw))
        removed = next(m for m in mutations(original) if m.kind == "remove_filter")
        report = check(original, removed, original, 1, SOLVER, 5000)
        self.assertEqual(_outcome(report), "DETECTED", report)
        verdict = report["verdict"]
        self.assertEqual(verdict["witness_method"], "function_independent")
        self.assertNotEqual(verdict["parameters"]["$text"], "20240229")

        def fresh():
            return build_transformation_pair_problem(
                original, removed.after, 1, 5000, observation_snapshot=original, explicit_rows=True,
            )

        for invalid in (None, {}, {"$other": ""}, {"$text": None}, {"$text": 1}):
            with self.assertRaises(OfflineError):
                bind_witness(fresh(), verdict["witness"], invalid)
        # The same rows agree when the parameter selects the retained date.
        problem = fresh()
        result = replay_input(problem, SOLVER, verdict["witness"], {"$text": "20240229"}, timeout_ms=5000)
        self.assertEqual(result.status, "WITNESS_NOT_REPRODUCED")

    def test_controls_cover_each_change_and_optional_inputs(self):
        cases = Counter(m.kind for _, _, m in controls())
        self.assertEqual(cases, {"equivalent": 4, "comparison": 4, "remove_filter": 4,
                                 "distinct": 4, "group_key": 4, "join_kind": 4, "null_equality": 2,
                                 "error_timing": 4})

    def test_counterexample_needs_an_explicit_replay(self):
        row = dict(verdict={"status": "UNKNOWN"}, explicit={"status": "COUNTEREXAMPLE"})
        self.assertEqual(_outcome(row), "UNCONFIRMED")
        row["replay"] = "COUNTEREXAMPLE"
        self.assertEqual(_outcome(row), "MISSED")
        row["verdict"]["status"] = "VERIFIED_BOUNDED"
        self.assertEqual(_outcome(row), "CONFLICT")

    def test_model_timeout_uses_only_the_first_available_witness(self):
        control = next(case for case in controls() if case[2].kind == "error_timing")
        missing = Result("COUNTEREXAMPLE", 2, reason="model deadline")
        found = Result("COUNTEREXAMPLE", 2, witness={"items": [{"k": 1}, {"k": 2}]},
                       witness_error_side="before")
        cases = [
            ([missing, found, found], "explicit", True),
            ([found, missing, found], "verdict", True),
            ([missing, missing], None, False),
            ([found, found, Result("UNKNOWN", 2)], "verdict", False),
        ]
        for answers, source, passed in cases:
            with self.subTest(source=source, passed=passed), tempfile.TemporaryDirectory() as temp:
                report = Path(temp) / "report.json"
                with mock.patch("offline.mutations.controls", return_value=[control]), \
                        mock.patch("offline.mutations.verify.solve", side_effect=answers[:2]), \
                        mock.patch("offline.mutations.verify.replay_input", side_effect=answers[2:]):
                    summary = run_mutations(report, Path(__file__))
                self.assertEqual(summary["passed"], passed)
                row, = read_json(report)["controls"]["results"]
                self.assertEqual(row.get("replay_source"), source)
                self.assertEqual(row["outcome"], "DETECTED" if passed else "UNCONFIRMED")
                if passed:
                    self.assertTrue(row["concrete_difference"])

    def test_concrete_control_evaluator_rejects_spurious_witnesses(self):
        for kind in ("remove_filter", "comparison", "group_key", "distinct", "null_equality"):
            self.assertFalse(control_difference(kind, [2]))
        self.assertFalse(control_difference("join_kind", []))
        self.assertFalse(control_difference("error_timing", [2, 3]))
        self.assertTrue(control_difference("error_timing", [None, 3]))
        self.assertTrue(control_difference("group_key", []))
        self.assertTrue(control_difference("distinct", [None, None]))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_generated_and_captured_mutations(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            source, report = path / "plan.json", path / "report.json"
            atomic_json(source, Fixture().raw)
            corpus = path / "corpus"
            import_case(corpus, "filter", {"export_kind": "synthetic", "description": "native filter"},
                        scope="native-pair", before=source, after=source, observation=source)
            result = run_mutations(report, Path(SOLVER), root=corpus)
            self.assertTrue(result["passed"], result)
            self.assertEqual(result["controls"], {"DETECTED": 26, "EQUIVALENT": 4})
            self.assertEqual(result["captured"], {"DETECTED": 2})
            for case in read_json(report)["captured"]["results"]:
                self.assertEqual(case["case"], "filter")
                self.assertEqual(case["replay"], "COUNTEREXAMPLE")
                self.assertTrue(case["verdict"]["witness"])
            with self.assertRaises(OfflineError):
                run_mutations(report, Path(SOLVER))
