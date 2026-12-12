"""Adversarial checks for the proof-only native window path."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import unittest

from native_adapter import AdapterError, NativeArchive
from native_adapter.cli import main
from native_adapter.lower import lower
from native_adapter.window_context import read_program
from rbo_verifier.verify import VerificationError, build_transformation_pair_problem

from .test_adapter import Fixture, SOLVER, data_type, hx, row_type


def pipeline(*, alias=False):
    f = Fixture(nullable=True)
    f.raw = f.drop_filter()
    f.expressions = f.raw["expressions"]
    f.scope = {"0": ("Int64", False), "1": ("Int64", True), "3": ("Int64", True)}
    f.raw["registry"].extend({"id": key, "alias_hex": "", "column_hex": hx(name)}
                             for key, name in (("3", "y"), ("4", "alias"), ("5", "other")))
    table = f.raw["catalog"]["tables"][0]
    table["columns"] = [{"name": name, "type": t, "nullable": n}
                        for name, (t, n) in zip(("k", "x", "y"), f.scope.values())]
    root, scan = f.raw["operators"]
    scan["fields"]["columns"].append({"id": "3", "column_hex": hx("y")})
    scan["type"] = row_type(f.scope)
    if alias:
        expr = f.lambda_(lambda row: f.member(row, "1"), data_type("Int64", True))
        f.scope["4"] = f.scope["1"]
        f.wrap("Map", f.scope, {"need_to_push": False, "definitions": [{"output": "4", "expression": expr}]})
    f.scope.update({"2": ("Int64", True), "5": ("Int64", True)})
    key = {"column": "0", "ascending": True, "nulls_first": True}
    f.wrap("Window", f.scope, {
        "frame": {"type": "Rows", "begin": "Preceding", "begin_value": 2, "end": "Following", "end_value": 0},
        "partition": ["3"], "order": [dict(key)],
        "functions": [{"output": "2", "kind": "Aggregate", "function": "sum", "arguments": ["4" if alias else "1"]},
                      {"output": "5", "kind": "Aggregate", "function": "max", "arguments": ["1"]}],
    })
    f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [key]}, [{"role": "limit", "root": None}])
    root["fields"]["columns"][1]["id"] = "2"
    return f.raw


def program(raw):
    return read_program(NativeArchive(raw))


class WindowContextTest(unittest.TestCase):
    def test_alias_proof_is_separate_from_evaluation(self):
        raw = pipeline()
        with self.assertRaises(AdapterError):
            lower(raw)
        before, after = program(raw), program(pipeline(alias=True))
        self.assertIsNotNone(before)
        self.assertEqual(before, after)
        problem = build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before.observation)
        self.assertEqual(problem.proof_method, "native_window_congruence")
        self.assertEqual(problem.observation_kind, "sequence")
        for options in ({"explicit_rows": True}, {"boundary_observer": object()}, {"required_native_context": "guard"}):
            with self.assertRaises(VerificationError):
                build_transformation_pair_problem(before, after, 2, observation_snapshot=before.observation, **options)

    def test_each_binding_is_part_of_the_obligation(self):
        before = program(pipeline())
        for fault in ("frame", "offset", "partition", "order", "direction", "nulls", "function", "argument",
                      "call_order", "sort", "result", "label", "alias"):
            with self.subTest(fault=fault):
                raw = pipeline(alias=True)
                root, scan, alias, window, sort = raw["operators"]
                spec = window["fields"]
                if fault == "frame":
                    spec["frame"]["type"] = "Range"
                elif fault == "offset":
                    spec["frame"]["begin_value"] = 3
                elif fault == "partition":
                    spec["partition"] = ["1"]
                elif fault == "order":
                    spec["order"][0]["column"] = "1"
                elif fault == "direction":
                    spec["order"][0]["ascending"] = False
                elif fault == "nulls":
                    spec["order"][0]["nulls_first"] = False
                elif fault == "function":
                    spec["functions"][1]["function"] = "min"
                elif fault == "argument":
                    spec["functions"][0]["arguments"] = ["3"]
                elif fault == "call_order":
                    spec["functions"].reverse()
                elif fault == "sort":
                    sort["fields"]["order"][0]["column"] = "1"
                elif fault == "result":
                    root["fields"]["columns"][1]["id"] = "5"
                elif fault == "label":
                    root["fields"]["columns"][1]["label_hex"] = hx("renamed")
                else:
                    member = next(e for e in reversed(raw["expressions"]) if e["content_hex"] == hx("Member"))
                    next(e for e in raw["expressions"] if e["id"] == member["children"][1])["content_hex"] = hx("3")
                after = program(raw)
                self.assertIsNotNone(after)
                with self.assertRaises(VerificationError):
                    build_transformation_pair_problem(before, after, 2, observation_snapshot=before.observation)

    def test_malformed_or_effectful_pipelines_are_ineligible_even_for_identity(self):
        for fault in ("type", "duplicate", "dangling", "bad_offset", "extra", "storage", "stage", "unordered", "effect"):
            with self.subTest(fault=fault):
                raw = pipeline()
                root, scan, window, sort = raw["operators"]
                spec = window["fields"]
                if fault == "type":
                    spec["functions"][0]["function"] = "count"
                elif fault == "duplicate":
                    spec["functions"][0]["output"] = "5"
                elif fault == "dangling":
                    spec["functions"][0]["arguments"] = ["4"]
                elif fault == "bad_offset":
                    spec["frame"]["begin_value"] = True
                elif fault == "extra":
                    spec["functions"][0]["distinct"] = True
                elif fault == "storage":
                    scan["fields"]["has_range_info"] = True
                elif fault == "stage":
                    window["physical_properties_present"] = True
                elif fault == "unordered":
                    raw["unordered_result"] = True
                else:
                    raw["with_effects"] = True
                self.assertIsNone(program(raw))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_cli_selects_proof_only_for_equal_programs_and_preserves_audit_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            before, after = (Path(tmp) / s for s in ("before", "after"))
            before.write_text(json.dumps(pipeline()))
            changed = pipeline(alias=True)
            after.write_text(json.dumps(changed))
            command = ["verify", str(before), str(after), "--observation", str(before), "--solver", SOLVER,
                       "--rows", str(10**18)]

            def check(*flags):
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    code = main(command + list(flags))
                return code, json.loads(stream.getvalue())

            code, result = check("--search-scalar-witness")
            self.assertEqual(code, 0)
            self.assertEqual(result["proof_method"], "native_window_congruence")
            self.assertEqual(result["row_bound"], 10**18)
            self.assertNotEqual(result["native_structure_sha256"]["before"], result["native_structure_sha256"]["after"])
            self.assertEqual(check("--explicit-rows")[1]["status"], "UNSUPPORTED")
            changed["operators"][-2]["fields"]["frame"]["begin_value"] += 1
            after.write_text(json.dumps(changed))
            self.assertEqual(check("--search-scalar-witness")[1]["status"], "UNSUPPORTED")
