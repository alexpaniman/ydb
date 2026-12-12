"""Adversarial checks for the proof-only native window path."""

from contextlib import redirect_stderr, redirect_stdout
import copy
import io
import json
from pathlib import Path
import tempfile
import unittest

from native_adapter import AdapterError, NativeArchive
from native_adapter.cli import main
from native_adapter.lower import lower
from native_adapter.window_context import read_program
from rbo_verifier.ir import parse_snapshot
from rbo_verifier.verify import VerificationError, build_transformation_pair_problem, solve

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


def partition_pair(grouped=True, function="sum"):
    raw = pipeline()
    root, scan, window, sort = raw["operators"]
    frame = window["fields"]["frame"]
    frame.update(begin="UnboundedPreceding", begin_value=0, end="UnboundedFollowing")
    if not grouped:
        window["fields"]["partition"] = []
    window["fields"]["functions"][0]["function"] = function
    source = {"0": ("Int64", False), "1": ("Int64", True), "3": ("Int64", True)}
    values = {"2": ("Double" if function == "avg" else "Int64", True), "5": ("Int64", True)}
    window["type"] = sort["type"] = row_type(source | values)
    right = {"6": source["0"], "7": source["1"], "8": source["3"]}
    raw["registry"].extend({"id": key, "alias_hex": "", "column_hex": hx("port")} for key in right)
    after = copy.deepcopy(raw)
    root, scan, _, sort = after["operators"]
    rows = Fixture.op("o6", "Replicate", [scan["id"]], row_type(source), {"index": 0, "rebindings": []}, [])
    port = Fixture.op("o7", "Replicate", [scan["id"]], row_type(right), {
        "index": 1, "rebindings": [{"id": a, "value": b} for a, b in zip(source, right)]}, [])
    groups = ({"8": right["8"]} if grouped else {}) | values
    group = Fixture.op("o8", "Aggregate", ["o7"], row_type(groups), {
        "phase": "Undefined", "keys": ["8"] if grouped else [], "distinct_all": False, "pushed_to_olap": False,
        "traits": [{"input": "7", "output": out, "function": name, "distinct": False, "unwrap": False}
                   for out, name in (("2", function), ("5", "max"))]}, [])
    join = Fixture.op("o9", "Join", ["o6", "o8"], row_type(source | groups), {
        "join_kind": "Inner" if grouped else "Cross", "predicates": [], "preserve_input_order": False,
        "keys": [{"left": "3", "right": "8", "equal_nulls": True}] if grouped else []}, [])
    sort["children"] = ["o9"]
    sort["type"] = row_type(source | groups)
    after["operators"] = [root, scan, rows, port, group, join, sort]
    return raw, after


def decimal_pair():
    before, after = partition_pair()
    for raw in (before, after):
        raw["catalog"]["tables"][0]["columns"][1]["type"] = "Decimal(9,3)"
        for node in raw["operators"]:
            if node["kind"] == "Window":
                node["fields"]["order"] = []
                node["fields"]["functions"].pop()
            if node["kind"] == "Aggregate":
                node["fields"]["traits"].pop()
            if not node["type"]:
                continue
            fields = node["type"]["item"]["items"]
            fields[:] = [f for f in fields if f["name_hex"] != hx("5")]
            for field in fields:
                if field["name_hex"] in (hx("1"), hx("7")):
                    field["type"] = data_type("Decimal(9,3)", True)
                elif field["name_hex"] == hx("2"):
                    field["type"] = data_type("Decimal(35,3)", True)
    return before, after


class PartitionExpansionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_compare_structural_replay_to_independent_explicit_decimal_rows(self):
        # This subset has both a row interpreter and a replay proof.
        original, expanded = decimal_pair()
        left, right = program(original), program(expanded)
        replay = build_transformation_pair_problem(left, right, 2, observation_snapshot=left.observation)
        self.assertEqual(replay.proof_method, "native_partition_expansion")
        for equal_nulls, expected in ((True, "VERIFIED_BOUNDED"), (False, "COUNTEREXAMPLE")):
            expanded["operators"][-2]["fields"]["keys"][0]["equal_nulls"] = equal_nulls
            self.assertEqual(program(expanded) is not None, equal_nulls)
            a, b = (parse_snapshot(lower(raw)) for raw in (original, expanded))
            rows = build_transformation_pair_problem(a, b, 2, 10000, observation_snapshot=a, explicit_rows=True)
            self.assertIsNone(rows.proof_method)
            self.assertEqual(solve(rows, SOLVER, 2, 10000).status, expected)

    def test_global_join_can_have_the_scalar_on_either_side(self):
        before, after = partition_pair(grouped=False)
        after["operators"][-2]["children"].reverse()
        left, right = program(before), program(after)
        proof = build_transformation_pair_problem(left, right, 2, observation_snapshot=left.observation)
        self.assertEqual(proof.proof_method, "native_partition_expansion")

    def test_untyped_ordinary_avg_derives_result_but_partial_state_does_not(self):
        for grouped in (False, True):
            before, after = partition_pair(grouped=grouped, function="avg")
            annotated = program(after)
            self.assertIsNotNone(annotated)
            group = after["operators"][-3]
            group["type"] = None
            self.assertEqual(annotated, program(after))
            group["fields"]["phase"] = "Intermediate"
            self.assertIsNone(program(after))

    def test_empty_global_and_nullable_grouped_inputs(self):
        for grouped in (True, False):
            before, after = map(program, partition_pair(grouped))
            for bound in (0, 1, 2, 10**18):
                with self.subTest(grouped=grouped, bound=bound):
                    proof = build_transformation_pair_problem(before, after, bound, observation_snapshot=before.observation)
                    self.assertEqual(proof.proof_method, "native_partition_expansion")

    def test_cannot_drop_null_keys_or_change_the_partition(self):
        for fault in ("inner", "nulls", "key", "missing", "extra", "input", "port", "function",
                      "distinct", "unwrap", "frame", "type", "storage"):
            with self.subTest(fault=fault):
                before, after = partition_pair()
                window = before["operators"][2]["fields"]
                _, scan, rows, port, group, join, sort = after["operators"]
                pair = join["fields"]["keys"][0]
                trait = group["fields"]["traits"][0]
                if fault == "inner":
                    join["fields"]["join_kind"] = "Left"
                elif fault == "nulls":
                    pair["equal_nulls"] = False
                elif fault == "key":
                    pair["left"] = "1"
                elif fault == "missing":
                    join["fields"]["keys"] = []
                elif fault == "extra":
                    join["fields"]["keys"].append(pair)
                elif fault == "input":
                    trait["input"] = "8"
                elif fault == "port":
                    port["fields"]["rebindings"][1]["value"] = "8"
                    port["fields"]["rebindings"][2]["value"] = "7"
                elif fault == "function":
                    trait["function"] = "min"
                elif fault in ("distinct", "unwrap"):
                    trait[fault] = True
                elif fault == "frame":
                    window["frame"]["end"] = "CurrentRow"
                elif fault == "type":
                    group["type"] = row_type({"2": ("Int64", False), "5": ("Int64", True), "8": ("Int64", True)})
                else:
                    scan["fields"]["storage_type"] = 2
                left, right = program(before), program(after)
                if right is not None:
                    with self.assertRaises(VerificationError):
                        build_transformation_pair_problem(left, right, 2, observation_snapshot=left.observation)

    def test_integer_avg_requires_at_most_two_rows_even_when_hidden(self):
        raw, expanded = partition_pair(function="avg")
        for plan in (raw, expanded):
            plan["operators"][0]["fields"]["columns"][1]["id"] = "5"
        before, after = program(raw), program(expanded)
        args = {"observation_snapshot": before.observation}
        self.assertEqual(build_transformation_pair_problem(before, after, 2, **args).proof_method,
                         "native_partition_expansion")
        with self.assertRaisesRegex(VerificationError, "may round differently"):
            build_transformation_pair_problem(before, after, 3, **args)

    def test_decimal_and_interval_headroom_are_checked_before_discharge(self):
        from rbo_verifier.window_proof import _check_reduction

        for name, argument, signature, bound in (
                ("sum", ("stored",), ("Decimal(22,9)", True), 10**13),
                ("avg", ("stored",), ("Decimal(22,9)", True), 10**13),
                ("sum", ("literal", "Interval", 1_000_000), ("Interval", False), 2),
                ("count", ("void",), ("Void", False), 2**64 - 1)):
            with self.subTest(name=name, signature=signature):
                _check_reduction(name, argument, signature, bound)
                with self.assertRaises(ValueError):
                    _check_reduction(name, argument, signature, 2**64)


class WindowContextTest(unittest.TestCase):
    def test_frame_that_can_be_empty_makes_required_sum_optional(self):
        raw = pipeline()
        window = raw["operators"][2]["fields"]
        window["functions"][0]["arguments"] = ["0"]
        self.assertIsNone(program(raw))
        window["frame"].update(begin="Following", begin_value=1, end_value=2)
        self.assertIsNotNone(program(raw))
        window["frame"]["begin_value"] = 0
        self.assertIsNone(program(raw))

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
