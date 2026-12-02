"""Synthetic native structures: no claim these fixtures came from a compiler."""

import copy
import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

from native_adapter import AdapterError, NativeArchive, load_archive, lower
from native_adapter.cli import main
from native_adapter.lower import DEFAULT_SCALAR_HANDLERS
from rbo_verifier.ir import parse_snapshot
from rbo_verifier.verify import VerificationError, build_problem, build_transformation_pair_problem, solve


SOLVER = os.environ.get("RBO_Z3")


def hx(text):
    return text.encode().hex()


def data_type(name="Int32", nullable=False):
    if name == "Void" and not nullable:
        return {"kind": 11, "text": name, "flags": 0}
    value = {"kind": 6, "text": name, "flags": 0}
    return {"kind": 8, "text": f"Optional<{name}>", "flags": 0, "item": value} if nullable else value


def struct_type(columns):
    return {"kind": 3, "text": "Struct", "flags": 0,
            "items": [{"name_hex": hx(name), "type": data_type(*value)} for name, value in columns.items()]}


def row_type(columns):
    return {"kind": 5, "text": "List<Struct>", "flags": 0, "item": struct_type(columns)}


class Fixture:
    def __init__(self, nullable=False):
        self.scope = {"0": ("Int32", False), "1": ("Int32", nullable)}
        self.expressions = []
        self.raw = {
            "format": "ydb-rbo-native-structure", "version": 1, "observation": "diagnostic_only",
            "root": "o0", "catalog_complete": True, "logical_complete": True,
            "pg_syntax": False, "with_effects": False, "with_returning": False,
            "stage_graph_present": False, "stage_graph": {"complete": False, "stage_ids": [], "connections": []},
            "subplans": [], "expressions": self.expressions,
            "catalog": {"tables": [{"name": "T", "columns": [
                {"name": "k", "type": "Int32", "nullable": False},
                {"name": "x", "type": "Int32", "nullable": nullable}], "unique_keys": []}]},
            "registry": [{"id": "0", "alias_hex": hx("t"), "column_hex": hx("k")},
                         {"id": "1", "alias_hex": hx("t"), "column_hex": hx("x")},
                         {"id": "2", "alias_hex": hx("t"), "column_hex": hx("copy")}],
        }
        predicate = self.lambda_(lambda argument: self.call(
            ">", [self.member(argument, "1"), self.literal(10)], data_type("Bool", nullable)),
            result_type=data_type("Bool", nullable))
        self.raw["operators"] = [
            self.op("o0", "Root", ["o1"], None,
                    {"columns": [{"id": "0", "label_hex": hx("key")}, {"id": "1", "label_hex": hx("value")}],
                     "query_columns_hex": []}, [{"role": "source_root", "root": None}]),
            self.op("o1", "Filter", ["o2"], row_type(self.scope), {"partially_pushed_down": False},
                    [{"role": "predicate", "root": predicate}]),
            self.op("o2", "Read", [], row_type(self.scope),
                    {"storage_type": 1, "sort_direction": 0, "table_identity": "T", "has_range_info": False,
                     "columns": [{"id": "0", "column_hex": hx("k")}, {"id": "1", "column_hex": hx("x")}]},
                    [{"role": role, "root": None} for role in
                     ("table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range")]),
        ]

    @staticmethod
    def op(node_id, kind, children, annotation, fields, expressions):
        kinds = {"EmptySource": 0, "Read": 1, "Map": 2, "AddDependencies": 3, "Filter": 4, "Join": 5, "Aggregate": 7,
                 "DependentJoin": 6, "GroupingSets": 8, "Window": 9, "Limit": 10, "Sort": 11, "TopSort": 11,
                 "UnionAll": 12, "CBOTree": 15, "Root": 17, "Replicate": 18}
        return {"id": node_id, "kind": kind, "native_kind": kinds[kind],
                "complete": True, "type": annotation,
                "children": children, "fields": fields, "expressions": expressions,
                "stage_id": None, "physical_properties_present": False}

    def expr(self, kind, content="", children=(), annotation=None):
        node_id = f"e{len(self.expressions)}"
        node = {"id": node_id, "kind": kind, "content_hex": hx(content), "children": list(children),
                "type": annotation, "flags": 0, "state": 0, "has_result": False, "result": None,
                "position_aware": False, "has_side_effects": False, "cse_safe": True,
                "unordered_children": False, "dependency_scope": None,
                "constraints_available": False, "constraints_text_hex": []}
        if kind == "Argument":
            node.update(argument_index=0, used_in_depends_on=False)
        self.expressions.append(node)
        return node_id

    def call(self, name, children, annotation):
        return self.expr("Callable", name, children, annotation)

    def literal(self, value):
        return self.call("Int32", [self.expr("Atom", str(value))], data_type())

    def descriptor(self, name, optional=False):
        desc = self.call("DataType", [self.expr("Atom", name)], {"kind": 9, "text": f"Type<{name}>", "flags": 0})
        if optional:
            return self.call("OptionalType", [desc], {"kind": 9, "text": f"Type<{name}?>", "flags": 0})
        return desc

    def member(self, argument, name):
        return self.call("Member", [argument, self.expr("Atom", name)], data_type(*self.scope[name]))

    def lambda_(self, build_body, result_type):
        argument = self.expr("Argument", "row", annotation=struct_type(self.scope))
        arguments = self.expr("Arguments", children=[argument])
        return self.expr("Lambda", children=[arguments, build_body(argument)], annotation=result_type)

    def drop_filter(self):
        changed = copy.deepcopy(self.raw)
        changed["operators"][0]["children"] = ["o2"]
        changed["operators"].pop(1)
        return changed

    def wrap(self, kind, schema, fields, expressions=(), extra_inputs=()):
        root = self.raw["operators"][0]
        ids = {node["id"] for node in self.raw["operators"]}
        ordinal = len(ids)
        while f"o{ordinal}" in ids:
            ordinal += 1
        node_id = f"o{ordinal}"
        node = self.op(node_id, kind, root["children"] + list(extra_inputs), row_type(schema),
                       fields, list(expressions))
        self.raw["operators"].append(node)
        root["children"] = [node_id]
        return node


class AdapterTest(unittest.TestCase):
    def test_nested_xor_keeps_linear_operand_count(self):
        fixture = Fixture()
        def chain(arg):
            term = fixture.call(">", [fixture.member(arg, "0"), fixture.literal(0)], data_type("Bool"))
            for _ in range(24):
                literal = fixture.call("Bool", [fixture.expr("Atom", "true")], data_type("Bool"))
                term = fixture.call("Xor", [term, literal], data_type("Bool"))
            return term
        fixture.raw["operators"][1]["expressions"][0]["root"] = fixture.lambda_(chain, data_type("Bool"))
        predicate = lower(fixture.raw)["plan"]["nodes"][1]["predicate"]
        self.assertEqual(json.dumps(predicate).count('"literal"'), 25)

    def test_size_counts_utf8_bytes_and_preserves_input_nullability(self):
        from native_adapter.scalars import Scalar

        size = DEFAULT_SCALAR_HANDLERS["Size"]
        literal = Scalar({"kind": "literal", "type": "Utf8", "value": "é"}, "Utf8", False)
        self.assertEqual(size("Size", [literal]).expression, {"kind": "literal", "type": "Uint32", "value": 2})
        optional = Scalar({"kind": "column", "column": "x"}, "String", True)
        self.assertEqual(size("Size", [optional]).signature, ("Uint32", True))

    def test_outer_join_must_widen_nullability_on_the_missing_side(self):
        fixture = Fixture()
        right = copy.deepcopy(fixture.raw["operators"][2])
        right["id"] = "right"
        right["type"] = row_type({"2": ("Int32", False)})
        right["fields"]["columns"] = [{"id": "2", "column_hex": hx("k")}]
        fixture.raw["registry"][2]["column_hex"] = hx("k")
        fixture.raw["operators"].append(right)
        join = fixture.wrap("Join", {**fixture.scope, "2": ("Int32", True)},
                            {"keys": [{"left": "1", "right": "2", "equal_nulls": False}], "predicates": [],
                             "join_kind": "Left", "preserve_input_order": False}, extra_inputs=["right"])
        lower(fixture.raw)
        join["type"] = row_type({**fixture.scope, "2": ("Int32", False)})
        with self.assertRaisesRegex(AdapterError, "differs from semantic operator output"):
            lower(fixture.raw)

    def test_inventory_is_diagnostic_and_preserves_unknown_callable(self):
        fixture = Fixture()
        next(n for n in fixture.expressions if n["kind"] == "Callable" and n["content_hex"] == hx(">"))["content_hex"] = hx("NewApi")
        report = NativeArchive(fixture.raw).inspect()
        self.assertEqual(report["status"], "DIAGNOSTIC_ONLY")
        self.assertEqual(report["callables"]["NewApi"], 1)
        with self.assertRaisesRegex(AdapterError, "unsupported callable"):
            lower(fixture.raw)

    def test_nullable_filter_and_repeated_result_positions(self):
        raw = Fixture(nullable=True).raw
        raw["operators"][0]["fields"]["columns"] += [{"id": "1", "label_hex": hx("value")}]
        snapshot = lower(raw)
        self.assertEqual(snapshot["plan"]["output"], ["result[0]:key", "result[1]:value", "result[2]:value"])
        self.assertEqual([c.nullable for c in parse_snapshot(snapshot).output_schema()], [False, True, True])

    def test_map_appends_without_losing_input_columns(self):
        fixture = Fixture()
        expression = fixture.lambda_(lambda arg: fixture.member(arg, "1"), result_type=data_type())
        map_node = Fixture.op("o3", "Map", ["o1"], row_type({**fixture.scope, "2": ("Int32", False)}),
                              {"definitions": [{"output": "2", "expression": expression}], "need_to_push": False}, [])
        fixture.raw["operators"].append(map_node)
        fixture.raw["operators"][0]["children"] = ["o3"]
        fixture.raw["operators"][0]["fields"]["columns"].append({"id": "2", "label_hex": hx("copy")})
        snapshot = lower(fixture.raw)
        mapped = next(node for node in snapshot["plan"]["nodes"] if node["id"] == "o3")
        self.assertEqual([c["output"] for c in mapped["columns"]], ["0", "1", "2"])

    def test_python_only_handler_addition_reuses_identical_archive_bytes(self):
        fixture = Fixture()
        predicate = fixture.lambda_(lambda arg: fixture.call("Xor", [
            fixture.call(">", [fixture.member(arg, "1"), fixture.literal(10)], data_type("Bool")),
            fixture.call(">", [fixture.member(arg, "0"), fixture.literal(10)], data_type("Bool")),
        ], data_type("Bool")), result_type=data_type("Bool"))
        fixture.raw["operators"][1]["expressions"][0]["root"] = predicate
        captured = json.dumps(fixture.raw, sort_keys=True)
        old_handlers = {key: value for key, value in DEFAULT_SCALAR_HANDLERS.items() if key != "Xor"}
        with self.assertRaisesRegex(AdapterError, "unsupported callable 'Xor'"):
            lower(fixture.raw, scalar_handlers=old_handlers)
        lowered = lower(fixture.raw)
        self.assertEqual(next(n for n in lowered["plan"]["nodes"] if n["id"] == "o1")["predicate"]["kind"], "not")
        self.assertEqual(json.dumps(fixture.raw, sort_keys=True), captured)

    def test_cycle_dangling_duplicate_and_unknown_fields_rejected(self):
        mutations = [
            lambda raw: raw.update(unknown="ignored"),
            lambda raw: raw["operators"][1]["children"].append("missing"),
            lambda raw: raw["operators"][1]["children"].__setitem__(0, "o0"),
            lambda raw: raw["operators"].append(copy.deepcopy(raw["operators"][0])),
            lambda raw: raw["expressions"][-1]["children"].append(raw["expressions"][-1]["id"]),
            lambda raw: raw["expressions"][-1].update(has_result=True, result=raw["expressions"][-1]["id"]),
            lambda raw: raw["expressions"][-1].update(unknown=1),
            lambda raw: raw["expressions"][0].update(content_hex="ABC"),
        ]
        for change in mutations:
            with self.subTest(change=change):
                raw = Fixture().raw
                change(raw)
                with self.assertRaises(AdapterError):
                    NativeArchive(raw)

    def test_leaf_first_serialization_does_not_bypass_depth_limit(self):
        fixture = Fixture()
        child = fixture.literal(0)
        for _ in range(140):
            child = fixture.call("Unreviewed", [child], data_type())
        with self.assertRaisesRegex(AdapterError, "depth budget"):
            NativeArchive(fixture.raw)

    def test_expression_scope_and_type_changes_rejected(self):
        for mutation in ("member_type", "predicate_type", "row_type", "foreign_row", "map_output_type"):
            raw = Fixture().raw
            members = [n for n in raw["expressions"] if n["content_hex"] == hx("Member")]
            if mutation == "member_type":
                members[0]["type"] = data_type("Uint32")
            elif mutation == "predicate_type":
                next(n for n in raw["expressions"] if n["content_hex"] == hx(">"))["type"] = data_type("Bool", True)
            elif mutation == "row_type":
                raw["expressions"][0]["type"]["items"].pop()
            elif mutation == "foreign_row":
                members[0]["children"][0] = members[0]["children"][1]
            else:
                raw["operators"][1]["type"]["item"]["items"][0]["type"] = data_type("Uint32")
            with self.subTest(mutation=mutation), self.assertRaises(AdapterError):
                lower(raw)

    def test_physical_partial_effect_and_unhandled_properties_rejected(self):
        mutations = [
            lambda raw: raw.update(logical_complete=False),
            lambda raw: raw.update(catalog_complete=False),
            lambda raw: raw.update(with_effects=True),
            lambda raw: raw.update(with_returning=True),
            lambda raw: raw.update(pg_syntax=True),
            lambda raw: raw.update(stage_graph_present=True),
            lambda raw: raw["stage_graph"]["stage_ids"].append(1),
            lambda raw: raw["subplans"].append({}),
            lambda raw: raw["operators"][1].update(complete=False),
            lambda raw: raw["operators"][1].update(physical_properties_present=True),
            lambda raw: raw["operators"][1].update(native_kind=2),
            lambda raw: raw["operators"][1].update(stage_id=0),
            lambda raw: raw["operators"][1]["fields"].update(partially_pushed_down=True),
            lambda raw: raw["operators"][1]["fields"].update(unknown=False),
            lambda raw: raw["operators"][2]["fields"].update(has_range_info=True),
            lambda raw: raw["operators"][2]["fields"].update(sort_direction=1),
        ]
        for mutation in mutations:
            raw = Fixture().raw
            mutation(raw)
            with self.subTest(mutation=mutation), self.assertRaises(AdapterError):
                lower(raw)

    def test_scalar_metadata_is_not_erased(self):
        for field, value in (("position_aware", True), ("has_side_effects", True),
                             ("cse_safe", False), ("unordered_children", True)):
            raw = Fixture().raw
            next(n for n in raw["expressions"] if n["content_hex"] == hx(">"))[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(AdapterError, "unsafe scalar metadata"):
                lower(raw)

    def test_default_endpoint_verification_refuses_lowered_logical_after(self):
        parsed = parse_snapshot(lower(Fixture().raw))
        with self.assertRaises(VerificationError):
            build_problem(parsed, parsed, 2)

    def test_duplicate_json_keys_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "input.json"
            path.write_text('{"format": "a", "format": "b"}')
            with self.assertRaisesRegex(AdapterError, "duplicate JSON key"):
                load_archive(path)

    def test_cli_receipt_and_no_overwrite(self):
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / "native.json"
            output = Path(temporary) / "semantic.json"
            source.write_text(json.dumps(Fixture().raw))
            with redirect_stdout(io.StringIO()):
                self.assertEqual(main(["lower", str(source), "--output", str(output)]), 0)
            receipt = json.loads(Path(str(output) + ".provenance.json").read_text())
            self.assertEqual(receipt["comparison_scope"], "OPTIMIZER_TRANSFORMATION_PAIR")
            self.assertEqual(receipt["semantic_snapshot_sha256"], hashlib.sha256(output.read_bytes()).hexdigest())
            self.assertEqual(receipt["source_archive_sha256"], hashlib.sha256(source.read_bytes()).hexdigest())
            self.assertIn("native_adapter/lower.py", receipt["adapter_source"]["files"])
            previous = output.read_bytes()
            with redirect_stderr(io.StringIO()):
                self.assertEqual(main(["lower", str(source), "--output", str(output)]), 2)
            self.assertEqual(output.read_bytes(), previous)


@unittest.skipUnless(SOLVER, "set RBO_Z3 to an existing executable; no native build is needed")
class SolverTest(unittest.TestCase):
    def verdict(self, before, after):
        initial, final = parse_snapshot(lower(before)), parse_snapshot(lower(after))
        problem = build_transformation_pair_problem(initial, final, 2, 2000, observation_snapshot=initial)
        return solve(problem, SOLVER, 2, 2000).status

    def test_text_prefix_order_and_symbolic_substring(self):
        f = Fixture(nullable=True)
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Utf8"
        f.scope["1"] = "Utf8", True
        f.raw["operators"][1]["type"] = f.raw["operators"][2]["type"] = row_type(f.scope)
        def prefix(row):
            return f.call("StartsWith", [f.member(row, "1"), f.call("String", [f.expr("Atom", "PROMO")], data_type("String"))],
                          data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(prefix, data_type("Bool", True))
        expected = copy.deepcopy(f.raw)
        def byte_interval(row):
            source = f.member(row, "1")
            def bound(op, text):
                literal = f.call("String", [f.expr("Atom", text)], data_type("String"))
                return f.call(op, [source, literal], data_type("Bool", True))
            return f.call("And", [bound(">=", "PROMO"), bound("<", "PROMP")], data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(byte_interval, data_type("Bool", True))
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        self.assertEqual(self.verdict(f.drop_filter(), f.raw), "COUNTEREXAMPLE")

        def substring(row):
            source = f.call("ToString", [f.member(row, "1")], data_type("String", True))
            args = [f.call("Convert", [f.literal(n), f.descriptor("Uint32")], data_type("Uint32")) for n in (0, 2)]
            part = f.call("Substring", [source, *args], data_type("String", True))
            return f.call("EndsWith", [part, f.call("String", [f.expr("Atom", "2")], data_type("String"))],
                          data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(substring, data_type("Bool", True))
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")
        self.assertEqual(self.verdict(f.drop_filter(), f.raw), "UNKNOWN")

    def test_nullable_parsed_dates_with_total_fallback_and_static_membership(self):
        f = Fixture(nullable=True)
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Utf8"
        f.scope["1"] = "Utf8", True
        f.raw["operators"][1]["type"] = f.raw["operators"][2]["type"] = row_type(f.scope)
        def condition(row):
            def cast(value):
                return f.call("SafeCast", [value, f.descriptor("Date", True)], data_type("Date", True))
            dates = [cast(f.call("String", [f.expr("Atom", value)], data_type("String"))) for value in
                     ("1970-01-01", "2000-02-29")]
            collection = f.expr("List", children=dates, annotation={"kind": 2, "text": "Tuple<Date?,Date?>", "flags": 0})
            parsed = cast(f.member(row, "1"))
            present = f.call("Coalesce", [parsed, cast(f.literal(0))], data_type("Date", True))
            lookup = f.call("Unwrap", [present], data_type("Date"))
            return f.call("SqlIn", [collection, lookup, f.expr("List")], data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, data_type("Bool", True))
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")
        self.assertEqual(self.verdict(f.drop_filter(), f.raw), "UNKNOWN")
        call = next(n for n in f.expressions if n["content_hex"] == hx("Coalesce"))
        call["children"][1] = call["children"][0]
        with self.assertRaisesRegex(AdapterError, "Unwrap"):
            lower(f.raw)

    def test_running_max_functions_share_peer_order_in_one_native_window(self):
        f = Fixture()
        f.raw = f.drop_filter()
        f.expressions = f.raw["expressions"]
        f.scope = {"0": ("Int64", False), "1": ("Decimal(35,2)", True), "2": ("Utf8", True),
                   "3": ("Decimal(35,2)", True)}
        table = f.raw["catalog"]["tables"][0]
        scan = f.raw["operators"][1]
        columns = ["k", "x", "copy", "other"]
        table["columns"] = [{"name": source, "type": t, "nullable": n}
                            for source, (t, n) in zip(columns, f.scope.values())]
        f.raw["registry"].extend({"id": key, "alias_hex": "", "column_hex": hx(name)}
                                 for key, name in (("3", "other"), ("4", "first"), ("5", "second")))
        scan["fields"]["columns"] = [{"id": key, "column_hex": hx(name)} for key, name in zip(f.scope, columns)]
        scan["type"] = row_type(f.scope)
        f.scope.update({"4": f.scope["1"], "5": f.scope["1"]})
        win = f.wrap("Window", f.scope, {"frame": {"type": "Rows", "begin": "UnboundedPreceding", "begin_value": 0,
                         "end": "Following", "end_value": 0}, "partition": ["0"],
                         "order": [{"column": "2", "ascending": True, "nulls_first": True}], "functions": [
                             {"output": output, "kind": "Aggregate", "function": "max", "arguments": ["1"]}
                             for output in ("4", "5")]})
        baseline = copy.deepcopy(f.raw)
        check = f.lambda_(lambda row: f.call("IsNotDistinctFrom", [f.member(row, "4"), f.member(row, "5")],
                                             data_type("Bool")), data_type("Bool"))
        f.wrap("Filter", f.scope, {"partially_pushed_down": False}, [{"role": "predicate", "root": check}])
        self.assertEqual(self.verdict(baseline, f.raw), "VERIFIED_BOUNDED")
        win["fields"]["functions"][1]["arguments"] = ["3"]
        self.assertEqual(self.verdict(baseline, f.raw), "COUNTEREXAMPLE")

    def test_identity_proves_and_dropped_filter_has_counterexample(self):
        fixture = Fixture(nullable=True)
        self.assertEqual(self.verdict(fixture.raw, fixture.raw), "VERIFIED_BOUNDED")
        self.assertEqual(self.verdict(fixture.raw, fixture.drop_filter()), "COUNTEREXAMPLE")

    def test_native_stage_corpus_counts_missing_queries_and_replays_every_root(self):
        from offline.corpus import load_corpus
        from offline.runner import Limits, run_corpus
        from offline.stage import import_stage

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            runs = root / "captures" / "q1.yql"
            queries = root / "queries"
            runs.mkdir(parents=True)
            queries.mkdir()
            for name in ("q1.yql", "q2.yql"):
                (queries / name).write_text("SELECT 1;")
            f = Fixture()
            boundaries = []
            for i, contents in enumerate((f.raw, f.raw, f.raw, f.drop_filter())):
                filename = f"native-structure-{i}.json"
                (runs / filename).write_text(json.dumps(contents))
                item = {"boundary": "Initial" if i < 2 else "Prefix", "root_count": 2, "root_ordinal": i % 2,
                        "result_count": 0, "result_ordinal": None, "native_structure": filename}
                if i >= 2:
                    item["completed_stage"] = "Pruning I"
                boundaries.append(item)
            (runs / "attempt.json").write_text(json.dumps({"query_path": "q1.yql", "requested_stage": "Pruning I",
                                                            "boundaries": boundaries, "query_mode": "data"}))
            corpus = root / "corpus"
            args = (corpus, runs.parent, queries, "suite", "Pruning I",
                    {"export_kind": "synthetic", "description": "Two synthetic native roots"})
            summary = import_stage(*args)
            self.assertEqual(summary["expected_queries"], 2)
            self.assertEqual(summary["captured_queries"], 1)
            self.assertEqual(set(summary["capture_gaps"]), {"q2.yql"})
            self.assertEqual(summary, import_stage(*args))
            for case in load_corpus(corpus)["cases"]:
                self.assertEqual(case["inputs"]["observation"], case["inputs"]["before"])
            replay = run_corpus(corpus, root / "results", Path(SOLVER), verifier_root=Path(__file__).resolve().parents[2],
                                limits=Limits(construction_ms=10_000, solver_ms=2000, wall_seconds=25, host_reserve_mib=1))
            self.assertEqual(replay["counts"], {"VERIFIED_BOUNDED": 1, "COUNTEREXAMPLE": 1})

    def test_native_cli_reuses_archive_and_reports_digests(self):
        fixture = Fixture()
        with tempfile.TemporaryDirectory() as directory:
            initial, after = (Path(directory) / name for name in ("before.json", "after.json"))
            initial.write_text(json.dumps(fixture.raw))
            after.write_text(json.dumps(fixture.drop_filter()))
            output = io.StringIO()
            with redirect_stdout(output):
                code = main(["verify", str(initial), str(after), "--observation", str(initial), "--solver", SOLVER])
            self.assertEqual(code, 1)
            verdict = json.loads(output.getvalue())
            self.assertEqual(verdict["status"], "COUNTEREXAMPLE")
            self.assertEqual(verdict["observation_kind"], "bag")
            self.assertEqual(verdict["native_structure_sha256"]["observation"], hashlib.sha256(initial.read_bytes()).hexdigest())

    def test_packed_tree_and_passive_port(self):
        f = Fixture()
        initial = copy.deepcopy(f.raw)
        packed = f.wrap("CBOTree", f.scope, {"tree_root": "o1", "tree_nodes": ["o1"]})
        packed["children"] = ["o2"]
        f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("port")})
        port = f.wrap("Replicate", {"2": ("Int32", False), "3": ("Int32", False)},
                      {"index": 1, "rebindings": [{"id": "0", "value": "2"}, {"id": "1", "value": "3"}]})
        f.raw["operators"][0]["fields"]["columns"][0]["id"] = "2"
        f.raw["operators"][0]["fields"]["columns"][1]["id"] = "3"
        self.assertEqual(self.verdict(initial, f.raw), "VERIFIED_BOUNDED")
        packed["children"] = ["o1"]
        with self.assertRaisesRegex(AdapterError, "CBOTree boundary"):
            lower(f.raw)
        packed["children"] = ["o2"]
        port["fields"]["rebindings"].pop()
        with self.assertRaisesRegex(AdapterError, "unmaterialized"):
            lower(f.raw)

    def test_grouping_sets_duplicate_and_indicator(self):
        f = Fixture()
        for id_ in ("3", "4", "5"):
            f.raw["registry"].append({"id": id_, "alias_hex": "", "column_hex": hx(id_)})
        f.wrap("Aggregate", {"0": ("Int32", False), "2": ("Uint64", False)}, {
            "phase": "Undefined", "keys": ["0"], "pushed_to_olap": False, "distinct_all": False,
            "traits": [{"input": "1", "output": "2", "function": "count", "distinct": False, "unwrap": False}]})
        group = f.wrap("GroupingSets", {"3": ("Int32", True), "4": ("Uint64", False), "5": ("Uint64", False)},
                       {"sets": [["0"], [], []], "columns": [{"id": "3", "value": "0"}, {"id": "4", "value": "2"}],
                        "indicators": [{"id": "5", "value": "0"}]})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": n, "label_hex": hx(n)} for n in ("3", "4", "5")]
        before = copy.deepcopy(f.raw)
        group["fields"]["sets"].reverse()
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        group["fields"]["sets"].pop(0)
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_rank_without_order_and_private_void_count(self):
        f = Fixture()
        window = f.wrap("Window", {**f.scope, "2": ("Uint64", False)}, {
            "functions": [{"function": "rank", "kind": "Native", "output": "2", "arguments": []}],
            "order": [], "partition": ["0"], "frame": {"type": "Rows", "begin": "UnboundedPreceding",
            "end": "CurrentRow", "begin_value": 0, "end_value": 0}})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("count")}]
        expected = copy.deepcopy(f.raw)
        one = f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", "1")], data_type("Uint64")), data_type("Uint64"))
        mapped = f.op(window["id"], "Map", window["children"], window["type"],
                      {"definitions": [{"output": "2", "expression": one}], "need_to_push": False}, [])
        f.raw["operators"][-1] = mapped
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        f.raw["operators"][-1]["fields"]["definitions"][0]["expression"] = f.lambda_(
            lambda _: f.call("Void", [], data_type("Void")), data_type("Void"))
        f.raw["operators"][-1]["type"] = row_type({**f.scope, "2": ("Void", False)})
        f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("count")})
        aggregate = f.wrap("Aggregate", {"3": ("Uint64", False)}, {
            "phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False,
            "traits": [{"input": "2", "output": "3", "function": "count", "distinct": False, "unwrap": False}]})
        f.raw["operators"][0]["fields"]["columns"][0]["id"] = "3"
        counted = copy.deepcopy(f.raw)
        aggregate["fields"]["traits"][0]["input"] = "0"
        # Remove the unused private carrier in the alternate plan.
        aggregate["children"] = ["o1"]
        f.raw["operators"].remove(mapped)
        self.assertEqual(self.verdict(counted, f.raw), "VERIFIED_BOUNDED")

    def test_membership_casts_and_nested_handler_binding_identity(self):
        f = Fixture(nullable=True)
        expected = copy.deepcopy(f.raw)
        def condition(row):
            param = f.call("Parameter", [f.expr("Atom", "$ignored"), f.descriptor("Int32", True)], data_type("Int32", True))
            value = f.member(row, "1")
            outer = f.expr("Argument", "v", annotation=data_type())
            inner = f.expr("Argument", "v", annotation=data_type())
            wide = f.call("Convert", [outer, f.descriptor("Int64")], data_type("Int64"))
            ten = f.call("Int64", [f.expr("Atom", "10")], data_type("Int64"))
            gt = f.call(">", [wide, ten], data_type("Bool"))
            options = f.expr("List")
            values = f.expr("List", children=[f.literal(10), f.literal(11)],
                            annotation={"kind": 2, "text": "Tuple<Int32,Int32>", "flags": 0})
            present = f.call("SqlIn", [values, inner, options], data_type("Bool"))
            either = f.call("If", [present, gt, gt], data_type("Bool"))
            def handler(arg, body):
                return f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), body], annotation=data_type("Bool"))
            nested = f.call("IfPresent", [param, handler(inner, either), gt], data_type("Bool"))
            no = f.call("Bool", [f.expr("Atom", "false")], data_type("Bool"))
            return f.call("IfPresent", [value, handler(outer, nested), no], data_type("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, data_type("Bool"))
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        next(expr for expr in f.expressions if expr["content_hex"] == hx("Int64") and expr["kind"] == "Callable")["children"] = [f.expr("Atom", "11")]
        self.assertEqual(self.verdict(expected, f.raw), "COUNTEREXAMPLE")

    def test_external_subplan_binding_is_scoped_to_filter(self):
        f = Fixture()
        before = copy.deepcopy(f.raw)
        # A separate scan occurrence of the same table is nonempty for every
        # present outer row. Narrowing that EXISTS to the empty set is visible.
        scan = copy.deepcopy(f.raw["operators"][2])
        scan["id"] = "sub"
        f.raw["operators"].append(scan)
        f.raw["subplans"] = [{"binding": "2", "root": "sub", "kind": 2, "tuple": [],
                              "dependencies": [], "result": None}]
        actual_input = dict(f.scope)
        f.scope["2"] = ("Bool", False)
        predicate = f.lambda_(lambda row: f.call("And", [
            f.call(">", [f.member(row, "1"), f.literal(10)], data_type("Bool")),
            f.member(row, "2")], data_type("Bool")), data_type("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = predicate
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        f.scope = actual_input
        reject = f.lambda_(lambda _: f.call("Bool", [f.expr("Atom", "false")], data_type("Bool")), data_type("Bool"))
        f.raw["operators"].append(f.op("empty", "Filter", ["sub"], row_type(actual_input), {"partially_pushed_down": False},
                                      [{"role": "predicate", "root": reject}]))
        f.raw["subplans"][0]["root"] = "empty"
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_read_aliases_share_the_same_stored_value(self):
        f = Fixture()
        before = copy.deepcopy(f.raw)
        f.raw["registry"][2]["column_hex"] = hx("x")
        read = f.raw["operators"][2]
        read["fields"]["columns"].append({"id": "2", "column_hex": hx("x")})
        f.scope["2"] = f.scope["1"]
        read["type"] = f.raw["operators"][1]["type"] = row_type(f.scope)
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(lambda row: f.call(">", [
            f.member(row, "2"), f.literal(10)], data_type("Bool")), data_type("Bool"))
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        read["fields"]["columns"][-1]["column_hex"] = f.raw["registry"][2]["column_hex"] = hx("k")
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_correlated_bindings_keep_local_and_outer_ids_distinct(self):
        for kind in ("exists", "scalar"):
            with self.subTest(kind=kind):
                f = Fixture()
                before = copy.deepcopy(f.raw)
                outer = dict(f.scope)
                f.raw["registry"].extend({"id": iu, "alias_hex": "", "column_hex": hx(column)}
                                         for iu, column in (("3", "k"), ("4", "capture"), ("5", "count")))
                scan = copy.deepcopy(f.raw["operators"][2])
                scan.update(id="inner", type=row_type({"3": outer["0"]}))
                scan["fields"]["columns"] = [{"id": "3", "column_hex": hx("k")}]
                f.scope = {"3": outer["0"], "4": outer["0"]}
                bind = f.op("capture", "AddDependencies", ["inner"], row_type(f.scope),
                            {"dependencies": [{"local": "4", "outer": "0", "type": data_type()}]}, [])
                equality = f.lambda_(lambda row: f.call("==", [f.member(row, "3"), f.member(row, "4")],
                                                        data_type("Bool")), data_type("Bool"))
                filtered = f.op("matched", "Filter", ["capture"], row_type(f.scope), {"partially_pushed_down": False},
                                [{"role": "predicate", "root": equality}])
                f.raw["operators"].extend((scan, bind, filtered))
                is_scalar = kind == "scalar"
                if is_scalar:
                    f.raw["operators"].append(f.op("total", "Aggregate", ["matched"], row_type({"5": ("Uint64", False)}),
                        {"phase": "Undefined", "keys": [], "distinct_all": False, "pushed_to_olap": False,
                         "traits": [{"input": "3", "output": "5", "function": "count", "distinct": False, "unwrap": False}]}, []))
                f.raw["subplans"] = [{"binding": "2", "root": "total" if is_scalar else "matched",
                                      "kind": 0 if is_scalar else 2, "dependencies": ["0"], "tuple": [],
                                      "result": "5" if is_scalar else None}]
                f.scope = outer | {"2": ("Uint64", True) if is_scalar else ("Bool", False)}
                def predicate(row):
                    positive = f.member(row, "2")
                    if is_scalar:
                        zero = f.call("Uint64", [f.expr("Atom", "0")], data_type("Uint64"))
                        positive = f.call(">", [positive, zero], data_type("Bool", True))
                    return f.call("And", [f.call(">", [f.member(row, "1"), f.literal(10)], data_type("Bool")),
                                          positive], data_type("Bool", is_scalar))
                f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, data_type("Bool", is_scalar))
                self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
                bind["fields"]["dependencies"][0]["outer"] = "1"
                f.raw["subplans"][0]["dependencies"] = ["1"]
                self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_temporal_arithmetic_uses_scaled_bounds_and_truncation(self):
        day = 86_400_000_000
        upper = 49_673 * day
        cases = [
            ("-", "Date", 1, "Interval", 1, "Date", 0, True),
            ("-", "Date", 0, "Interval", 1, "Date", None, True),
            ("+", "Interval", day, "Date", 49_672, "Date", None, True),
            ("-", "Datetime", 1, "Timestamp", 1_000_001, "Interval", -1, False),
            ("+", "Interval", upper - 1, "Interval", 1, "Interval", None, True),
        ]
        for operation, lhs, left, rhs, right, result, expected, nullable in cases:
            with self.subTest(operation=operation, left=left, right=right):
                f = Fixture()
                before = copy.deepcopy(f.raw)
                def check(row):
                    def literal(name, value):
                        return f.call(name, [f.expr("Atom", str(value))], data_type(name))
                    actual = f.call(operation, [literal(lhs, left), literal(rhs, right)], data_type(result, nullable))
                    if expected is None:
                        ok = f.call("Not", [f.call("Exists", [actual], data_type("Bool"))], data_type("Bool"))
                    else:
                        ok = f.call("IsNotDistinctFrom", [actual, literal(result, expected)], data_type("Bool"))
                    return f.call("And", [ok, f.call(">", [f.member(row, "1"), f.literal(10)], data_type("Bool"))],
                                  data_type("Bool"))
                f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(check, data_type("Bool"))
                self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
                self.assertEqual(self.verdict(f.drop_filter(), f.raw), "COUNTEREXAMPLE")

    def test_dependent_join_filter_uses_rebound_domain_and_bag_multiplicity(self):
        f = Fixture()
        outer = dict(f.scope)
        f.raw["registry"].extend({"id": iu, "alias_hex": "", "column_hex": hx(name)}
                                 for iu, name in (("3", "k"), ("4", "capture")))
        scan = copy.deepcopy(f.raw["operators"][2])
        scan.update(id="probe", type=row_type({"3": outer["0"]}))
        scan["fields"]["columns"] = [{"id": "3", "column_hex": hx("k")}]
        f.raw["operators"].append(scan)
        plain = copy.deepcopy(f.raw)
        join = f.wrap("Join", outer | {"3": outer["0"]}, {"keys": [{"left": "1", "right": "3", "equal_nulls": False}],
                      "predicates": [], "join_kind": "Inner", "preserve_input_order": False}, extra_inputs=["probe"])
        expected = f.raw
        f.raw = plain
        f.expressions = plain["expressions"]
        f.scope = {"3": outer["0"], "4": outer["1"]}
        f.raw["operators"].append(f.op("bind", "AddDependencies", ["probe"], row_type(f.scope),
                                       {"dependencies": [{"local": "4", "outer": "2", "type": data_type()}]}, []))
        predicate = f.lambda_(lambda row: f.call("==", [f.member(row, "3"), f.member(row, "4")], data_type("Bool")),
                              data_type("Bool"))
        f.raw["operators"].append(f.op("match", "Filter", ["bind"], row_type(f.scope), {"partially_pushed_down": False},
                                       [{"role": "predicate", "root": predicate}]))
        dependent = f.wrap("DependentJoin", outer | f.scope, {"dependencies": [{"outer": "2", "domain": "1"}]},
                           extra_inputs=["match"])
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        dependent["fields"]["dependencies"][0]["domain"] = "0"
        self.assertEqual(self.verdict(expected, f.raw), "COUNTEREXAMPLE")

    def test_dependent_keyless_aggregate_returns_a_row_for_an_empty_match(self):
        f = Fixture()
        outer = dict(f.scope)
        f.raw["registry"].extend({"id": iu, "alias_hex": "", "column_hex": hx(name)}
                                 for iu, name in (("3", "k"), ("4", "capture"), ("5", "count")))
        expected = f.raw
        zero = f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", "0")], data_type("Uint64")), data_type("Uint64"))
        f.wrap("Map", outer | {"5": ("Uint64", False)}, {"need_to_push": False, "definitions": [
            {"output": "5", "expression": zero}]})
        expected["operators"][0]["fields"]["columns"].append({"id": "5", "label_hex": hx("count")})

        f = Fixture()
        f.raw["registry"] = copy.deepcopy(expected["registry"])
        f.raw["operators"][0]["fields"]["columns"] = copy.deepcopy(expected["operators"][0]["fields"]["columns"])
        scan = copy.deepcopy(f.raw["operators"][2])
        scan.update(id="probe", type=row_type({"3": outer["0"]}))
        scan["fields"]["columns"] = [{"id": "3", "column_hex": hx("k")}]
        f.raw["operators"].append(scan)
        f.scope = {"3": outer["0"], "4": outer["1"]}
        f.raw["operators"].append(f.op("bind", "AddDependencies", ["probe"], row_type(f.scope),
            {"dependencies": [{"local": "4", "outer": "2", "type": data_type()}]}, []))
        def predicate(op, rhs):
            return f.lambda_(lambda row: f.call(op, [f.member(row, "3"), f.member(row, rhs)], data_type("Bool")),
                             data_type("Bool"))
        match = f.op("match", "Filter", ["bind"], row_type(f.scope), {"partially_pushed_down": False},
                     [{"role": "predicate", "root": predicate("<", "3")}])
        f.raw["operators"].append(match)
        f.raw["operators"].append(f.op("count", "Aggregate", ["match"], row_type({"5": ("Uint64", False)}),
            {"phase": "Undefined", "keys": [], "distinct_all": False, "pushed_to_olap": False,
             "traits": [{"function": "count", "input": "3", "output": "5", "distinct": False, "unwrap": False}]}, []))
        f.wrap("DependentJoin", outer | {"5": ("Uint64", False)}, {"dependencies": [{"outer": "2", "domain": "1"}]},
               extra_inputs=["count"])
        semantic = lower(f.raw)
        self.assertIn("lateral_apply", {n["op"] for n in semantic["plan"]["nodes"]})
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        match["expressions"][0]["root"] = predicate("==", "4")
        self.assertEqual(self.verdict(expected, f.raw), "COUNTEREXAMPLE")

    def test_split_decimal_avg_with_tuple_padding_and_alias(self):
        f = Fixture(nullable=True)
        f.raw = f.drop_filter()
        f.expressions = f.raw["expressions"]
        logical, pair = "Decimal(7,2)", "Tuple<Decimal(35,2),Uint64>"
        f.scope["1"] = logical, True
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = logical
        f.raw["operators"][1]["type"] = row_type(f.scope)
        f.raw["registry"].extend({"id": str(i), "alias_hex": "", "column_hex": hx(f"x{i}")} for i in range(3, 8))
        root = f.raw["operators"][0]
        root["fields"]["columns"] = [{"id": "7", "label_hex": hx("a")}]
        def aggregate(phase, fn, source, target):
            return {"phase": phase, "keys": [], "distinct_all": False, "pushed_to_olap": False,
                    "traits": [{"input": source, "output": target, "function": fn, "distinct": False, "unwrap": False}]}
        expected = copy.deepcopy(f.raw)
        expected["operators"].append(f.op("avg", "Aggregate", ["o2"], row_type({"7": (logical, True)}),
                                          aggregate("Undefined", "avg", "1", "7"), []))
        expected["operators"][0]["children"] = ["avg"]

        pair_type = {"kind": 8, "text": f"Optional<{pair}>", "flags": 0,
                     "item": {"kind": 2, "text": pair, "flags": 0}}
        def padded_row(names):
            result = row_type({n: (logical, True) if n != "4" else ("Uint64", False) for n in names})
            for field in result["item"]["items"]:
                if field["name_hex"] != hx("4"):
                    field["type"] = pair_type
            return result
        def descriptor(name, printed, children):
            return f.call(name, children, {"kind": 9, "text": f"Type<{printed}>", "flags": 0})
        def nothing(_):
            scalar = descriptor("DataType", "Decimal(35,2)", [f.expr("Atom", x) for x in ("Decimal", "35", "2")])
            count = descriptor("DataType", "Uint64", [f.expr("Atom", "Uint64")])
            tuple_desc = descriptor("TupleType", pair, [scalar, count])
            return f.call("Nothing", [descriptor("OptionalType", pair + "?", [tuple_desc])], pair_type)
        f.scope = {"4": ("Uint64", False)}
        pad = f.lambda_(nothing, pair_type)
        mapping = {"definitions": [], "need_to_push": False}
        f.raw["operators"].extend([
            f.op("partial", "Aggregate", ["o2"], row_type({"3": (logical, True)}), aggregate("Intermediate", "avg", "1", "3"), []),
            f.op("copy", "Map", ["partial"], row_type({"3": (logical, True)}), mapping, []),
            f.op("other", "Aggregate", ["o2"], row_type(f.scope), aggregate("Intermediate", "count", "1", "4"), []),
            f.op("pad", "Map", ["other"], padded_row(["4", "5"]), {**mapping, "definitions": [{"output": "5", "expression": pad}]}, []),
            f.op("union", "UnionAll", ["pad", "copy"], padded_row(["6"]), {"ordered": False, "columns": [
                {"output": "6", "inputs": ["5", "3"]}]}, []),
            f.op("final", "Aggregate", ["union"], padded_row(["7"]), aggregate("Final", "avg", "6", "7"), []),
        ])
        root["children"] = ["final"]
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        wrong = copy.deepcopy(f.raw)
        next(e for e in wrong["expressions"] if e["content_hex"] == hx("35"))["content_hex"] = hx("34")
        with self.assertRaisesRegex(AdapterError, "descriptor"):
            lower(wrong)

    def test_double_literal_cast_and_integral_average(self):
        f = Fixture()
        def floating_sum(row):
            number = f.call("Double", [f.expr("Atom", "-0.0")], data_type("Double"))
            converted = f.call("Convert", [f.member(row, "0"), f.expr("Atom", "Double")], data_type("Double"))
            return f.call("+", [number, converted], data_type("Double"))
        mapped = f.wrap("Map", f.scope | {"2": ("Double", False)}, {"need_to_push": False, "definitions": [
            {"output": "2", "expression": f.lambda_(floating_sum, data_type("Double"))}]})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("a")}]
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")
        expression = lower(f.raw)["plan"]["nodes"][-2]["columns"][-1]["expression"]
        self.assertEqual(expression["left"]["value"]["bits"], "8000000000000000")
        mapped.update(kind="Aggregate", native_kind=7, type=row_type({"2": ("Double", True)}),
                      fields={"phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False,
                              "traits": [{"input": "1", "output": "2", "function": "avg", "distinct": False, "unwrap": False}]})
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")

    def test_logical_sort_compares_visible_bags_only_for_a_nonbinding_limit(self):
        from unittest.mock import patch
        f = Fixture()
        def count(n):
            return f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", str(n))], data_type("Uint64")), data_type("Uint64"))
        order = [{"column": "0", "ascending": True, "nulls_first": False}]
        top = f.wrap("TopSort", f.scope, {"phase": "Undefined", "order": order}, [{"role": "limit", "root": count(3)}])
        before = copy.deepcopy(f.raw)
        with patch("rbo_verifier.relation.sort_family", side_effect=AssertionError("nonbinding visible ORDER BY")):
            self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        top["fields"]["order"][0]["ascending"] = False
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")
        top["fields"]["order"][0]["ascending"] = True
        top["expressions"][0]["root"] = count(0)
        empty = copy.deepcopy(f.raw)
        f.raw["operators"].remove(f.raw["operators"][1])
        top["children"] = ["o2"]
        self.assertEqual(self.verdict(empty, f.raw), "VERIFIED_BOUNDED")

    def test_parse_date_matches_minikql_numeric_field_widths(self):
        from native_adapter.scalars import Scalar, numeric_cast
        from datetime import date
        for spelling, expected in (("1999-2-01", date(1999, 2, 1)), ("2000-2-29", date(2000, 2, 29)),
                                    ("2001-02-29", None), ("1999-002-1", None), ("1999-2-1x", None)):
            literal = Scalar({"kind": "literal", "type": "String", "value": spelling}, "String", False)
            value = numeric_cast("SafeCast", literal, ("Date", True))
            if expected is None:
                self.assertEqual(value.expression, {"kind": "null", "type": "Date"})
            else:
                self.assertEqual(value.guaranteed_value["value"], (expected - date(1970, 1, 1)).days)

    def test_limit_top_sort_and_unannotated_offset(self):
        fixture = Fixture(nullable=True)
        def count(n):
            return fixture.lambda_(lambda _: fixture.call("Uint64", [fixture.expr("Atom", str(n))], None), None)
        one = count(1)
        order = [{"column": "1", "ascending": True, "nulls_first": False}]
        top = fixture.wrap("TopSort", fixture.scope, {"phase": "Undefined", "order": order},
                           [{"role": "limit", "root": one}])
        before = copy.deepcopy(fixture.raw)
        top.update(kind="Sort", expressions=[{"role": "limit", "root": None}])
        limit = fixture.wrap("Limit", fixture.scope, {"phase": "Undefined"},
                             [{"role": "count", "root": one}, {"role": "offset", "root": count(0)}])
        self.assertTrue(lower(before)["plan"]["nodes"][-2]["order"][0]["nulls_first"])
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")
        limit["expressions"][1]["root"] = one
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")

    def test_filtered_cross_join_keeps_nullable_residual(self):
        fixture = Fixture(nullable=True)
        right = copy.deepcopy(fixture.raw["operators"][2])
        right["id"] = "right"
        right["type"] = row_type({"2": ("Int32", False)})
        right["fields"]["columns"] = [{"id": "2", "column_hex": hx("k")}]
        fixture.raw["registry"][2]["column_hex"] = hx("k")
        fixture.raw["operators"].append(right)
        fixture.scope["2"] = ("Int32", False)
        predicate = fixture.lambda_(lambda arg: fixture.call(
            "==", [fixture.member(arg, "1"), fixture.member(arg, "2")], data_type("Bool", True)),
            data_type("Bool", True))
        join = fixture.wrap("Join", fixture.scope, {"join_kind": "Cross", "keys": [], "predicates": [predicate],
                            "preserve_input_order": False}, extra_inputs=["right"])
        before = copy.deepcopy(fixture.raw)
        join["fields"]["predicates"] = []
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")
        fixture.wrap("Filter", fixture.scope, {"partially_pushed_down": False},
                     [{"role": "predicate", "root": predicate}])
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")

    def test_semi_join_against_shared_scan(self):
        fixture = Fixture()
        fields = {"keys": [{"left": "0", "right": "0", "equal_nulls": False}], "predicates": [],
                  "join_kind": "LeftSemi", "preserve_input_order": False}
        before = copy.deepcopy(fixture.raw)
        fixture.wrap("Join", fixture.scope, fields, extra_inputs=["o2"])
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")
        fields["join_kind"] = "LeftOnly"
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")
        fields["preserve_input_order"] = True
        with self.assertRaisesRegex(AdapterError, "evaluation dependency"):
            lower(fixture.raw)

    def test_union_multiplicity_and_grouping(self):
        fixture = Fixture()
        before = copy.deepcopy(fixture.raw)
        fixture.wrap("UnionAll", fixture.scope, {"columns": [
            {"output": name, "inputs": [name, name]} for name in fixture.scope], "ordered": False},
            extra_inputs=["o1"])
        duplicated = copy.deepcopy(fixture.raw)
        self.assertEqual(self.verdict(before, duplicated), "COUNTEREXAMPLE")
        fixture.wrap("Aggregate", fixture.scope, {"phase": "Undefined", "distinct_all": False,
                     "pushed_to_olap": False, "keys": list(fixture.scope), "traits": []})
        once = Fixture()
        once.wrap("Aggregate", once.scope, {"phase": "Undefined", "distinct_all": False,
                  "pushed_to_olap": False, "keys": list(once.scope), "traits": []})
        self.assertEqual(self.verdict(once.raw, fixture.raw), "VERIFIED_BOUNDED")

    def test_optional_division_and_decimal_literal_rounding(self):
        fixture = Fixture()
        def predicate(arg):
            positive = fixture.call(">", [fixture.member(arg, "1"), fixture.literal(10)], data_type("Bool"))
            divided = fixture.call("/", [fixture.member(arg, "0"), fixture.literal(0)], data_type("Int32", True))
            zero = fixture.call("Coalesce", [divided, fixture.literal(0)], data_type())
            equal = fixture.call("==", [zero, fixture.literal(0)], data_type("Bool"))
            def value(text):
                return fixture.call("Decimal", [fixture.expr("Atom", s) for s in (text, "5", "2")],
                                    data_type("Decimal(5,2)"))
            tie = fixture.call("==", [value("1.235"), value("1.24")], data_type("Bool"))
            return fixture.call("And", [positive, equal, tie], data_type("Bool"))
        before = copy.deepcopy(fixture.raw)
        fixture.raw["operators"][1]["expressions"][0]["root"] = fixture.lambda_(predicate, data_type("Bool"))
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")
        next(n for n in fixture.expressions if n["content_hex"] == hx("1.24"))["content_hex"] = hx("1.23")
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")

    def test_xor_extension_matches_boolean_inequality_and_detects_or_mutation(self):
        fixture = Fixture()
        predicate = fixture.lambda_(lambda arg: fixture.call("Xor", [
            fixture.call(">", [fixture.member(arg, "1"), fixture.literal(10)], data_type("Bool")),
            fixture.call(">", [fixture.member(arg, "0"), fixture.literal(10)], data_type("Bool")),
        ], data_type("Bool")), result_type=data_type("Bool"))
        fixture.raw["operators"][1]["expressions"][0]["root"] = predicate
        expected = copy.deepcopy(fixture.raw)
        next(n for n in expected["expressions"] if n["content_hex"] == hx("Xor"))["content_hex"] = hx("!=")
        self.assertEqual(self.verdict(fixture.raw, expected), "VERIFIED_BOUNDED")
        changed = copy.deepcopy(fixture.raw)
        next(n for n in changed["expressions"] if n["content_hex"] == hx("Xor"))["content_hex"] = hx("Or")
        self.assertEqual(self.verdict(fixture.raw, changed), "COUNTEREXAMPLE")


if __name__ == "__main__":
    unittest.main()
