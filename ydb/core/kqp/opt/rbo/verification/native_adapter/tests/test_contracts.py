"""Contract boundaries for native scalar applications."""

from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import struct
import tempfile
import unittest

from native_adapter import AdapterError
from native_adapter.lower import lower
from native_adapter.cli import main
from native_adapter.contracts import abstract_cast, load_assumptions
from native_adapter.scalars import DEFAULT_SCALAR_HANDLERS, Scalar, numeric_cast
from . import test_adapter as fixtures
from .test_udfs import Calls


def filtered(name="Example.Score", different=False, threshold=10):
    f = fixtures.Fixture()
    calls = Calls(f)

    def predicate(row):
        def score(key):
            return calls.apply(name, ("Int32",), "Int32?", [f.member(row, key)])
        same = f.call("IsNotDistinctFrom", [score("1"), score("0" if different else "1")], calls.annotation("Bool"))
        test = f.call(">", [f.member(row, "1"), f.literal(threshold)], calls.annotation("Bool"))
        return f.call("And", [test, same], calls.annotation("Bool"))

    f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, calls.annotation("Bool"))
    return f.raw


def project_json(path, *, stored_column=False, as_double=False):
    f = fixtures.Fixture()
    u = Calls(f)
    if stored_column:
        f.scope = {"0": ("JsonDocument", True)}
        root, _, read = f.raw["operators"]
        root["children"] = [read["id"]]
        f.raw["operators"] = [root, read]
        f.raw["catalog"]["tables"][0]["columns"] = [dict(name="k", type="JsonDocument", nullable=True)]
        read["type"] = fixtures.row_type(f.scope)
        read["fields"].update(storage_type=2, columns=read["fields"]["columns"][:1])

    def extract(row):
        data = f.member(row, "0") if stored_column else f.call(
            "SafeCast", [u.literal("String", '{"item":"v"}'), u.desc("JsonDocument?")], u.annotation("JsonDocument?"))
        parts = [data, u.literal("Utf8", path), f.call("JsonVariables", [], None)]
        for _ in range(2):
            parts.extend([u.atom("DefaultValue"), f.call("Null", [], None)])
        value = f.call("JsonValue", parts, u.annotation("Utf8?"))
        if as_double:
            return f.call("SafeCast", [value, u.desc("Double?")], u.annotation("Double?"))
        return value

    name = "Double" if as_double else "Utf8"
    expr = f.lambda_(extract, u.annotation(name + "?"))
    f.wrap("Map", {**f.scope, "2": (name, True)},
           {"need_to_push": False, "definitions": [{"expression": expr, "output": "2"}]})
    label = "key" if stored_column else "json"
    f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": fixtures.hx(label)}]
    return f.raw


def stored_json(path, *, second_path=None, filtered=False, fixture=None):
    f = fixture or fixtures.Fixture()
    u = Calls(f)
    root, _, read = f.raw["operators"]
    root["children"] = [read["id"]]
    if not filtered:
        root["fields"]["columns"] = root["fields"]["columns"][:1]
        read["fields"]["columns"] = read["fields"]["columns"][:1]
    table = f.raw["catalog"]["tables"][0]
    table["columns"] = [dict(name="k", type="JsonDocument", nullable=True)]
    fields = {"0": ("Utf8", True)}
    if filtered:
        table["columns"].append(dict(name="x", type="Int32", nullable=False))
        fields["1"] = "Int32", False
    if second_path is not None:
        read["fields"]["columns"].append({"id": "2", "column_hex": fixtures.hx("copy")})
        root["fields"]["columns"].append({"id": "2", "label_hex": fixtures.hx("other")})
        fields["2"] = "Utf8", True
    f.raw.update(operators=[root, read], logical_complete=False)
    read.update(complete=False, type=fixtures.row_type(fields))
    read["fields"]["storage_type"] = 2
    extra = ",'1':Int32" if filtered else ""
    other = ",'2':Utf8?" if second_path is not None else ""
    src = {"kind": 20, "text": f"Flow<Struct<'0':JsonDocument?{extra}>>", "flags": 0}
    out = {"kind": 20, "text": f"Flow<Struct<'0':Utf8?{extra}{other}>>", "flags": 0}
    flow = f.expr("Argument", "arg", annotation=src)
    source = flow
    if filtered:
        condition = f.expr("List", children=[u.atom("gt"), u.atom("1"), f.literal(10), u.desc("Bool")],
                           annotation={"kind": 1, "text": "Unit", "flags": 0})
        source = f.call("KqpOlapFilter", [flow, condition], src)
    result = u.annotation("Utf8?")
    def item(member, target):
        value = f.call("KqpOlapJsonValue", [u.atom("0"), u.literal("Utf8", member), u.desc("Utf8")], result)
        return f.call("KqpOlapProjection", [value, u.atom(target)], result)
    entries = [item(path, "0")]
    if second_path is not None:
        entries.append(item(second_path, "2"))
    signature = "Tuple<Utf8?,Utf8?>" if second_path is not None else "Tuple<Utf8?>"
    items = f.expr("List", children=entries, annotation={"kind": 2, "text": signature, "flags": 0})
    project = f.call("KqpOlapProjections", [source, items], out)
    process = f.expr("Lambda", children=[f.expr("Arguments", children=[flow]), project], annotation=out)
    next(e for e in read["expressions"] if e["role"] == "olap_filter")["root"] = process
    return f.raw


class CastTest(unittest.TestCase):
    def test_boolean_conversions(self):
        from rbo_verifier import floating, smt
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.scalar import Encoder

        script = smt.Script()
        encoder = Encoder(script, semantic_mode=floating.SEMANTIC_MODE)

        def cast(src, value, dst):
            source = {"kind": "null", "type": src} if value is None else {
                "kind": "literal", "type": src, "value": value}
            result = numeric_cast("SafeCast", Scalar(source, src, value is None), (dst, value is None))
            expr = parse_expression(result.expression, "cast")
            inferred = infer_expression(expr, {}, "cast", binary64_mode=True)
            self.assertEqual((inferred.name, inferred.nullable), result.signature)
            return encoder.evaluate(expr, {})

        for value in (-2, -1, 0, 1, 2):
            self.assertEqual(cast("Int32", value, "Bool").value, smt.bool_value(bool(value)))
        self.assertEqual(cast("Uint64", None, "Bool").is_null, smt.TRUE)
        for dst in ("Int8", "Uint64", "Double", "Utf8", "String"):
            self.assertEqual(cast("Bool", None, dst).is_null, smt.TRUE)
            for flag in (False, True):
                result = cast("Bool", flag, dst)
                self.assertEqual(result.is_null, smt.FALSE)
                if dst in ("String", "Utf8"):
                    expected = script.string_atom(str(flag).lower())
                elif dst == "Double":
                    expected = smt.int_value(0x3ff0000000000000 if flag else 0)
                else:
                    expected = smt.int_value(int(flag))
                self.assertEqual(result.value, expected)

    def test_abstract_cast_respects_overload_and_presence(self):
        from rbo_verifier import smt
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.scalar import Encoder, Value

        arg = Scalar({"kind": "column", "column": "x"}, "String", True)
        with self.assertRaisesRegex(AdapterError, "can return NULL"):
            abstract_cast(arg, ("Bool", False))
        self.assertIsNone(abstract_cast(arg, ("JsonDocument", True)))
        functions = set()
        for dst in ("Decimal(9,1)", "Decimal(9,2)", "Datetime", "Bool", "Float"):
            expr = parse_expression(abstract_cast(arg, (dst, True)).expression, "cast")
            functions.add(expr.args[1].fingerprint)
            value = Encoder(smt.Script()).evaluate(expr, {"x": Value("String", smt.TRUE, smt.ZERO)})
            self.assertEqual(value.is_null, smt.TRUE)
        self.assertEqual(len(functions), 5)
        with self.assertRaisesRegex(AdapterError, "can return NULL"):
            abstract_cast(Scalar(arg.expression, "Double", False), ("Bool", False))

    def test_float_arithmetic_keeps_its_width_on_both_casts_and_columns(self):
        source = Scalar({"kind": "column", "column": "x"}, "Int32", False)
        self.assertIsNone(abstract_cast(source, ("Float", False)))
        value = numeric_cast("SafeCast", source, ("Float", False))
        for operand in (value, Scalar(source.expression, "Float", False)):
            with self.subTest(operand=operand):
                comparison = DEFAULT_SCALAR_HANDLERS["=="]("==", [operand, operand])
                self.assertEqual(comparison.expression["left"], operand.expression)
                total = DEFAULT_SCALAR_HANDLERS["+"]("+", [operand, operand])
                self.assertEqual(total.signature, ("Float", False))
                self.assertEqual(total.expression["type"], "Float")
                self.assertTrue(total.expression["fingerprint"].endswith("Float.add(Float,Float)"))


class ContractTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.path = self.root / "contracts.json"
        self.signature = dict(name="Example.Score", args=["Int32"], result="Int32?", automap=True, blocks=False)
        self.write(self.signature)

    def write(self, *entries):
        self.path.write_text(json.dumps({"format": "total-deterministic-udfs-v1", "functions": entries}))

    def verify(self, left, right, *flags):
        a, b = self.root / "a.json", self.root / "b.json"
        a.write_text(json.dumps(left))
        b.write_text(json.dumps(right))
        with redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()) as err:
            main(["verify", str(a), str(b), "--observation", str(a), "--solver", fixtures.SOLVER, *flags])
        return json.loads(out.getvalue() or err.getvalue())

    def test_storage_json_reads_original_document_and_preserves_filter(self):
        from rbo_verifier.ir import parse_snapshot
        snapshot = parse_snapshot(lower(stored_json("$.a", second_path="$.b", filtered=True)))
        scan, project, _ = snapshot.plan.nodes
        self.assertEqual([c.source for c in scan.columns], ["k", "x"])
        self.assertEqual(scan.predicate.kind, "gt")
        self.assertEqual(scan.predicate.args[0].column, "1")
        terms = {c.output: c.expression for c in project.columns}
        self.assertEqual(terms["1"].column, "1")
        self.assertEqual([(terms[n].args[0].column, terms[n].args[1].value) for n in ("0", "2")],
                         [("0", "$.a"), ("0", "$.b")])

    def test_storage_json_rejects_rebinding_and_type_drift(self):
        for change in ("duplicate", "overwrite", "missing", "unknown", "wrong_source", "filter", "flow"):
            raw = stored_json("$.a", second_path="$.b", filtered=True)
            nodes = {n["id"]: n for n in raw["expressions"]}
            def last(name):
                return next(n for n in reversed(raw["expressions"]) if n["content_hex"] == fixtures.hx(name))
            if change == "filter":
                nodes[last("KqpOlapFilter")["children"][1]]["type"] = None
            elif change == "flow":
                last("KqpOlapProjections")["type"]["text"] = "Flow<Struct<'0':Utf8?>>"
            elif change == "wrong_source":
                nodes[last("KqpOlapJsonValue")["children"][0]]["content_hex"] = fixtures.hx("2")
            elif change == "missing":
                entries = nodes[last("KqpOlapProjections")["children"][1]]
                entries["children"].pop()
                entries["type"]["text"] = "Tuple<Utf8?>"
            else:
                target = {"duplicate": "0", "overwrite": "1", "unknown": "9"}[change]
                nodes[last("KqpOlapProjection")["children"][1]]["content_hex"] = fixtures.hx(target)
            with self.subTest(change=change), self.assertRaises(AdapterError):
                lower(raw)

    def test_json_double_cast_keeps_the_nullable_result_and_target_descriptor(self):
        from rbo_verifier.ir import parse_snapshot
        raw = project_json("$.a", stored_column=True, as_double=True)
        outer = parse_snapshot(lower(raw)).plan.nodes[1].columns[-1].expression
        self.assertEqual(outer.kind, "if_present")
        source, term, missing = outer.args
        self.assertEqual((term.kind, term.result_type, term.nullable), ("opaque", "Double", True))
        self.assertTrue(term.fingerprint.endswith("SafeCast.Utf8ToDouble"))
        self.assertEqual((term.args[0].kind, missing.kind), ("bound", "null"))
        self.assertEqual(source.args[1].value, "$.a")
        cast = next(n for n in raw["expressions"] if n["content_hex"] == fixtures.hx("SafeCast"))
        cast["type"] = fixtures.data_type("Utf8", True)
        with self.assertRaisesRegex(AdapterError, "target differs"):
            lower(raw)

    def test_ordered_storage_projection_keeps_the_key_and_checks_local_limit(self):
        from rbo_verifier.ir import parse_snapshot

        f = fixtures.Fixture()
        raw = stored_json("$.a", second_path="$.b", filtered=True, fixture=f)
        root, read = raw["operators"]
        raw["catalog"]["tables"][0].update(primary_key=["x"], unique_keys=[dict(columns=["x"], nulls_distinct=False)])
        read["fields"]["sort_direction"] = 1
        columns = [dict(source=name, output=str(i)) for i, name in enumerate(("k", "x", "copy"))]
        scan = dict(id="o2", op="scan", table="T", storage="column", native_olap_filter=True,
                    native_sort_direction=1, columns=columns, predicate=None, pushed_limit=None)
        order = [dict(column="1", ascending=True, nulls_first=True)]
        def count(n):
            return f.call("Uint64", [f.expr("Atom", str(n))], fixtures.data_type("Uint64"))
        top = f.lambda_(lambda _: count(2), fixtures.data_type("Uint64"))
        sort = f.op("o1", "TopSort", ["o2"], read["type"], dict(phase="Intermediate", order=order),
                    [dict(role="limit", root=top)])
        root["children"] = ["o1"]
        sort["stage_id"] = read["stage_id"] = 5
        raw.update(operators=[root, sort, read], stage_graph_present=True)
        raw["stage_graph"]["stage_ids"] = [5]
        stage = dict(id="s0", nodes=["o2", "o1", "o0"], inputs=[], source_storage="column",
                     outputs=[dict(index=0, node="o0")])
        raw["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
        def prefix(n):
            next(r for r in read["expressions"] if r["role"] == "limit")["root"] = count(n)
            scan["pushed_limit"] = {"kind": "literal", "type": "Uint64", "value": n}
        prefix(2)
        stored, project, top, _ = parse_snapshot(lower(raw)).plan.nodes
        self.assertIsNone(stored.pushed_limit)
        self.assertEqual(stored.predicate.kind, "gt")
        self.assertEqual((project.input, top.input, top.limit.value), (stored.id, project.id, 2))
        prefix(1)
        with self.assertRaisesRegex(AdapterError, "smaller than"):
            lower(raw)
        prefix(2)
        order[0]["column"] = "0"
        with self.assertRaisesRegex(AdapterError, "complete required integer primary key"):
            lower(raw)

    def test_contract_grammar_is_closed(self):
        for patch in (dict(name="Digest.IntHash64"), dict(name="Random"), dict(blocks=1), dict(extra=True),
                      dict(result="Int32??"), dict(args=["Double"]), dict(args=[]), dict(automap=None)):
            self.write(self.signature | patch)
            with self.assertRaises(AdapterError):
                load_assumptions(self.path)
        self.write(self.signature, self.signature)
        with self.assertRaises(AdapterError):
            load_assumptions(self.path)

    def test_json_path_single_token_and_quoted_member_boundaries(self):
        from native_adapter.contracts import json_member_name

        for path, key in (('$."_"', '_'), ('$._a', '_a'), ('$.__', '__'), ('$.a$b', 'a$b'),
                          ("$.'a.b'", 'a.b'), ('$."a b"', 'a b'), ('$."東京"', '東京'),
                          ('$."a\'b"', "a'b"), ("$.'a\"b'", 'a"b')):
            with self.subTest(path=path):
                self.assertEqual(json_member_name(path), key)
                lower(project_json(path, stored_column=True))
                lower(stored_json(path))
        for path in ('$._', '$.$', '$.1', '$.a.b', '$.x[0]', '$."x"."y"', '$.""', r'$."a\nb"', '$."a\nb"'):
            with self.subTest(path=path):
                self.assertIsNone(json_member_name(path))
                for raw in (project_json(path, stored_column=True), stored_json(path)):
                    with self.assertRaisesRegex(AdapterError, "static single-member path"):
                        lower(raw)

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_changed_integer_to_float_projection_returns_a_replayable_witness(self):
        def projection(key):
            f = fixtures.Fixture()
            u = Calls(f)
            target = u.annotation("Float")
            expr = f.lambda_(lambda row: f.call("SafeCast", [f.member(row, key), u.desc("Float")], target), target)
            f.wrap("Map", {**f.scope, "2": ("Float", False)},
                   {"need_to_push": False, "definitions": [{"expression": expr, "output": "2"}]})
            f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": fixtures.hx("cast")}]
            return f.raw

        original = projection("0")
        self.assertEqual(self.verify(original, original)["status"], "VERIFIED_BOUNDED")
        mismatch = self.verify(original, projection("1"))
        self.assertEqual(mismatch["status"], "COUNTEREXAMPLE", mismatch)
        projected = [row for row in mismatch["witness"]["T"] if row["x"] > 10]

        def result(column):
            return sorted(struct.pack(">f", row[column]) for row in projected)

        self.assertNotEqual(result("x"), result("k"))

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_contracts_do_not_leak_between_checks_or_invent_witnesses(self):
        original = fixtures.Fixture().raw
        flags = ("--assume-total-udfs", str(self.path))
        status = self.verify(original, filtered(), *flags, "--row-bounds", "1", "2")
        for r in status["results"]:
            self.assertEqual(r["status"], "VERIFIED_BOUNDED_CONDITIONAL", r)
            self.assertEqual(r["assumptions"], [{"kind": "total_deterministic_udfs", **r["assumed_total_udfs"]}])
            self.assertEqual(r["assumed_total_udfs"]["functions"], [self.signature])
            self.assertEqual(r["assumed_total_udfs"]["sha256"], hashlib.sha256(self.path.read_bytes()).hexdigest())
        mismatch = self.verify(original, filtered(different=True), *flags)
        self.assertEqual(mismatch["status"], "UNKNOWN", mismatch)
        self.assertEqual(mismatch["assumptions"], status["results"][0]["assumptions"])
        self.assertEqual(self.verify(original, original, *flags)["status"], "VERIFIED_BOUNDED_CONDITIONAL")
        self.assertEqual(self.verify(original, original)["status"], "VERIFIED_BOUNDED")
        for mode in ((), ("--explicit-rows",)):
            changed = self.verify(original, filtered(threshold=11), *flags, *mode)
            self.assertEqual(changed["status"], "COUNTEREXAMPLE_CONDITIONAL", changed)
            self.assertEqual(changed["assumptions"], mismatch["assumptions"])
            self.assertTrue(changed["witness"])
        self.assertNotIn("witness", mismatch)
        self.assertEqual(self.verify(original, filtered())["status"], "UNSUPPORTED")
        for patch in (dict(result="Int32"), dict(args=["Uint32"]), dict(blocks=True), dict(automap=False)):
            self.write(self.signature | patch)
            self.assertEqual(self.verify(original, filtered(), *flags)["status"], "UNSUPPORTED")
        self.write(self.signature)
        for flag, value in (("has_side_effects", True), ("cse_safe", False), ("position_aware", True)):
            raw = filtered()
            next(n for n in raw["expressions"] if n["content_hex"] == fixtures.hx("Apply"))[flag] = value
            self.assertEqual(self.verify(original, raw, *flags)["status"], "UNSUPPORTED")

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_json_path_is_an_argument_and_unknown_defaults_are_rejected(self):
        raw = project_json("$.item")
        self.assertEqual(self.verify(raw, raw)["status"], "VERIFIED_BOUNDED")
        self.assertEqual(self.verify(raw, project_json("$.other"))["status"], "UNKNOWN")
        with self.assertRaises(AdapterError):
            lower(project_json("bad path"))
        next(n for n in raw["expressions"] if n["content_hex"] == fixtures.hx("DefaultValue"))["content_hex"] = fixtures.hx("Error")
        with self.assertRaises(AdapterError):
            lower(raw)

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_dynumber_equality_folds_only_proven_present_decimal_literals(self):
        def compare(value, reference="1.23"):
            f = fixtures.Fixture()
            u = Calls(f)
            def predicate(row):
                def cast(text):
                    return f.call("SafeCast", [u.literal("String", text), u.desc("DyNumber?")],
                                  u.annotation("DyNumber?"))
                return f.call("==", [cast(reference), cast(value)], u.annotation("Bool?"))
            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, u.annotation("Bool?"))
            return f.raw
        initial = compare("1.23")
        for left, right in (("1.23", "+001.230"), ("-0.00", "0"), ("-0010", "-10.0"),
                            ("0.01", "00.0100"), ("9" * 38, "9" * 38)):
            self.assertEqual(self.verify(initial, compare(left, right))["status"], "VERIFIED_BOUNDED")
        for left, right in (("1.32", "1.23"), ("0.01", "0.1"), ("10", "1"), ("-1", "1"),
                            ("9" * 38, "9" * 37 + "8")):
            self.assertEqual(self.verify(initial, compare(left, right))["status"], "COUNTEREXAMPLE")
        for value in ("9" * 39, "123e-2", "1.2.3", "１.２３"):
            self.assertEqual(self.verify(initial, compare(value))["status"], "UNKNOWN")
        with self.assertRaisesRegex(AdapterError, "short source literal"):
            lower(compare("1" * 4097))

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_string_counterexample_must_survive_every_function_interpretation(self):
        def capture(suffix, negate):
            f = fixtures.Fixture()
            u = Calls(f)
            f.scope["1"] = "String", False
            f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "String"
            for op in f.raw["operators"][1:]:
                op["type"] = fixtures.row_type(f.scope)

            def predicate(row):
                x = f.member(row, "1")
                flag = u.annotation("Bool")
                anchor = f.call("==", [x, u.literal("String", "café")], flag)
                test = f.call("EndsWith", [x, u.literal("String", suffix)], flag)
                return f.call("And", [anchor, f.call("Not", [test], flag) if negate else test], flag)

            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, u.annotation("Bool"))
            return f.raw

        before = capture("é", False)
        for flags in ((), ("--explicit-rows",)):
            report = self.verify(before, capture("é", True), "--rows", "1", *flags)
            self.assertEqual(report["status"], "COUNTEREXAMPLE", report)
            self.assertEqual(report["witness_method"], "function_independent")
            row, = report["witness"]["T"]
            self.assertEqual(row["x"], "café")
            self.assertTrue(row["x"].encode().endswith("é".encode()))
            # Only café can pass either gate. Both suffix tests on that
            # literal have exact byte semantics, including negation.
            report = self.verify(before, capture("a", True), "--rows", "1", *flags)
            self.assertEqual(report["status"], "VERIFIED_BOUNDED", report)
            self.assertNotIn("witness", report)
            self.assertNotIn("witness_method", report)

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_opaque_catalog_column_can_only_be_replayed_as_null(self):
        for kind in ("JsonDocument", "DyNumber"):
            fixture = fixtures.Fixture()
            table = fixture.raw["catalog"]["tables"][0]
            table["columns"].append(dict(name="doc", type=kind, nullable=True))
            verdict = self.verify(fixture.raw, fixture.drop_filter(), "--rows", "1")
            self.assertEqual(verdict["status"], "COUNTEREXAMPLE", verdict)
            self.assertEqual(verdict["witness_method"], "function_independent")
            row, = verdict["witness"]["T"]
            self.assertIsNone(row["doc"])
            self.assertLessEqual(row["x"], 10)

            table["columns"][-1]["nullable"] = False
            verdict = self.verify(fixture.raw, fixture.drop_filter(), "--rows", "1")
            self.assertEqual(verdict["status"], "UNKNOWN", verdict)
            self.assertNotIn("witness", verdict)
            self.assertIn("opaque input", verdict["reason"])

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_null_only_search_cannot_prove_a_filter_redundant(self):
        f = fixtures.Fixture(nullable=True)
        f.scope["1"] = "JsonDocument", True
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "JsonDocument"
        root, pred, read = f.raw["operators"]
        root["fields"]["columns"] = root["fields"]["columns"][:1]
        read["type"] = pred["type"] = fixtures.row_type(f.scope)
        flag = fixtures.data_type("Bool")

        def present(row):
            return f.call("Exists", [f.member(row, "1")], flag)

        pred["expressions"][0]["root"] = f.lambda_(present, flag)
        verdict = self.verify(f.raw, f.drop_filter(), "--rows", "1")
        self.assertEqual(verdict["status"], "COUNTEREXAMPLE", verdict)
        self.assertIsNone(verdict["witness"]["T"][0]["x"])
        # Dropping WHERE x IS NULL only changes rows with real documents.
        pred["expressions"][0]["root"] = f.lambda_(lambda row: f.call("Not", [present(row)], flag), flag)
        verdict = self.verify(f.raw, f.drop_filter(), "--rows", "1")
        self.assertEqual(verdict["status"], "UNKNOWN", verdict)
        self.assertNotIn("witness", verdict)

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_column_projection_checks_its_own_signature(self):
        raw = stored_json('$."a.b"')
        self.assertEqual(self.verify(raw, raw)["status"], "VERIFIED_BOUNDED")
        self.assertEqual(self.verify(raw, stored_json("$.other"))["status"], "UNKNOWN")
        op = next(n for n in raw["expressions"] if n["content_hex"] == fixtures.hx("KqpOlapJsonValue"))
        op["type"] = fixtures.data_type("String", True)
        with self.assertRaises(AdapterError):
            lower(raw)

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_routed_json_projection_keeps_the_storage_function_distinct(self):
        from rbo_verifier.ir import SnapshotError, parse_snapshot
        from rbo_verifier.verify import build_problem, solve

        raw = stored_json("$.item")
        root, read = raw["operators"]
        read["stage_id"] = 5
        raw["catalog"]["tables"][0]["columns"].append(dict(name="extra", type="Int32", nullable=False))
        raw.update(stage_graph_present=True)
        raw["stage_graph"]["stage_ids"] = [5]
        scan = dict(id=read["id"], op="scan", table="T", storage="column", native_olap_filter=True,
                    columns=[dict(source="k", output="0")], predicate=None, pushed_limit=None,
                    predicate_columns=[dict(source="extra", output="hidden")])
        stage = dict(id="s0", nodes=[read["id"], root["id"]], inputs=[], source_storage="column",
                     outputs=[dict(index=0, node=root["id"])])
        raw["execution"] = {"reads": {read["id"]: scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
        final = parse_snapshot(lower(raw))
        stored, projected, _ = final.plan.nodes
        self.assertEqual(final.stage_graph.stages[0].nodes[:2], (stored.id, projected.id))
        self.assertTrue(projected.columns[0].expression.fingerprint.endswith("KqpOlapJsonValue"))
        initial = project_json("$.item", stored_column=True)
        initial["catalog"] = raw["catalog"]
        problem = build_problem(parse_snapshot(lower(initial)), final, 2, 5000)
        self.assertEqual(solve(problem, fixtures.SOLVER, 2, 5000).status, "UNKNOWN")
        # A true storage predicate with hidden scan fields still admits
        # each document. Keep both function identities in the explanation.
        a, b = self.root / "initial.json", self.root / "final.json"
        a.write_text(json.dumps(initial))
        b.write_text(json.dumps(raw))
        with redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()) as err:
            main(["verify-endpoint", str(a), str(b), "--rows", str(10**18), "--solver", fixtures.SOLVER])
        report = json.loads(out.getvalue() or err.getvalue())
        self.assertEqual(report["status"], "UNKNOWN", report)
        self.assertEqual(report["solver_row_bound"], 1)
        condition = report["equivalence_condition"]
        self.assertEqual(condition["column"], "k")
        self.assertTrue(condition["before"].endswith("JsonValue.NullOnEmptyOrError"))
        self.assertTrue(condition["after"].endswith("KqpOlapJsonValue"))
        self.assertEqual(condition["literal_arguments"], [{"type": "Utf8", "value": "$.item"}])
        example = report["conditional_counterexample"]
        self.assertEqual(example["witness"]["T"][0], {"k": '{"item":10000000000}', "extra": 0})
        self.assertEqual(example["output_bags"]["after"], ["10000000000", "10000000001"])
        scan["pushed_limit"] = {"kind": "literal", "type": "Uint64", "value": 1}
        with self.assertRaisesRegex(AdapterError, "physical read limit differs"):
            lower(raw)
        scan["pushed_limit"] = None
        scan["predicate_columns"][0]["source"] = "missing"
        with self.assertRaisesRegex(SnapshotError, "unknown predicate source"):
            lower(raw)

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_json_projection_exposes_the_missing_function_equality(self):
        for path in ("$.item", '$."a.b"'):
            scalar = project_json(path, stored_column=True)
            for first, last in ((scalar, stored_json(path)), (stored_json(path), scalar)):
                v = self.verify(first, last, "--rows", str(10**18))
                self.assertEqual(v["status"], "UNKNOWN", v)
                self.assertEqual(v["solver_row_bound"], 1)
                self.assertNotIn("witness", v)
                condition = v["equivalence_condition"]
                self.assertEqual(condition["comparison"], "null_safe_equality")
                self.assertEqual((condition["table"], condition["column"]), ("T", "k"))
                self.assertEqual(condition["literal_arguments"], [{"type": "Utf8", "value": path}])
                self.assertEqual(condition["before"].endswith("JsonValue.NullOnEmptyOrError"), first is scalar)
                self.assertEqual(condition["after"].endswith("KqpOlapJsonValue"), first is scalar)
                example = v["conditional_counterexample"]
                self.assertEqual(example["status"], "COUNTEREXAMPLE_CONDITIONAL")
                self.assertEqual(example["condition"]["accessor"], "ColumnShard.SubColumns.VisitValues")
                self.assertEqual(example["replay"], ["kqp_rbo_json_replay", "--example-rows", "2", path])
                member = "item" if path == "$.item" else "a.b"
                self.assertEqual([json.loads(r["k"]) for r in example["witness"]["T"]],
                                 [{member: 10**10}, {member: 10**10 + 1}])
                # This pair has no DISTINCT. Both copies must reach the client.
                self.assertEqual(example["output_bags"]["before" if first is scalar else "after"], ["1e+10"] * 2)
                self.assertEqual(example["output_bags"]["after" if first is scalar else "before"],
                                 ["10000000000", "10000000001"])
            changed_path = self.verify(scalar, stored_json("$.other"), "--rows", "2")
            self.assertEqual(changed_path["status"], "UNKNOWN")
            self.assertNotIn("equivalence_condition", changed_path)
            self.assertNotIn("conditional_counterexample", changed_path)

    @unittest.skipUnless(fixtures.SOLVER, "requires Z3")
    def test_subcolumn_witness_obeys_every_row_restriction(self):
        pair = project_json("$.id", stored_column=True), stored_json("$.id")
        for raw in pair:
            table, = raw["catalog"]["tables"]
            table["columns"].extend(dict(name=c, type="Int32", nullable=False) for c in ("a", "b"))
            table["unique_keys"] = [dict(columns=["a"], nulls_distinct=False)]

        for flags, keys in (
            (["--rows=1"], [0]),
            (["--rows=2", "--table-rows=T=1"], [0]),
            (["--rows=2", "--integer-range=T.a=-4..-3"], [-4, -3]),
            (["--rows=2", "--integer-range=T.a=7..7"], [7]),
            (["--rows=2", "--integer-range=T.b=0..0", "--max-key-rows=T:b=1"], [0]),
            (["--rows=2", "--integer-range=T.b=0..0", "--determines=T:b=a"], [0]),
        ):
            with self.subTest(flags=flags):
                result = self.verify(*pair, *flags)
                self.assertEqual(result["status"], "UNKNOWN", result)
                self.assertNotIn("witness", result)
                example = result["conditional_counterexample"]
                self.assertEqual([r["a"] for r in example["witness"]["T"]], keys)
                self.assertEqual(example["replay"][2], str(len(keys)))
        for flags in (["--rows=0"], ["--rows=3", "--max-key-rows=T:a=0"]):
            result = self.verify(*pair, *flags)
            self.assertEqual(result["status"], "VERIFIED_BOUNDED", result)
            self.assertNotIn("conditional_counterexample", result)

        # A nullable key still rejects two equal non-NULL assignments.
        for raw in pair:
            table, = raw["catalog"]["tables"]
            table["columns"][1]["nullable"] = True
            table["unique_keys"][0]["nulls_distinct"] = True
        result = self.verify(*pair, "--rows=2", "--integer-range=T.a=7..7")
        self.assertEqual([r["a"] for r in result["conditional_counterexample"]["witness"]["T"]], [7])

    def test_subcolumn_trace_requires_unfiltered_matching_distinct_and_take(self):
        from dataclasses import replace
        from native_adapter.json_example import subcolumn_example
        from rbo_verifier.ir import Aggregate, AggregateTrait, Expr, Filter, Limit, parse_snapshot
        from rbo_verifier.row_lifting import function_condition

        def distinct(raw, take, filtered=False):
            snap = parse_snapshot(lower(raw))
            plan = snap.plan
            name, = plan.output
            trait = AggregateTrait(name, "distinct", "value", "Utf8", True, False, False)
            group = Aggregate("d", plan.root, (name,), (trait,), "undefined", True)
            inputs = plan.nodes
            if filtered:
                inputs += (Filter("f", plan.root, Expr("literal", result_type="Bool", nullable=False, value=False)),)
                group = replace(group, input="f")
            count = Expr("literal", result_type="Uint64", nullable=False, value=take)
            limit = Limit("take", "d", count, None, "undefined")
            return replace(snap, plan=replace(plan, nodes=(*inputs, group, limit), root="take", output=("value",)))

        scalar, stored = project_json("$.item", stored_column=True), stored_json("$.item")
        for count in (1, 2):
            a, b = distinct(scalar, count), distinct(stored, count)
            condition = function_condition(a, b)
            example = subcolumn_example(a, condition, 10**18)
            self.assertEqual(len(example["witness"]["T"]), count)
            self.assertEqual(example["output_bags"]["before"], ["1e+10"])
            self.assertEqual(len(example["output_bags"]["after"]), count)
            self.assertIsNone(function_condition(a, distinct(stored, count, filtered=True)))
            self.assertIsNone(function_condition(a, distinct(stored, count + 1)))
