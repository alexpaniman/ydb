"""Normalized applications seen in TPC-H Q4/Q7 and TPC-DS Q5/Q17."""

from contextlib import redirect_stdout
from datetime import date
import io
import json
from pathlib import Path
import tempfile
import unittest

from native_adapter import AdapterError
from native_adapter.cli import main
from native_adapter.lower import Lowerer, lower
from native_adapter.constant_context import proves_constant_context
from . import test_adapter as fixtures


TM = "Resource<'DateTime2.TM'>"


class Calls:
    def __init__(self, fixture):
        self.f = fixture

    def annotation(self, value):
        if value.endswith("?"):
            return {"kind": 8, "text": "Optional<" + value[:-1] + ">", "flags": 0, "item": self.annotation(value[:-1])}
        return {"kind": 14 if value == TM else 6, "text": value, "flags": 0}

    def desc(self, value):
        ty = {"kind": 9, "text": f"Type<{value}>", "flags": 0}
        if value.endswith("?"):
            return self.f.call("OptionalType", [self.desc(value[:-1])], ty)
        if value == "Void":
            return self.f.call("VoidType", [], ty)
        name = "DateTime2.TM" if value == TM else value
        return self.f.call("ResourceType" if value == TM else "DataType", [self.atom(name)], ty)

    def atom(self, value):
        return self.f.expr("Atom", value)

    def list(self, *children):
        return self.f.expr("List", children=children)

    def apply(self, name, args, result, values, *, user=(), blocks=False, automap=True, optional_last=False, strict=True):
        f = self.f
        def described(call, text, children):
            return f.call(call, children, {"kind": 9, "text": f"Type<{text}>", "flags": 0})
        if user:
            argtext = f"Tuple<{','.join(user)}>"
            arglist = described("TupleType", argtext, [self.desc(u) for u in user])
            usertype = described("TupleType", f"Tuple<{argtext},Struct<>,Tuple<>>", [
                arglist, described("StructType", "Struct<>", []), described("TupleType", "Tuple<>", [])])
        else:
            usertype = self.desc("Void")
        params = [self.list(self.desc(args[0]), *([self.atom(""), self.atom("1")] if automap else [])),
                  *(self.list(self.desc(a)) for a in args[1:])]
        descriptors = [args[0] + ("{Flags:AutoMap}" if automap else ""), *args[1:]]
        if optional_last:
            descriptors[-1] = "[" + descriptors[-1] + "]"
        argtypes = ",".join(descriptors)
        signature = f"Callable<({argtypes})->{result}>"
        header = self.list(self.atom("1")) if optional_last else self.list()
        cached = described("CallableType", signature, [header, self.list(self.desc(result)), *params])
        flags = [self.list(self.atom("blocks"))] if blocks else []
        if strict:
            flags.append(self.list(self.atom("strict")))
        fn = f.call("Udf", [self.atom(name), f.call("Void", [], fixtures.data_type("Void")), usertype, self.atom(""),
                            cached, self.desc("Void"), self.atom(""), self.list(*flags)],
                    {"kind": 12, "text": signature, "flags": 0})
        return f.call("Apply", [fn, *values], self.annotation(result))

    def literal(self, name, value):
        return self.f.call(name, [self.atom(str(value))], self.annotation(name))

    def parsed_date(self, fmt, text, *, if_present=False):
        f = self.f
        signature = f"Callable<(String{{Flags:AutoMap}})->{TM}?>"
        factory = f"Callable<(String,[Uint16?])->{signature}>"
        def fn_type(sig, *args):
            return f.call("CallableType", args, {"kind": 9, "text": f"Type<{sig}>", "flags": 0})
        parser = fn_type(signature, self.list(), self.list(self.desc(TM + "?")),
                         self.list(self.desc("String"), self.atom(""), self.atom("1")))
        cached = fn_type(factory, self.list(self.atom("1")), self.list(parser),
                         self.list(self.desc("String")), self.list(self.desc("Uint16?")))
        fn = f.call("Udf", [self.atom("DateTime2.Parse"), f.call("Void", [], fixtures.data_type("Void")),
                            self.desc("Void"), self.atom(""), cached, self.desc("Void"), self.atom(""), self.list()],
                    {"kind": 12, "text": factory, "flags": 0})
        parser = f.call("Apply", [fn, fmt], {"kind": 12, "text": signature, "flags": 0})
        resource = f.call("Apply", [parser, text], self.annotation(TM + "?"))
        arg = f.expr("Argument", "tm", annotation=self.annotation(TM))
        date_value = self.apply("DateTime2.MakeDate", (TM,), "Date", [arg], blocks=True)
        if if_present:
            date_value = f.call("Just", [date_value], self.annotation("Date?"))
        lam = f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), date_value],
                     annotation=self.annotation("Date?" if if_present else "Date"))
        if if_present:
            missing = f.call("Nothing", [self.desc("Date?")], self.annotation("Date?"))
            return f.call("IfPresent", [resource, lam, missing], self.annotation("Date?"))
        return f.call("Map", [resource, lam], self.annotation("Date?"))


    def regexp(self, value, pattern_text):
        f = self.f
        fields = ("CaseSensitive DotNl Literal LogErrors LongestMatch MaxMem NeverCapture NeverNl "
                  "OneLine PerlClasses PosixSyntax Utf8 WordBoundary").split()
        types = {name: "Uint64" if name == "MaxMem" else "Bool" for name in fields}
        printed = "Struct<" + ",".join(f"'{k}':{v}" for k, v in types.items()) + ">"
        signature = f"Tuple<String,{printed}?>"

        def descriptor(name, text, args):
            return f.call(name, args, {"kind": 9, "text": f"Type<{text}>", "flags": 0})

        members = [self.list(self.atom(k), self.desc(v)) for k, v in types.items()]
        struct = descriptor("StructType", printed, members)
        optional = descriptor("OptionalType", printed + "?", [struct])
        config_type = descriptor("TupleType", signature, [self.desc("String"), optional])
        item = fixtures.struct_type({k: (v, False) for k, v in types.items()})
        item["text"] = printed
        settings = f.call("Nothing", [optional], {"kind": 8, "text": f"Optional<{printed}>", "flags": 0, "item": item})
        pattern = self.literal("String", pattern_text)
        config = f.expr("List", children=[pattern, settings], annotation={"kind": 2, "text": signature, "flags": 0})
        test = self.apply("Re2.Grep", ("String?",), "Bool", [value], automap=False)
        nodes = {e["id"]: e for e in f.expressions}
        fn = nodes[test]["children"][0]
        args = nodes[fn]["children"]
        args[1], args[5], args[7] = config, config_type, self.list()
        return test, pattern, settings, config


@unittest.skipUnless(fixtures.SOLVER, "set RBO_Z3")
class UdfTest(unittest.TestCase):
    def test_default_regexp_checks_configuration_and_options(self):
        f = fixtures.Fixture()
        calls = Calls(f)
        value = f.call("Nothing", [calls.desc("String?")], calls.annotation("String?"))
        test, pattern, settings, config = calls.regexp(value, "^a")
        nodes = {e["id"]: e for e in f.expressions}
        item = nodes[settings]["type"]["item"]
        atom = nodes[pattern]["children"][0]
        for text, expected in (("^a", "Re2.Grep"), (r"^a\$", "Re2.Grep"), ("^a$", "Re2.Match")):
            nodes[atom]["content_hex"] = fixtures.hx(text)
            actual = Lowerer(f.raw).scalar(test, None, {})
            self.assertEqual(actual.expression["name"], expected)
            self.assertEqual(actual.signature, ("Bool", False))
        nodes[atom]["content_hex"] = fixtures.hx("(")
        with self.assertRaisesRegex(AdapterError, "unsupported RE2 pattern"):
            Lowerer(f.raw).scalar(test, None, {})
        nodes[atom]["content_hex"] = fixtures.hx("abc")
        parameter = f.call("Parameter", [calls.atom("$pattern"), calls.desc("String")], calls.annotation("String"))
        nodes[config]["children"][0] = parameter
        with self.assertRaisesRegex(AdapterError, "captured language version"):
            Lowerer(f.raw).scalar(test, None, {})
        f.raw["language_version"] = 202603
        dynamic = Lowerer(f.raw).scalar(test, None, {})
        self.assertEqual(dynamic.expression["fingerprint"], "native-re2-filter-v1:202603:Re2.Grep")
        self.assertEqual(dynamic.expression["args"][1]["name"], "$pattern")
        nodes[config]["children"][0] = pattern
        item["items"][0]["type"]["text"] = "Uint32"
        with self.assertRaisesRegex(AdapterError, "expected Bool"):
            Lowerer(f.raw).scalar(test, None, {})
        item["items"][0]["type"]["text"] = "Bool"
        nodes[settings]["content_hex"] = fixtures.hx("Just")
        with self.assertRaisesRegex(AdapterError, "expected Nothing"):
            Lowerer(f.raw).scalar(test, None, {})

    def test_unbalanced_regexp_groups_depend_on_the_executor_version(self):
        from native_adapter.scalars import Scalar
        from rbo_verifier.regexp import unbalanced_groups

        for pattern in ("(", "a(b", ")(", "x)"):
            self.assertTrue(unbalanced_groups(pattern))
        for pattern in ("(a)", r"\(", "[(]", "(?#", "(?i)", "a|b", "", "a" * 256 + "("):
            self.assertFalse(unbalanced_groups(pattern))

        f = self.regexp_filter()
        read = f.raw["operators"][-1]
        calls = Calls(f)
        argument = f.expr("Argument", "str")
        test, *_ = calls.regexp(argument, "a(b")
        bindings = {argument: Scalar({"kind": "column", "column": "1"}, "String", True)}
        for version in (202502, 202503, 202603):
            f.raw["language_version"] = version
            scan = next(n for n in lower(f.raw)["plan"]["nodes"] if n["op"] == "scan")
            self.assertEqual(scan.get("error_on_nonempty", False), version >= 202503)
            pushed = Lowerer(f.raw).scalar(test, None, {}, column_arguments=bindings)
            self.assertEqual(pushed.expression, {"kind": "literal", "type": "Bool", "value": False})
        read["fields"]["storage_type"] = 1
        with self.assertRaisesRegex(AdapterError, "full column read"):
            lower(f.raw)

    @staticmethod
    def regexp_filter():
        f = fixtures.Fixture(nullable=True)
        f.scope["1"] = "String", True
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "String"
        _, node, read = f.raw["operators"]
        read["fields"]["storage_type"] = 2
        for op in (node, read):
            op["type"] = fixtures.row_type(f.scope)
        calls = Calls(f)
        node["expressions"][0]["root"] = f.lambda_(
            lambda row: calls.regexp(f.member(row, "1"), "a(b")[0], calls.annotation("Bool"))
        return f

    def test_conditional_commands_never_certify_a_failing_filter_as_false(self):
        from rbo_verifier.conditions import Condition

        f = self.regexp_filter()
        f.raw["language_version"] = 202603
        with tempfile.TemporaryDirectory() as tmp:
            left, right = (Path(tmp) / s for s in ("before", "after"))
            left.write_text(json.dumps(f.raw))
            calls = Calls(f)
            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(
                lambda _: calls.literal("Bool", "false"), calls.annotation("Bool"))
            right.write_text(json.dumps(f.raw))
            args = [str(left), str(right), "--observation", str(left), "--rows", "2"]
            for condition in Condition:
                if not condition.accepts_pair:
                    continue
                flags = ["--max-group-rows", "2"] if condition is Condition.GROUP else []
                with self.subTest(condition=condition), redirect_stdout(io.StringIO()) as output:
                    self.assertEqual(main([condition.command, *args, *flags]), 2)
                    self.assertEqual(json.loads(output.getvalue())["status"], "UNKNOWN")
            if fixtures.SOLVER:
                for flags in ([], ["--explicit-rows"]):
                    with self.subTest(flags=flags), redirect_stdout(io.StringIO()) as output:
                        self.assertEqual(main(["verify", *args, "--solver", fixtures.SOLVER, *flags]), 1)
                        result = json.loads(output.getvalue())
                        self.assertEqual(result["status"], "COUNTEREXAMPLE")
                        self.assertEqual(result["witness_error_side"], "before")

    def test_lowering_a_filter_cannot_write_its_error_back_into_the_capture(self):
        f = self.regexp_filter()
        f.raw["language_version"] = 202603
        scan = lower(f.raw)["plan"]["nodes"][0]
        self.assertTrue(scan.pop("error_on_nonempty"))
        f.raw.update(stage_graph_present=True, logical_complete=False)
        f.raw["stage_graph"]["stage_ids"] = [5]
        for node in f.raw["operators"]:
            node["complete"] = False
            if node["kind"] != "Root":
                node["stage_id"] = 5
        stage = {"id": "s0", "inputs": [], "nodes": ["o2", "o1", "o0"],
                 "outputs": [{"index": 0, "node": "o0"}], "source_storage": "column"}
        f.raw["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
        original = json.dumps(f.raw, sort_keys=True)
        self.assertTrue(lower(f.raw)["plan"]["nodes"][0]["error_on_nonempty"])
        self.assertEqual(json.dumps(f.raw, sort_keys=True), original)
        calls = Calls(f)
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(
            lambda _: calls.literal("Bool", "false"), calls.annotation("Bool"))
        self.assertNotIn("error_on_nonempty", lower(f.raw)["plan"]["nodes"][0])

    def assert_filter(self, f, expression, expected):
        before = fixtures.Fixture().raw
        def predicate(row):
            a, b = expression(row), expected(row)
            exact = f.call("IsNotDistinctFrom", [a, b], fixtures.data_type("Bool"))
            original = f.call(">", [f.member(row, "1"), f.literal(10)], fixtures.data_type("Bool"))
            return f.call("And", [original, exact], fixtures.data_type("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, fixtures.data_type("Bool"))
        self.assertEqual(fixtures.SolverTest.verdict(self, before, f.raw), "VERIFIED_BOUNDED")
        self.assertEqual(fixtures.SolverTest.verdict(self, f.drop_filter(), f.raw), "COUNTEREXAMPLE")

    def test_unicode_substring_checks_optional_length_and_character_count(self):
        for supplied in (True, False):
            f = fixtures.Fixture()
            u = Calls(f)

            def count(_):
                def index(n):
                    return f.call("Just", [u.literal("Uint64", n)], u.annotation("Uint64?"))

                values = [u.literal("Utf8", "é日🙂"), index(1)]
                if supplied:
                    values.append(index(1))
                part = u.apply("Unicode.Substring", ("Utf8", "Uint64?", "Uint64?"), "Utf8", values,
                               blocks=True, optional_last=True)
                return u.apply("Unicode.GetLength", ("Utf8",), "Uint64", [part], blocks=True)

            self.assert_filter(f, count, lambda _: u.literal("Uint64", 1 if supplied else 2))
            flag = next(n for n in f.expressions if n["content_hex"] == fixtures.hx("blocks"))
            flag["content_hex"] = fixtures.hx("unexpected-setting")
            with self.assertRaises(AdapterError):
                lower(f.raw)

    def test_string_udfs_on_missing_haystack_return_false(self):
        for name in ("String.Contains", "String.StartsWith", "String.EndsWith"):
            f = fixtures.Fixture()
            u = Calls(f)

            def predicate(_):
                missing = f.call("Nothing", [u.desc("String?")], u.annotation("String?"))
                return u.apply(name, ("String?", "String"), "Bool", [missing, u.literal("String", "")],
                               blocks=name == "String.Contains", automap=False)

            self.assert_filter(f, predicate, lambda _: u.literal("Bool", "false"))

    def test_day_interval_and_udf_signature(self):
        f = fixtures.Fixture()
        u = Calls(f)
        self.assert_filter(f, lambda _: u.apply("DateTime2.IntervalFromDays", ("Int32",), "Interval?", [f.literal(-14)], blocks=True),
                           lambda _: u.literal("Interval", -14 * 86400000000))
        flag = next(n for n in f.expressions if n["content_hex"] == fixtures.hx("strict"))
        flag["content_hex"] = fixtures.hx("unexpected-setting")
        with self.assertRaisesRegex(AdapterError, "settings differ"):
            lower(f.raw)

    def test_constant_interval_substitution_checks_the_udf_and_its_operand(self):
        def fixture(folded):
            f = fixtures.Fixture()
            u = Calls(f)
            def body(row):
                literal = u.literal("Interval", -14 * 86400000000)
                days = (f.call("Just", [literal], u.annotation("Interval?")) if folded else
                        u.apply("DateTime2.IntervalFromDays", ("Int32",), "Interval?", [f.literal(-14)], blocks=True))
                return f.call("IsNotDistinctFrom", [literal, days], u.annotation("Bool"))
            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(body, u.annotation("Bool"))
            return f

        before, after = fixture(False), fixture(True)
        lower(before.raw)
        lower(after.raw)
        self.assertTrue(proves_constant_context(fixtures.NativeArchive(before.raw), fixtures.NativeArchive(after.raw)))
        strict = next(n for n in before.expressions if n["content_hex"] == fixtures.hx("strict"))
        strict["content_hex"] = fixtures.hx("other")
        self.assertFalse(proves_constant_context(fixtures.NativeArchive(before.raw), fixtures.NativeArchive(after.raw)))

    def test_function_independent_witness_and_possible_hash_collision(self):
        f = fixtures.Fixture()
        u = Calls(f)
        def digest(value):
            return u.apply("Digest.IntHash64", ("Uint64",), "Uint64", [u.literal("Uint64", value)])
        # Removing the filter admits x <= 10 independently of all hash values.
        self.assert_filter(f, lambda _: digest(7), lambda _: digest(7))
        before = fixtures.Fixture().raw
        def changed(row):
            equality = f.call("==", [digest(7), digest(8)], u.annotation("Bool"))
            guard = f.call(">", [f.member(row, "1"), f.literal(10)], u.annotation("Bool"))
            return f.call("And", [guard, equality], u.annotation("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(changed, u.annotation("Bool"))
        # The second mutation depends on whether two hash values collide.
        self.assertEqual(fixtures.SolverTest.verdict(self, before, f.raw), "UNKNOWN")
        for n in f.expressions:
            if n["content_hex"] == fixtures.hx("Digest.IntHash64"):
                n["content_hex"] = fixtures.hx("Unaudited.Hash64")
        with self.assertRaisesRegex(AdapterError, "unsupported scalar Udf"):
            lower(f.raw)

    def test_hex_decode_constant_and_invalid_hex(self):
        for encoded, decoded in (("54", "T"), ("", ""), ("c3a9", "é"), ("5", None), ("T1", None)):
            with self.subTest(encoded=encoded):
                f = fixtures.Fixture()
                u = Calls(f)
                def literal(text):
                    return f.call("Just", [u.literal("String", text)], u.annotation("String?"))
                def decode(_):
                    return u.apply("String.HexDecode", ("String?",), "String?", [literal(encoded)],
                                   automap=False, blocks=True)
                def expected(_):
                    return literal(decoded) if decoded is not None else f.call(
                        "Nothing", [u.desc("String?")], u.annotation("String?"))
                self.assert_filter(f, decode, expected)

    def test_url_slices_require_the_non_strict_optional_string_overloads(self):
        for name in ("Url.CutWWW", "Url.GetHost"):
            f = fixtures.Fixture()
            calls = Calls(f)
            value = f.call("Nothing", [calls.desc("String?")], calls.annotation("String?"))

            def apply(**kwargs):
                expr = calls.apply(name, ("String?",), "String?", [value], automap=False, **kwargs)
                return Lowerer(f.raw).scalar(expr, None, {})
            result = apply(blocks=True, strict=False)
            self.assertEqual(result.signature, ("String", True))
            self.assertTrue(result.expression["fingerprint"].endswith(name))
            with self.assertRaisesRegex(AdapterError, "Udf expected List"):
                apply(blocks=True)
            with self.assertRaisesRegex(AdapterError, "Udf settings differ"):
                apply()

    def test_calendar_end_of_month_and_binding(self):
        f = fixtures.Fixture()
        u = Calls(f)
        def shifted(_):
            start = (date(2000, 1, 31) - date(1970, 1, 1)).days
            resource = u.apply("DateTime2.Split", ("Date",), TM, [u.literal("Date", start)], user=("Date",), blocks=True)
            shifted = u.apply("DateTime2.ShiftMonths", (TM, "Int32"), TM + "?", [resource, f.literal(1)],
                              user=("Date", "Int32"))
            arg = f.expr("Argument", "tm", annotation=u.annotation(TM))
            made = u.apply("DateTime2.MakeDate", (TM,), "Date", [arg], blocks=True)
            handler = f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), made], annotation=u.annotation("Date"))
            return f.call("Map", [shifted, handler], u.annotation("Date?"))
        self.assert_filter(f, shifted, lambda _: u.literal("Date", (date(2000, 2, 29) - date(1970, 1, 1)).days))
        day = next(n for n in f.expressions if n["kind"] == "Atom" and n["content_hex"] == fixtures.hx("11016"))
        day["content_hex"] = fixtures.hx("11017")
        self.assertEqual(fixtures.SolverTest.verdict(self, fixtures.Fixture().raw, f.raw), "COUNTEREXAMPLE")

    def test_numeric_date_parser_checks_format_and_both_optional_forms(self):
        for fmt, text, expected in (("%d%%%m/%Y", "29%02/2000", date(2000, 2, 29)),
                                    ("%Y%m%d", "19700101", date(1970, 1, 1)),
                                    ("%Y-%m-%d", "2105-12-31", date(2105, 12, 31)),
                                    ("%Y-%m-%d", "2106-01-01", None), ("%Y-%m-%d", "1969-12-31", None),
                                    ("%d/%m/%Y", "29/02/2100", None), ("%d/%m/%Y", "3/02/2000", None),
                                    ("%Y%m%d", "20231020x", None)):
            with self.subTest(fmt=fmt, text=text):
                f = fixtures.Fixture()
                u = Calls(f)
                def parsed(_):
                    return u.parsed_date(u.literal("String", fmt), u.literal("String", text),
                                         if_present=expected is None or "%" in text)
                def literal(_):
                    if expected is None:
                        return f.call("Nothing", [u.desc("Date?")], u.annotation("Date?"))
                    return u.literal("Date", (expected - date(1970, 1, 1)).days)
                self.assert_filter(f, parsed, literal)

    def test_date_parser_offset_checks_version_and_converts_local_midnight_to_utc(self):
        for text, day in (("2023-10-20 +0000", date(2023, 10, 20)), ("2024-03-01 +00:01", date(2024, 2, 29)),
                          ("1970-01-02 +23", date(1970, 1, 1)), ("1970-01-01 +0001", None),
                          ("1970-01-01 -2359", date(1970, 1, 1)), ("1970-01-01 +24", None),
                          ("2023-10-20 +12:60", None), ("2106-01-01 +01", None)):
            with self.subTest(text=text):
                f = fixtures.Fixture()
                f.raw["language_version"] = 202505
                u = Calls(f)

                def parsed(_):
                    return u.parsed_date(u.literal("String", "%Y-%m-%d %z"), u.literal("String", text),
                                         if_present=True)

                def expected(_):
                    if day is None:
                        return f.call("Nothing", [u.desc("Date?")], u.annotation("Date?"))
                    return u.literal("Date", (day - date(1970, 1, 1)).days)

                self.assert_filter(f, parsed, expected)

    def test_date_parser_needs_a_known_version_and_a_stateless_zone_scan(self):
        for version, text, message in ((None, "+00", "captured YQL"), (202504, "+00", "captured YQL"),
                                       (202603, "Z", "terminal numeric offset"), (True, "+00", "nonnegative integer"),
                                       (1 << 32, "+00", "invalid YQL language version")):
            with self.subTest(version=version, text=text):
                f = fixtures.Fixture()
                if version is not None:
                    f.raw["language_version"] = version
                u = Calls(f)
                parsed = u.parsed_date(u.literal("String", "%Y-%m-%d %z"), u.literal("String", "2024-12-01 " + text))
                root = f.lambda_(lambda _: f.call("Exists", [parsed], u.annotation("Bool")), u.annotation("Bool"))
                f.raw["operators"][1]["expressions"][0]["root"] = root
                with self.assertRaisesRegex(AdapterError, message):
                    lower(f.raw)

    def test_pushed_date_parser_checks_the_inferred_input_type(self):
        from native_adapter.olap_predicates import _total
        from native_adapter.scalars import Scalar

        f = fixtures.Fixture()
        u = Calls(f)
        text = f.expr("Argument", "text")
        expr = u.parsed_date(u.literal("String", "%Y%m%d"), text, if_present=True)
        nodes = {e["id"]: e for e in f.expressions}
        source = nodes[expr]["children"][0]
        nodes[source]["type"] = nodes[expr]["type"] = None

        def parse(name, nullable):
            column = Scalar({"kind": "column", "column": "0"}, name, nullable)
            return Lowerer(f.raw).scalar(expr, None, {}, column_arguments={text: column})

        parsed = parse("String", False)
        self.assertEqual(parsed.signature, ("Date", True))
        self.assertTrue(_total(parsed.expression))
        self.assertFalse(_total(dict(parsed.expression, fingerprint="unreviewed")))
        for signature in (("String", True), ("Int64", False)):
            with self.assertRaisesRegex(AdapterError, "calendar parser expects two Strings"):
                parse(*signature)
        nodes[source]["type"] = u.annotation("Int64?")
        with self.assertRaises(AdapterError):
            parse("String", False)

    def test_numeric_date_parser_rejects_unreviewed_formats(self):
        for fmt in ("%Y-%m-%d%Z", "%Y%m%d%", "%Y%Y%m%d"):
            with self.subTest(fmt=fmt):
                f = fixtures.Fixture()
                u = Calls(f)
                parsed = u.parsed_date(u.literal("String", fmt), u.literal("String", "20231020"))
                root = f.lambda_(lambda _: f.call("Exists", [parsed], u.annotation("Bool")), u.annotation("Bool"))
                f.raw["operators"][1]["expressions"][0]["root"] = root
                with self.assertRaisesRegex(AdapterError, "numeric year, month and day"):
                    lower(f.raw)

    def test_symbolic_date_parser_shares_only_the_same_format_and_text(self):
        f = fixtures.Fixture()
        u = Calls(f)
        def parsed(fmt, if_present):
            text = f.call("Parameter", [u.atom("$text"), u.desc("String")], u.annotation("String"))
            return u.parsed_date(u.literal("String", fmt), text, if_present=if_present)
        # Dropping x > 10 changes the output regardless of the parse result
        # on the supplied parameter. Both calls have the same format.
        self.assert_filter(f, lambda _: parsed("%Y-%m-%d", True), lambda _: parsed("%Y-%m-%d", False))
        patterns = [n for n in f.expressions if n["content_hex"] == fixtures.hx("%Y-%m-%d")]
        self.assertEqual(len(patterns), 2)
        patterns[0]["content_hex"] = fixtures.hx("%Y-%d-%m")
        self.assertEqual(fixtures.SolverTest.verdict(self, fixtures.Fixture().raw, f.raw), "UNKNOWN")
        fallback = next(n for n in f.expressions if n["content_hex"] == fixtures.hx("Nothing"))
        fallback.update(content_hex=fixtures.hx("Just"), children=[u.literal("Date", 0)])
        with self.assertRaisesRegex(AdapterError, "expected Nothing"):
            lower(f.raw)

    def test_year_through_optional_map_and_timestamp_conversion(self):
        for day in [date(1970, 1, 1), date(2000, 2, 29), date(2099, 12, 31), date(2100, 3, 1), date(2105, 12, 31)]:
            with self.subTest(day=day):
                f = fixtures.Fixture()
                u = Calls(f)
                def extract(_):
                    arg = f.expr("Argument", "timestamp", annotation=u.annotation("Timestamp"))
                    split = u.apply("DateTime2.Split", ("Timestamp",), TM, [arg], user=("Timestamp",), blocks=True)
                    year = u.apply("DateTime2.GetYear", (TM,), "Uint16", [split], user=("Timestamp?",))
                    handler = f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), year], annotation=u.annotation("Uint16"))
                    cast = f.call("SafeCast", [u.literal("Date", (day - date(1970, 1, 1)).days),
                                              u.desc("Timestamp?")], u.annotation("Timestamp?"))
                    return f.call("Map", [cast, handler], u.annotation("Uint16?"))
                self.assert_filter(f, extract, lambda _: u.literal("Uint16", day.year))

    def test_split_date_component_and_clock_signature(self):
        f = fixtures.Fixture()
        u = Calls(f)
        split = u.apply("DateTime2.Split", ("Date",), TM, [u.literal("Date", 59)], user=("Date",), blocks=True)
        field = u.apply("DateTime2.GetMonth", (TM,), "Uint8", [split], user=("Date",))
        self.assert_filter(f, lambda _: field, lambda _: u.literal("Uint8", 3))
        for name, result in (("GetHour", 23), ("GetMinute", 59), ("GetSecond", 58)):
            f = fixtures.Fixture()
            u = Calls(f)
            call = u.apply("DateTime2." + name, ("Datetime",), "Uint8", [u.literal("Datetime", 86398)],
                           user=("Datetime",), blocks=True, automap=False)
            self.assert_filter(f, lambda _: call, lambda _: u.literal("Uint8", result))
            flag = next(n for n in f.expressions if n["content_hex"] == fixtures.hx("blocks"))
            flag["content_hex"] = fixtures.hx("unknown")
            with self.assertRaisesRegex(AdapterError, "settings differ"):
                lower(f.raw)

    def test_period_requires_utc_split_and_the_same_resource(self):
        f = fixtures.Fixture()
        u = Calls(f)
        split = u.apply("DateTime2.Split", ("Date",), TM, [u.literal("Date", 0)], user=("Date",), blocks=True)
        start = u.apply("DateTime2.StartOfWeek", (TM,), TM + "?", [split], user=("Date",))
        arg = f.expr("Argument", "boundary", annotation=u.annotation(TM))
        body = u.apply("DateTime2.MakeTzTimestamp", (TM,), "TzTimestamp", [arg], blocks=True)
        handler = f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), body],
                         annotation=u.annotation("TzTimestamp"))
        mapped = f.call("Map", [start, handler], u.annotation("TzTimestamp?"))
        self.assert_filter(f, lambda _: f.call("Exists", [mapped], u.annotation("Bool")),
                           lambda _: u.literal("Bool", "false"))
        next(n for n in f.expressions if n["id"] == body)["children"][1] = split
        with self.assertRaisesRegex(AdapterError, "own resource"):
            lower(f.raw)

    def test_ascii_case_requires_exact_strict_block_descriptor(self):
        for op, expected in (("Lower", "äbc"), ("Upper", "äBC"), ("Title", "äbc")):
            f = fixtures.Fixture()
            u = Calls(f)
            name = "String.AsciiTo" + op
            self.assert_filter(f, lambda _: u.apply(name, ("String",), "String", [u.literal("String", "äBc")],
                                                    blocks=True), lambda _: u.literal("String", expected))
            flag = next(n for n in f.expressions if n["content_hex"] == fixtures.hx("strict"))
            flag["content_hex"] = fixtures.hx("custom")
            with self.assertRaises(AdapterError):
                lower(f.raw)

    def test_validated_utf8_uppercase_and_mixed_byte_concat(self):
        f = fixtures.Fixture(nullable=True)
        u = Calls(f)
        f.scope["1"] = "String", True
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "String"
        f.raw["operators"][1]["type"] = f.raw["operators"][2]["type"] = fixtures.row_type(f.scope)
        def predicate(row):
            payload = f.member(row, "1")
            cast = f.call("SafeCast", [payload, u.desc("Utf8?")], u.annotation("Utf8?"))
            arg = f.expr("Argument", "s", annotation=u.annotation("Utf8"))
            upper = u.apply("Unicode.ToUpper", ("Utf8",), "Utf8", [arg], blocks=True)
            mapper = f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), upper], annotation=u.annotation("Utf8"))
            mapped = f.call("Map", [cast, mapper], u.annotation("Utf8?"))
            ok = f.call("Exists", [mapped], u.annotation("Bool"))
            concatenated = f.call("Concat", [u.literal("Utf8", "store"), payload], u.annotation("String?"))
            return f.call("And", [ok, f.call("Exists", [concatenated], u.annotation("Bool"))], u.annotation("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, u.annotation("Bool"))
        def valid(row):
            value = f.call("SafeCast", [f.member(row, "1"), u.desc("Utf8?")], u.annotation("Utf8?"))
            return f.call("Exists", [value], u.annotation("Bool"))
        from copy import deepcopy
        before = deepcopy(f.raw)
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(valid, u.annotation("Bool"))
        self.assertEqual(fixtures.SolverTest.verdict(self, before, f.raw), "VERIFIED_BOUNDED")
        result = fixtures.solve_pair(before, f.drop_filter())
        self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "function_independent"))
        self.assertIn(None, [row["x"] for row in result.witness["T"]])

    def test_storage_cell_limit_controls_reachability_of_concat_overflow(self):
        f = fixtures.Fixture()
        u = Calls(f)
        f.scope["1"] = "String", False
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "String"
        f.raw["operators"][1]["type"] = f.raw["operators"][2]["type"] = fixtures.row_type(f.scope)
        def predicate(row):
            value = f.member(row, "1")
            def concat(a, b):
                return f.call("Concat", [a, b], u.annotation("String"))
            result = concat(concat(value, u.literal("String", ", ")), value)
            return f.call("==", [result, u.literal("String", "x")], u.annotation("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, u.annotation("Bool"))
        read = f.raw["operators"][2]["fields"]
        for storage, verdict in ((1, "VERIFIED_BOUNDED"), (2, "UNKNOWN")):
            with self.subTest(storage=storage):
                read["storage_type"] = storage
                self.assertEqual(fixtures.SolverTest.verdict(self, f.raw, f.raw), verdict)

    def test_math_automap_contracts_and_signed_zero(self):
        for name, result, argument, expected in (
            ("Abs", "Double", "-3.5", "3.5"), ("Floor", "Double", "-1.5", None),
            ("Trunc", "Double", "-1.5", None), ("Ceil", "Double", "1.5", None),
            ("IsInf", "Bool", "-0.0", "false"), ("IsFinite", "Bool", "-0.0", "true"),
        ):
            f = fixtures.Fixture()
            u = Calls(f)
            def application(_):
                return u.apply("Math." + name, ("Double",), result, [u.literal("Double", argument)])
            with self.subTest(name=name):
                if expected is None:
                    # The proof allows every implementation. Only witness
                    # replay fixes a few rounded outputs to their real values.
                    self.assert_filter(f, application, application)
                else:
                    self.assert_filter(f, application, lambda _: u.literal(result, expected))
                flag = next(n for n in f.expressions if n["content_hex"] == fixtures.hx("strict"))
                flag["content_hex"] = fixtures.hx("unexpected-setting")
                with self.assertRaisesRegex(AdapterError, "settings differ"):
                    lower(f.raw)

    def test_round_precision_is_optional_and_named(self):
        f = fixtures.Fixture()
        u = Calls(f)
        signature = "Callable<(Double{Flags:AutoMap},['Precision':Int32?])->Double>"
        ty = {"kind": 9, "text": f"Type<{signature}>", "flags": 0}
        cached = f.call("CallableType", [u.list(u.atom("1")), u.list(u.desc("Double")),
                        u.list(u.desc("Double"), u.atom(""), u.atom("1")),
                        u.list(u.desc("Int32?"), u.atom("Precision"))], ty)
        fn = f.call("Udf", [u.atom("Math.Round"), f.call("Void", [], fixtures.data_type("Void")),
                           u.desc("Void"), u.atom(""), cached, u.desc("Void"), u.atom(""),
                           u.list(u.list(u.atom("strict")))], {"kind": 12, "text": signature, "flags": 0})
        number = u.literal("Double", "-0.5")
        singleton = {"kind": 2, "text": "Tuple<Double>", "flags": 0}
        positional = f.expr("List", children=[number], annotation=singleton)
        index = u.atom("0")
        argument = f.call("Nth", [positional, index], u.annotation("Double"))
        shift = f.call("Just", [u.literal("Int32", 0)], u.annotation("Int32?"))
        field = u.atom("Precision")
        option_type = {"kind": 3, "text": "Struct<'Precision':Int32?>", "flags": 0,
                       "items": [{"name_hex": fixtures.hx("Precision"), "type": u.annotation("Int32?")}]}
        options = f.call("AsStruct", [u.list(field, shift)], option_type)
        self.assert_filter(f, lambda _: f.call("Apply", [fn, argument], u.annotation("Double")),
                           lambda _: f.call("NamedApply", [fn, positional, options], u.annotation("Double")))
        for node, replacement in ((field, "precision"), (index, "1")):
            target = next(n for n in f.expressions if n["id"] == node)
            saved = target["content_hex"]
            target["content_hex"] = fixtures.hx(replacement)
            with self.assertRaises(AdapterError):
                lower(f.raw)
            target["content_hex"] = saved

    def test_math_nan(self):
        f = fixtures.Fixture()
        u = Calls(f)
        def nan(_):
            return u.apply("Math.IsNaN", ("Double",), "Bool", [u.literal("Double", "-0.0")])
        # A row with x <= 10 distinguishes the deleted filter independently of rounding.
        self.assert_filter(f, nan, lambda _: u.literal("Bool", "false"))
