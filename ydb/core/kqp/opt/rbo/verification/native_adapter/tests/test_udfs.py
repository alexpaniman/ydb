"""Normalized applications seen in TPC-H Q4/Q7 and TPC-DS Q5/Q17."""

from datetime import date
import unittest

from native_adapter import AdapterError, lower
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

    def apply(self, name, args, result, values, *, user=(), blocks=False, automap=True):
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
        argtypes = ",".join((args[0] + ("{Flags:AutoMap}" if automap else ""), *args[1:]))
        signature = f"Callable<({argtypes})->{result}>"
        cached = described("CallableType", signature, [self.list(), self.list(self.desc(result)), *params])
        flags = [self.list(self.atom(v)) for v in (("blocks", "strict") if blocks else ("strict",))]
        fn = f.call("Udf", [self.atom(name), f.call("Void", [], fixtures.data_type("Void")), usertype, self.atom(""),
                            cached, self.desc("Void"), self.atom(""), self.list(*flags)],
                    {"kind": 12, "text": signature, "flags": 0})
        return f.call("Apply", [fn, *values], self.annotation(result))

    def literal(self, name, value):
        return self.f.call(name, [self.atom(str(value))], self.annotation(name))


@unittest.skipUnless(fixtures.SOLVER, "set RBO_Z3")
class UdfTest(unittest.TestCase):
    def assert_filter(self, f, expression, expected, *, mutation_status="COUNTEREXAMPLE"):
        before = fixtures.Fixture().raw
        def predicate(row):
            a, b = expression(row), expected(row)
            exact = f.call("IsNotDistinctFrom", [a, b], fixtures.data_type("Bool"))
            original = f.call(">", [f.member(row, "1"), f.literal(10)], fixtures.data_type("Bool"))
            return f.call("And", [original, exact], fixtures.data_type("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, fixtures.data_type("Bool"))
        self.assertEqual(fixtures.SolverTest.verdict(self, before, f.raw), "VERIFIED_BOUNDED")
        self.assertEqual(fixtures.SolverTest.verdict(self, f.drop_filter(), f.raw), mutation_status)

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

    def test_shared_hash_and_unreplayed_abstract_mismatch(self):
        f = fixtures.Fixture()
        u = Calls(f)
        def digest(value):
            return u.apply("Digest.IntHash64", ("Uint64",), "Uint64", [u.literal("Uint64", value)])
        self.assert_filter(f, lambda _: digest(7), lambda _: digest(7), mutation_status="UNKNOWN")
        before = fixtures.Fixture().raw
        def changed(row):
            equality = f.call("==", [digest(7), digest(8)], u.annotation("Bool"))
            guard = f.call(">", [f.member(row, "1"), f.literal(10)], u.annotation("Bool"))
            return f.call("And", [guard, equality], u.annotation("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(changed, u.annotation("Bool"))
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
        self.assertEqual(fixtures.SolverTest.verdict(self, before, f.drop_filter()), "UNKNOWN")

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

    def test_math_nan(self):
        f = fixtures.Fixture()
        u = Calls(f)
        def nan(_):
            return u.apply("Math.IsNaN", ("Double",), "Bool", [u.literal("Double", "-0.0")])
        self.assert_filter(f, nan, lambda _: u.literal("Bool", "false"), mutation_status="UNKNOWN")
