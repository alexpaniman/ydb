"""Semantic controls for tuple and ColumnShard predicate lowering."""

from decimal import Decimal
import unittest

from native_adapter import AdapterError
from native_adapter.lower import Lowerer
from native_adapter.scalars import DEFAULT_SCALAR_HANDLERS, Scalar, numeric_cast
from native_adapter.storage import olap_filter, storage_predicate, storage_range
from . import test_adapter as fixtures
from .test_adapter import Fixture, data_type, hx
from .test_udfs import Calls


def _pair(f, children, types):
    return f.expr("List", children=children, annotation={"kind": 2, "text": f"Tuple<{types}>", "flags": 0})


def _storage_filter(f, condition):
    row = f.expr("Argument", "flow")
    body = f.call("KqpOlapFilter", [row, condition], None)
    process = f.expr("Lambda", children=[f.expr("Arguments", children=[row]), body])
    read = f.raw["operators"][2]
    next(r for r in read["expressions"] if r["role"] == "olap_filter")["root"] = process
    return olap_filter(Lowerer(f.raw), read, f.scope)


class PredicateTest(unittest.TestCase):
    @unittest.skipUnless(fixtures.SOLVER, "set RBO_Z3")
    def test_comparison_at_a_missing_field(self):
        def query(op, first, fallback):
            f = Fixture()

            def condition(_):
                literal = f.call("Bool", [f.expr("Atom", str(fallback).lower())], data_type("Bool"))
                if op is None:
                    return literal
                missing = f.call("Null", [], {"kind": 19, "text": "Null", "flags": 0})
                args = ([missing, f.literal(2)], "Null,Int32") if first else ([f.literal(2), missing], "Int32,Null")
                left = _pair(f, *args)
                right = _pair(f, [f.literal(1), f.literal(1)], "Int32,Int32")
                result = f.call(op, [left, right], data_type("Bool", True))
                return f.call("Coalesce", [result, literal], data_type("Bool"))
            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, data_type("Bool"))
            return f.raw

        # A leading NULL blocks the ordering comparison. A definite
        # inequality elsewhere still settles equality in either position.
        for op, first, expected in ((">", True, None), (">=", False, True), ("<", False, False),
                                    ("==", True, False), ("!=", True, True)):
            for fallback in (False, True):
                with self.subTest(op=op, first=first, fallback=fallback):
                    actual = query(op, first, fallback)
                    reference = query(None, first, fallback if expected is None else expected)
                    self.assertEqual(fixtures.solve_pair(actual, reference).status, "VERIFIED_BOUNDED")

    def test_tuple_types_and_width_are_checked_before_comparison(self):
        f = Fixture()
        left = _pair(f, [f.literal(1)], "Int32")
        right = _pair(f, [f.literal(1), f.literal(2)], "Int32,Int32")
        test = f.call(">", [left, right], data_type("Bool"))
        with self.assertRaisesRegex(AdapterError, "tuple widths"):
            Lowerer(f.raw).scalar(test, None, {})
        f.expressions[int(left[1:])]["type"]["text"] = "Tuple<Uint32>"
        with self.assertRaisesRegex(AdapterError, "tuple annotation"):
            Lowerer(f.raw).scalar(test, None, {})

    def test_conditional_and_not_require_checked_boolean_types(self):
        f = Fixture(nullable=True)
        u = Calls(f)
        value = u.list(u.atom("+"), u.atom("1"), f.literal(2), f.descriptor("Int32", True))
        compare = u.list(u.atom("lt"), value, f.literal(3), f.descriptor("Bool", True))
        required = u.list(u.atom("??"), compare, u.literal("Bool", "false"), f.descriptor("Bool"))
        present = u.list(u.atom("exists"), u.atom("1"))
        choose = u.list(u.atom("if"), present, required, u.literal("Bool", "true"), f.descriptor("Bool"))
        test = f.call("KqpOlapNot", [choose], None)
        result = _storage_filter(f, test)
        self.assertEqual(result["kind"], "not")
        self.assertEqual(result["arg"]["then"]["optional"]["left"]["kind"], "add")
        with self.assertRaisesRegex(AdapterError, "required Boolean"):
            _storage_filter(f, f.call("KqpOlapNot", [compare], None))
        with self.assertRaisesRegex(AdapterError, "descriptor disagrees"):
            _storage_filter(f, u.list(u.atom("lt"), value, f.literal(3), f.descriptor("Bool")))
        with self.assertRaisesRegex(AdapterError, "unsupported OLAP binary"):
            _storage_filter(f, u.list(u.atom("unknown"), value, f.literal(3), f.descriptor("Bool", True)))

    def test_named_ascii_call_checks_both_arguments_and_empty_options(self):
        f = Fixture()
        u = Calls(f)
        missing = f.call("Nothing", [u.desc("String?")], u.annotation("String?"))
        args = [missing, u.literal("String", "UI")]
        direct = u.apply("String._yql_AsciiEqualsIgnoreCase", ("String?", "String"), "Bool", args,
                         blocks=True, automap=False)
        udf = f.expressions[int(direct[1:])]["children"][0]
        fields = f.call("AsStruct", [], {"kind": 3, "text": "Struct<>", "flags": 0, "items": []})
        positional = _pair(f, args, "String?,String")
        call = f.call("NamedApply", [udf, positional, fields], data_type("Bool"))
        self.assertEqual(Lowerer(f.raw).scalar(call, None, {}).expression["name"], "EqualsIgnoreCase")
        f.expressions[int(fields[1:])]["children"].append(u.atom("unexpected"))
        with self.assertRaisesRegex(AdapterError, "AsStruct"):
            Lowerer(f.raw).scalar(call, None, {})

    def test_storage_double_and_integer_promotions_follow_kernel_descriptors(self):
        f = Fixture(nullable=True)
        u = Calls(f)
        f.scope["1"] = ("Double", True)
        comparison = u.list(u.atom("lt"), u.atom("1"), f.literal(5), f.descriptor("Bool", True))
        result = _storage_filter(f, comparison)
        self.assertEqual(result["left"], {"kind": "column", "column": "1"})
        self.assertEqual(result["right"]["kind"], "cast_double")
        self.assertEqual(result["right"]["source_type"], "Int32")

        f.scope["1"] = ("Int64", True)
        for kind in ("Int64", "Int32"):
            value = u.list(u.atom("%"), u.atom("1"), f.literal(4), f.descriptor(kind, True))
            comparison = u.list(u.atom("lt"), value, f.literal(5), f.descriptor("Bool", True))
            if kind == "Int32":
                with self.assertRaisesRegex(AdapterError, "descriptor disagrees"):
                    _storage_filter(f, comparison)
            else:
                result = _storage_filter(f, comparison)["left"]
                self.assertEqual((result["kind"], result["type"], result["nullable"]), ("rem", "Int64", True))

    def test_promoted_kernel_and_direct_comparison_agree(self):
        f = Fixture(nullable=True)
        u = Calls(f)
        f.scope["1"] = ("Double", True)
        column = (u.atom("1"), {"kind": "column", "column": "1"})
        zero = (f.literal(0), {"kind": "literal", "type": "Int32", "value": 0})
        for left, right in ((column, zero), (zero, column)):
            test = u.list(u.atom("gt"), left[0], right[0], f.descriptor("Bool", True))
            predicate = {"kind": "gt", "left": left[1], "right": right[1]}
            self.assertEqual(_storage_filter(f, test), storage_predicate(predicate, f.scope))
            invalid = {**predicate, "extra": 7}
            self.assertEqual(storage_predicate(invalid, f.scope), invalid)
        for op, kind in (("minus", "negate_double"), ("abs", "abs_double")):
            value = u.list(u.atom(op), u.atom("1"))
            test = u.list(u.atom("gt"), value, f.literal(0), f.descriptor("Bool", True))
            self.assertEqual(_storage_filter(f, test)["left"]["kind"], kind)

    def test_mixed_sign_kernel_comparison_and_remainder_have_different_promotions(self):
        f = Fixture(nullable=True)
        u = Calls(f)
        f.scope["1"] = ("Uint64", True)
        value = u.list(u.atom("minus"), u.atom("1"))
        test = u.list(u.atom("gt"), value, f.literal(-1), f.descriptor("Bool", True))
        result = _storage_filter(f, test)
        self.assertEqual((result["left"]["type"], result["right"]["type"]), ("Uint64", "Int32"))
        f.scope["1"] = ("Int64", True)
        rhs = u.literal("Uint32", 2)
        value = u.list(u.atom("%"), u.atom("1"), rhs, f.descriptor("Int64", True))
        test = u.list(u.atom("eq"), value, f.literal(0), f.descriptor("Bool", True))
        self.assertEqual(_storage_filter(f, test)["left"]["right"], {"kind": "literal", "type": "Int64", "value": 2})

    def test_date_offset_initializer_is_only_mandatory_in_a_direct_kernel(self):
        f = Fixture(nullable=True)
        f.raw["language_version"] = 202603
        f.scope["1"] = "Date", True
        u = Calls(f)
        members = [u.list(u.atom(name), f.descriptor(*slot)) for name, slot in f.scope.items()]
        struct = f.call("StructType", members, {"kind": 9, "text": "Type<Struct>", "flags": 0})
        source = f.call("KqpOlapApplyColumnArg", [struct, u.atom("1")], None)
        left = f.expr("Argument", "ts")
        right = u.parsed_date(u.literal("String", "%Y-%m-%d %z"),
                              u.literal("String", "2023-10-20 +0000"), if_present=True)
        comparison = f.call("==", [left, right], None)
        body = f.call("Coalesce", [comparison, u.literal("Bool", "false")], None)
        handler = f.expr("Lambda", children=[f.expr("Arguments", children=[left]), body])
        kernel = f.call("KqpOlapApply", [handler, u.list(source), u.atom("")], None)
        self.assertEqual(_storage_filter(f, kernel), {"kind": "filter_init_error"})
        with self.assertRaisesRegex(AdapterError, "single unconditional"):
            _storage_filter(f, f.call("KqpOlapNot", [kernel], None))

    def test_optional_kernel_boolean_is_consumed_by_coalesce(self):
        f = Fixture(nullable=True)
        u = Calls(f)
        members = [u.list(u.atom(name), f.descriptor(*slot)) for name, slot in f.scope.items()]
        struct = f.call("StructType", members, {"kind": 9, "text": "Type<Struct>", "flags": 0})
        source = f.call("KqpOlapApplyColumnArg", [struct, u.atom("1")], None)
        left = f.expr("Argument", "left")
        args = f.expr("Arguments", children=[left])
        truth = f.call(">", [left, f.literal(0)], None)
        body = f.call("Xor", [truth, u.literal("Bool", "true")], None)
        handler = f.expr("Lambda", children=[args, body])
        kernel = f.call("KqpOlapApply", [handler, u.list(source), u.atom("")], None)
        condition = u.list(u.atom("??"), kernel, u.literal("Bool", "false"), f.descriptor("Bool"))
        result = _storage_filter(f, condition)
        self.assertEqual(result["optional"]["kind"], "not")
        self.assertFalse(result["missing"]["value"])
        with self.assertRaisesRegex(AdapterError, "required Boolean"):
            _storage_filter(f, f.call("KqpOlapNot", [kernel], None))

    def test_kernel_if_present_binds_the_input_slot_and_checks_present_annotations(self):
        f = Fixture()
        u = Calls(f)
        source = f.expr("Argument", "source")
        item = f.expr("Argument", "item")
        args = f.expr("Arguments", children=[item])
        other = u.literal("Double", 0)
        comparison = f.call("AggrNotEquals", [item, other], None)
        handler = f.expr("Lambda", children=[args, comparison])
        test = f.call("IfPresent", [source, handler, u.literal("Bool", "true")], None)
        bindings = {source: Scalar({"kind": "column", "column": "x"}, "Double", True)}
        result = Lowerer(f.raw).scalar(test, None, {}, column_arguments=bindings)
        self.assertTrue(result.expression["present"]["arg"]["null_safe"])
        with self.assertRaisesRegex(AdapterError, "identical operand"):
            wrong = {source: Scalar({"kind": "column", "column": "x"}, "Int64", True)}
            Lowerer(f.raw).scalar(test, None, {}, column_arguments=wrong)
        f.expressions[int(item[1:])]["type"] = data_type("Double", True)
        with self.assertRaisesRegex(AdapterError, "handler argument"):
            Lowerer(f.raw).scalar(test, None, {}, column_arguments=bindings)

    def test_kernel_unicode_arguments_still_match_the_udf_signature(self):
        f = Fixture()
        u = Calls(f)
        arg = f.expr("Argument", "column")
        app = u.apply("Unicode.GetLength", ("Utf8",), "Uint64", [arg], blocks=True)
        f.expressions[int(app[1:])]["type"] = None

        def evaluate(kind):
            value = Scalar({"kind": "column", "column": "x"}, kind, False)
            return Lowerer(f.raw).scalar(app, None, {}, column_arguments={arg: value})

        self.assertEqual(evaluate("Utf8").signature, ("Uint64", False))
        with self.assertRaisesRegex(AdapterError, "kernel argument differs"):
            evaluate("String")
        with self.assertRaisesRegex(AdapterError, "untyped Apply"):
            Lowerer(f.raw).scalar(app, None, {})
        f.expressions[int(app[1:])]["type"] = data_type("Int64")
        with self.assertRaisesRegex(AdapterError, "expected Uint64"):
            evaluate("Utf8")

    def test_single_precision_arithmetic_keeps_its_own_identity(self):
        f = Fixture(nullable=True)
        u = Calls(f)
        row = f.expr("Argument", "row", annotation=fixtures.struct_type(f.scope))

        def make(kind, op, text):
            value = f.call(op, [f.member(row, "1"), u.literal(kind, text)], data_type(kind, True))
            return f.call("<", [value, u.literal("Double", "1.")], data_type("Bool", True))
        single = make("Float", "-", "2.")
        wide = make("Double", "-", "2.")
        inexact = make("Float", "-", "0.1")
        zero = make("Float", "/", "-0.")
        abstract = [make("Float", "+", x) for x in ("-0.", str(Decimal.from_float(2.0 ** -127)))]
        reader = Lowerer(f.raw)
        narrow = reader.scalar(single, row, f.scope).expression["left"]
        self.assertEqual(narrow["kind"], "if")
        self.assertIn("Float.sub(Int32,Float)", narrow["then"]["else"]["fingerprint"])
        self.assertEqual(narrow["then"]["then"]["value"], {"bits": "c0000000"})
        for expr in abstract:
            self.assertEqual(reader.scalar(expr, row, f.scope).expression["left"]["then"]["kind"], "opaque")
        self.assertEqual(reader.scalar(wide, row, f.scope).expression["left"]["kind"], "sub")
        rounded = reader.scalar(inexact, row, f.scope).expression["left"]["then"]
        self.assertEqual(rounded["then"]["value"], {"bits": "bdcccccd"})
        self.assertEqual(rounded["else"]["args"][1]["value"], {"bits": "3dcccccd"})
        with self.assertRaisesRegex(AdapterError, "nonzero"):
            reader.scalar(zero, row, f.scope)

    @unittest.skipUnless(fixtures.SOLVER, "set RBO_Z3")
    def test_zero_distinguishes_single_precision_addition_and_subtraction(self):
        def query(op, reverse=False):
            f = Fixture(nullable=True)
            u = Calls(f)

            def condition(row):
                args = [f.member(row, "1"), u.literal("Float", "2.")]
                value = f.call(op, args[::-1] if reverse else args, data_type("Float", True))
                return f.call(">=", [value, u.literal("Double", "1.")], data_type("Bool", True))
            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, data_type("Bool", True))
            return f.raw
        for comparison in (query("+"), query("-", reverse=True)):
            result = fixtures.solve_pair(query("-"), comparison)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertTrue(any(row["x"] == 0 for row in result.witness["T"]))

    def test_direct_time_comparisons_scale_both_inputs(self):
        columns = {"days": ("Date32", True), "seconds": ("Datetime", False)}
        left = {"kind": "column", "column": "days"}
        right = {"kind": "column", "column": "seconds"}
        predicate = {"kind": "gte", "left": left, "right": right}
        comparison = storage_predicate(predicate, columns)
        self.assertEqual(comparison["kind"], "gte")
        for side, arg in (("left", left), ("right", right)):
            self.assertEqual(comparison[side], {"kind": "to_timestamp64", "arg": arg,
                                                "type": "Timestamp64", "nullable": side == "left"})
        # Leave unsupported forms for ordinary IR validation. Do not lose
        # an unknown flag or reinterpret a duration as an instant.
        for invalid in ({**predicate, "extra": True}, {**predicate, "left": {**left, "extra": True}},
                        {**predicate, "right": {"kind": "literal", "type": "Interval64", "value": 0}}):
            self.assertEqual(storage_predicate(invalid, columns), invalid)

    def test_temporal_literals_and_checked_narrowing(self):
        text = Scalar({"kind": "literal", "type": "String", "value": "1969-12-31"}, "String", False)
        day = numeric_cast("SafeCast", text, ("Date32", True))
        self.assertEqual(day.guaranteed_value["value"], -1)
        for name in ("Date", "Datetime", "Datetime64"):
            self.assertEqual(numeric_cast("SafeCast", text, (name, True)).expression, {"kind": "null", "type": name})
        value = Scalar(day.guaranteed_value, "Date32", False)
        with self.assertRaisesRegex(AdapterError, "optional output"):
            numeric_cast("SafeCast", value, ("Timestamp", False))
        with self.assertRaisesRegex(AdapterError, "unsupported temporal conversion"):
            numeric_cast("Convert", value, ("Timestamp", True))

    def test_constant_interval_difference_matches_folded_storage_comparison(self):
        def literal(kind, raw):
            return Scalar({"kind": "literal", "type": kind, "value": raw}, kind, False)

        day = 86_400_000_000
        sub = DEFAULT_SCALAR_HANDLERS["-"]
        difference = sub("-", [literal("Interval", 100 * day), literal("Interval", 20 * day)])
        self.assertEqual(difference.guaranteed_value, literal("Interval", 80 * day).expression)
        field = Scalar({"kind": "column", "column": "duration"}, "Interval64", True)
        predicate = DEFAULT_SCALAR_HANDLERS[">="]
        folded = DEFAULT_SCALAR_HANDLERS["Just"]("Just", [literal("Interval", 80 * day)])
        self.assertEqual(predicate(">=", [field, difference]), predicate(">=", [field, folded]))
        partial = sub("-", [literal("Date32", 0), literal("Interval64", 1)])
        self.assertEqual(partial.expression["kind"], "sub")
        overflow = sub("-", [literal("Date", 0), literal("Interval64", day)])
        self.assertEqual(overflow.expression, {"kind": "null", "type": "Date"})

    def test_time_range_rejects_an_implicit_unit_change(self):
        f = Fixture()
        u = Calls(f)
        read = f.raw["operators"][2]
        read["fields"].update(storage_type=2, has_range_info=True, range_used_prefix_len=1,
                              range_key_columns_hex=[hx("k")], range_point_prefix_len=0, range_expected_max_ranges=1,
                              range_main_table_hex=hx("T"), range_point_prefixes=[])
        table = f.raw["catalog"]["tables"][0]
        table["primary_key"] = ["k"]
        table["columns"][0]["type"] = "Timestamp"
        scan = {"columns": [{"source": "k", "output": "0"}]}
        for slot in ("Timestamp", "Datetime"):
            term = f.call("RangeFor", [u.atom(">="), u.literal(slot, "3000001"), u.desc("Timestamp")], None)
            cap = f.call("Uint64", [u.atom("10000")], None)
            root = f.call("RangeFinalize", [f.call("RangeMultiply", [cap, term], None)], None)
            next(r for r in read["expressions"] if r["role"] == "ranges")["root"] = root
            if slot == "Timestamp":
                result = storage_range(Lowerer(f.raw), read, scan, table).predicate
                self.assertEqual(result["right"], {"kind": "literal", "type": "Timestamp", "value": 3000001})
            else:
                with self.assertRaisesRegex(AdapterError, "literal of the key type"):
                    storage_range(Lowerer(f.raw), read, scan, table)
