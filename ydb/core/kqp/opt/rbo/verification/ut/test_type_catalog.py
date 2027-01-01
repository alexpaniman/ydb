"""Cross-check the type inventory against all three ways to create an SMT input."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal, smt, types, witness
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import SolverError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import ValueType
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value, input_payload


class TypeCatalogTest(unittest.TestCase):
    def test_exact_identities_and_admission(self):
        # Independent inventory. Adding a name forces a review of its
        # storage, external parameter, and SMT payload contracts.
        groups = {
            types.ScalarKind.BOOLEAN: {"Bool"},
            types.ScalarKind.INTEGER: {f"{p}{w}" for p in ("Int", "Uint") for w in (8, 16, 32, 64)},
            types.ScalarKind.TEMPORAL: {"Date", "Datetime", "Timestamp", "Interval",
                                        "Date32", "Datetime64", "Timestamp64", "Interval64"},
            types.ScalarKind.TEXT: {"String", "Utf8"},
            types.ScalarKind.OPAQUE: {"DyNumber", "JsonDocument"},
            types.ScalarKind.FLOAT: {"Float"},
            types.ScalarKind.DOUBLE: {"Double"},
            types.ScalarKind.ZONED_TIME: {"TzTimestamp"},
        }
        self.assertEqual(types.FIXED_SCALAR_TYPES, set().union(*groups.values()))
        groups[types.ScalarKind.DECIMAL] = {f"Decimal({p},{s})" for p in range(1, 36) for s in range(p + 1)}
        groups[types.ScalarKind.UNIT] = {"Void"}
        derived = {"Tuple<Uint64,Int8?>", "Struct<'v':Bool?>", "Optional<Bool>"}
        groups[types.ScalarKind.PRODUCT] = derived
        self.assertEqual(set(groups), set(types.ScalarKind))
        for kind, names in groups.items():
            for dtype in names:
                with self.subTest(dtype=dtype):
                    self.assertIs(types.scalar_kind(dtype), kind)
                    self.assertEqual(types.is_scalar_type(dtype), dtype != "Void")
                    sort = smt.BOOL if dtype in {"Bool", "Void"} else smt.INT
                    self.assertEqual(types.smt_sort(dtype), sort)
                    self.assertEqual(Encoder(smt.Script()).null(dtype).value.sort, sort)
                    if dtype in {"Void", "TzTimestamp"} | derived:
                        with self.assertRaises(smt.SmtError):
                            input_payload(smt.Script(), "value", dtype)
                    else:
                        self.assertEqual(input_payload(smt.Script(), "value", dtype).sort, sort)
                    encoder = Encoder(smt.Script())
                    parameter = {"$p": ValueType(dtype, True)}
                    if dtype in {"Double", "Float", "DyNumber", "JsonDocument", "Void", "TzTimestamp"} | derived:
                        with self.assertRaises(smt.SmtError):
                            encoder.register_parameters(parameter)
                    else:
                        encoder.register_parameters(parameter)
                        self.assertEqual(encoder.parameters["$p"].value.sort, sort)

    def test_nearby_names_never_alias_a_type(self):
        for name in ("", "Int", "uint32", "Int08", "Int128", "UInt8", "Uint-8", "int16", "Date64", "Optional<Bool?>",
                     "Optional<Bool,Bool>", "Tuple<>", "Tuple<Int32??>", "Tuple<Int32, Uint64>",
                     "Tuple<Double>", "Struct<'x':Int32,'x':Int32>", "Struct<'v':Tuple<Bool>>",
                     "Decimal", "Decimal(0,0)", "Decimal(2,3)", "Decimal(36,1)", "Decimal(2,01)", "Decimal(2, 1)"):
            with self.subTest(name=name):
                self.assertFalse(types.is_scalar_type(name))
                self.assertFalse(types.supports_parameter(name))
                self.assertFalse(types.is_ordered_type(name))
                self.assertIsNone(types.integer_bounds(name))
                self.assertIsNone(decimal.parse_type(name))
                with self.assertRaises(ValueError):
                    types.smt_sort(name)

    def test_nullable_values_cannot_carry_mistyped_payloads_or_bounds(self):
        value = Value("Int64", smt.FALSE, smt.ZERO)
        for changes in ({"is_null": smt.ONE}, {"value": smt.FALSE}, {"type": "Bool"},
                        {"max_text_bytes": 1}, {"decimal_finite_abs_bound": 2},
                        {"type": "String", "max_text_bytes": -1},
                        {"type": "Decimal(7,2)", "decimal_finite_abs_bound": True}):
            with self.subTest(changes=changes), self.assertRaises(smt.SmtError):
                replace(value, **changes)

    def test_ordinary_comparison_and_integer_promotion_have_different_domains(self):
        for left in types.INTEGER_TYPES:
            for right in types.INTEGER_TYPES:
                with self.subTest(left=left, right=right):
                    self.assertTrue(types.ordinary_integer_comparison_compatible(left, right))
                    low, high = types.integer_bounds(types.integer_arithmetic_type(left, right))
                    both_fit = all(low <= a and b <= high for a, b in map(types.integer_bounds, (left, right)))
                    self.assertEqual(types.integer_comparison_compatible(left, right), both_fit)

    def test_numeric_input_codes_agree_with_the_symbolic_domain(self):
        bounds = {name: types.integer_bounds(name) for name in types.INTEGER_TYPES}
        bounds.update(types.DATE_TIME_BOUNDS)
        for name, (low, high) in bounds.items():
            for value in (low - 1, low, high - 1, high):
                with self.subTest(dtype=name, value=value):
                    self.assertEqual(types.valid_numeric_payload(name, value), low <= value < high)
        for name, dtype in decimal.TYPES.items():
            limit = 10**dtype.precision
            for value in (-decimal.INF, -limit, 1 - limit, limit - 1, limit, decimal.INF,
                          decimal.NAN, decimal.NAN + 1):
                with self.subTest(dtype=name, value=value):
                    symbolic = decimal.domain(smt.int_value(value), name)
                    self.assertEqual(symbolic, smt.bool_value(types.valid_numeric_payload(name, value)))

    def test_reject_out_of_domain_payloads_before_reporting_a_witness(self):
        for dtype, invalid in (("Uint8", -1), ("Int8", 128), ("Date", types.MAX_DATE),
                               ("Decimal(7,2)", 10**7), ("Int64", True), ("JsonDocument", 7)):
            param = Value(dtype, smt.FALSE, smt.symbol("v", smt.INT))
            with self.subTest(dtype=dtype), self.assertRaises(SolverError):
                witness.decode_parameters({"p": param}, {"v": invalid}, {})
            # SQL NULL hides its payload, so even an opaque slot can be decoded.
            null = replace(param, is_null=smt.TRUE)
            self.assertEqual(witness.decode_parameters({"p": null}, {}, {}), {"p": None})
