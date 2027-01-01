"""Bit-exact controls for YQL decimal spellings and native Float/Double folds."""

import unittest

from native_adapter import AdapterError, NativeArchive
from native_adapter.constant_context import proves_constant_context
from native_adapter.scalars import floating_literal
from native_adapter.tests.test_adapter import Fixture, data_type


def plan(dtype, text):
    f = Fixture()
    annotation = data_type(dtype)
    definition = f.lambda_(lambda _: f.call(dtype, [f.expr("Atom", text)], annotation), annotation)
    f.wrap("Map", f.scope | {"2": (dtype, False)},
           {"definitions": [{"expression": definition, "output": "2"}], "need_to_push": False})
    return NativeArchive(f.raw)


class FloatingLiteralTest(unittest.TestCase):
    def test_native_payloads(self):
        # FromBytes(ToBytes(...), Uint32 or Uint64) on the native engine.
        for spelling, single, double in (
            ("-0", "80000000", "8000000000000000"),
            ("+0", "00000000", "0000000000000000"),
            ("0.1", "3dcccccd", "3fb999999999999a"),
            ("16777217", "4b800000", "4170000010000000"),
            ("16777219", "4b800002", "4170000030000000"),
            # Just above halfway. Parsing via Double first gives a tie.
            ("1.00000005960464477539062500000000000001", "3f800000", "3ff0000010000000"),
            ("1.0000000596046449", "3f800001", "3ff0000010000001"),
            ("1.40129846e-45", "00000001", "369ffffffe57d2bc"),
            ("-1e-49", "80000000", "b5c2b50c6ec4f313"),
            ("1.1754944e-38", "00800000", "381000000b3aeeab"),
            ("3.4028235e+38", "7f7fffff", "47efffffe54daff8"),
            ("-3.4028236e38", "ff800000", "c7effffff514a7bc"),
            ("1e400", "7f800000", "7ff0000000000000"),
            ("-1e400", "ff800000", "fff0000000000000"),
            ("Inf", "7f800000", "7ff0000000000000"),
            ("-inf", "ff800000", "fff0000000000000"),
            ("+nAn", "7fc00000", "7ff8000000000000"),
            ("-NaN", "ffc00000", "fff8000000000000"),
        ):
            with self.subTest(spelling=spelling):
                self.assertEqual(floating_literal(spelling, "Float"), {"bits": single})
                self.assertEqual(floating_literal(spelling, "Double"), {"bits": double})

    def test_spellings_outside_the_contract(self):
        for text in ("", " ", " 1", "1\n", ".", "1E-", "1_0", "0x1p0", "NaN(1)", "Infinity", "ınf", "0" * 2049):
            for dtype in ("Float", "Double"):
                with self.subTest(text=text, dtype=dtype), self.assertRaises(AdapterError):
                    floating_literal(text, dtype)

    def test_closed_fold_requires_identical_bits_at_the_declared_width(self):
        for dtype in ("Float", "Double"):
            with self.subTest(dtype=dtype):
                self.assertTrue(proves_constant_context(plan(dtype, "1e400"), plan(dtype, "inf")))
                self.assertTrue(proves_constant_context(plan(dtype, "NaN"), plan(dtype, "+nan")))
                self.assertFalse(proves_constant_context(plan(dtype, "-NaN"), plan(dtype, "nan")))
                self.assertFalse(proves_constant_context(plan(dtype, "-0"), plan(dtype, "0")))
                self.assertEqual(proves_constant_context(plan(dtype, "16777216"), plan(dtype, "16777217")),
                                 dtype == "Float")
        self.assertFalse(proves_constant_context(plan("Float", "1"), plan("Double", "1")))
