"""Semantic checks for indivisible composite values and their outer NULL bit."""

import itertools
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, products, smt, types
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.expression_types import infer_expression
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import AggregateTrait, Expr, SnapshotError, ValueType
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.snapshot_reader import parse_expression


def product(dtype, values):
    args = tuple(Expr("literal" if value is not None else "null", value=value, result_type=field.type,
                      nullable=field.nullable)
                 for field, value in zip(products.parse_type(dtype), values, strict=True))
    return Expr("product", args, result_type=dtype, nullable=False)


class ProductTest(unittest.TestCase):
    def setUp(self):
        self.encoder = Encoder(smt.Script())

    def cell(self, dtype, *values):
        expr = product(dtype, values)
        self.assertEqual(infer_expression(expr, {}, "value"), ValueType(dtype, False))
        return self.encoder.evaluate(expr, {})

    def test_equality_and_grouping_against_each_nullable_field(self):
        # A known mismatch dominates an unknown comparison in a different
        # field. Span signed and unsigned boundaries where a wrong radix
        # would give adjacent tuples the same payload.
        for dtype in ("Tuple<Int64?,Uint64?,Bool>", "Struct<'a':Int64?,'b':Uint64?,'c':Bool>"):
            cells = {key: self.cell(dtype, *key)
                     for key in itertools.product((None, -(1 << 63), 0, (1 << 63) - 1),
                                                  (None, 0, (1 << 64) - 1), (False, True))}
            for a, b in itertools.product(cells, repeat=2):
                with self.subTest(dtype=dtype, a=a, b=b):
                    x, y = cells[a], cells[b]
                    sql = self.encoder.equal(x, y)
                    different = any(i is not None and j is not None and i != j for i, j in zip(a, b))
                    unknown = (None in a or None in b) and not different
                    self.assertEqual(sql.is_null, smt.bool_value(unknown))
                    self.assertEqual(self.encoder.is_true(sql), smt.bool_value(not different and not unknown))
                    safe = self.encoder.equal(x, y, null_safe=True)
                    self.assertEqual(safe.is_null, smt.FALSE)
                    self.assertEqual(safe.value, smt.bool_value(a == b))
                    self.assertEqual(self.encoder.same_group(x, y), safe.value)

    def test_padding_is_distinct_from_a_present_collection_of_null_fields(self):
        for dtype in ("Optional<Int32>", "Tuple<Int32?>", "Struct<'a':Int32?>"):
            present, missing = self.cell(dtype, None), self.encoder.null(dtype)
            self.assertEqual(present.is_null, smt.FALSE)
            self.assertEqual(self.encoder.equal(present, present).is_null, smt.TRUE)
            self.assertEqual(self.encoder.equal(present, missing, null_safe=True).value, smt.FALSE)
            self.assertEqual(self.encoder.same_group(present, missing), smt.FALSE)
            self.assertEqual(self.encoder.not_distinct(present, missing), smt.FALSE)

    def test_some_keeps_a_whole_value_even_with_null_fields(self):
        dtype = "Tuple<Int32?,Int32?>"
        first, second = self.cell(dtype, None, 2), self.cell(dtype, 3, None)
        trait = AggregateTrait("x", "some", "y", dtype, True, False, False)
        for ranks, expected in (((smt.ZERO, smt.ONE), first), ((smt.ONE, smt.ZERO), second)):
            self.assertEqual(aggregate.some(trait, (first, second), (smt.TRUE, smt.TRUE), ranks), expected)

    def test_wire_shape_type_and_arity_are_independently_checked(self):
        value = {"kind": "literal", "type": "Int32", "value": 7}
        wire = {"kind": "product", "type": "Tuple<Int32>", "args": [value]}
        expr = parse_expression(wire, "expr")
        self.assertEqual(expr, product("Tuple<Int32>", (7,)))
        self.assertFalse(types.static_in_comparison_compatible(expr.result_type, expr.result_type))
        for bad in (replace(expr, nullable=True), replace(expr, args=()), replace(expr, result_type="Int32"),
                    replace(expr, result_type="Tuple<Int32?>"), replace(expr, result_type="Tuple<Uint32>"),
                    replace(expr, args=expr.args * 2), replace(expr, args=expr.args * (products.MAX_FIELDS + 1)),
                    Expr("literal", result_type=expr.result_type, value=1, nullable=False),
                    Expr("opaque", result_type=expr.result_type, nullable=False, fingerprint="opaque"),
                    Expr("lt", (expr, expr))):
            with self.subTest(expr=bad), self.assertRaises(SnapshotError):
                infer_expression(bad, {}, "expr")
        with self.assertRaises(SnapshotError):
            parse_expression(dict(wire, nullable=False), "expr")
