"""Cross-check the expression grammar used before structural proofs and row evaluation."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import operations as ops
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.expression_types import infer_expression
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Expr, SnapshotError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.snapshot_reader import parse_expression


class OperationTest(unittest.TestCase):
    def test_typed_wire_shapes_and_arity_are_in_sync(self):
        value = {"kind": "literal", "type": "Int64", "value": 7}
        for kind in sorted(ops.TYPED_UNARY | ops.TYPED_BINARY):
            with self.subTest(kind=kind):
                obj = {"kind": kind, "type": "String" if kind == "stable_pickle" else "Int64", "nullable": False}
                if kind in ops.TYPED_BINARY:
                    obj.update(left=value, right=value)
                else:
                    obj.update(arg=value)
                if kind in ops.SOURCE_TYPED:
                    obj.update(source_type="Int64")
                # Syntax only. Overloads have independent type tests.
                expr = parse_expression(obj, "root")
                ops.check_shape(expr, "root")
                self.assertEqual(expr.kind, kind)
                self.assertEqual(expr.source_type, obj.get("source_type"))
                self.assertEqual(len(expr.args), 2 if kind in ops.TYPED_BINARY else 1)

    def test_wrong_arity_rejected_before_visiting_children(self):
        leaf = Expr("column", column="missing")
        for kind, signature in ops.OPERATIONS.items():
            sizes = [signature.maximum + 1]
            if signature.minimum:
                sizes.append(signature.minimum - 1)
            for size in sizes:
                malformed = Expr(kind, args=(leaf,) * size)
                with self.subTest(kind=kind, size=size), self.assertRaisesRegex(SnapshotError, "arguments"):
                    infer_expression(malformed, {}, "root")

    def test_text_calls_are_closed_and_use_the_same_argument_counts(self):
        value = {"kind": "literal", "type": "String", "value": "s"}
        for name, count in ops.TEXT_ARITIES.items():
            raw = dict(kind="text_call", name=name, args=[value] * count, type="String", nullable=False)
            with self.subTest(name=name):
                parsed = parse_expression(raw, "root")
                ops.check_shape(parsed, "root")
                wrong = (parsed.args[0],) * (2 if count == 1 else 1)
                with self.assertRaisesRegex(SnapshotError, "arity"):
                    infer_expression(replace(parsed, args=wrong), {}, "root")
                with self.assertRaisesRegex(SnapshotError, "arity"):
                    parse_expression(dict(raw, args=[]), "root")
        invented = Expr("text_call", (Expr("literal", result_type="String", nullable=False, value="x"),),
                        result_type="Bool", nullable=False, fingerprint="future_operation")
        with self.assertRaisesRegex(SnapshotError, "unknown text operation"):
            infer_expression(invented, {}, "root")

    def test_private_metadata_and_new_kinds_fail_closed(self):
        for bad in (Expr("void", result_type="Int32"), Expr("column", null_safe=True),
                    Expr("unregistered"), Expr("bound", depth=True)):
            with self.subTest(kind=bad.kind), self.assertRaises(SnapshotError):
                infer_expression(bad, {}, "root")
