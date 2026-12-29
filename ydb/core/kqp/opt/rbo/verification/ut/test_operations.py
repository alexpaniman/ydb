"""Cross-check the expression grammar used before structural proofs and row evaluation."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import effects, operations as ops
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.expression_types import TYPE_HANDLERS, infer_expression
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Expr, SnapshotError, SortOrder, WindowFrame
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import VALUE_HANDLERS
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.snapshot_reader import parse_expression


class OperationTest(unittest.TestCase):
    def test_effects_cover_every_expression_and_named_text_call(self):
        self.assertEqual(effects.EFFECTS.keys(), ops.OPERATIONS.keys())
        self.assertEqual(effects.TEXT_EFFECTS.keys(), ops.TEXT_ARITIES.keys())
        for store in (effects.EFFECTS, effects.TEXT_EFFECTS):
            with self.assertRaises(TypeError):
                store["extra"] = store[next(iter(store))]
        for kind in ops.WINDOW_KINDS:
            facts = effects.EFFECTS[kind]
            self.assertIs(facts.repeatability, effects.Repeatability.WINDOW)
            self.assertFalse(facts.structural)
            self.assertFalse(effects.total_probe_expression(Expr(kind)))
        with self.assertRaises(ValueError):
            effects.Effects(effects.Nulls.NEVER, failure=effects.Failure.SIZE, probe=effects.Probe.ALWAYS)

    def test_totality_does_not_follow_from_result_nullability_or_structural_equality(self):
        a = Expr("column", column="a")
        # A zero divisor may return NULL without raising. A required Concat
        # may overflow its byte budget even when both inputs are required.
        divide = Expr("div", (a, a), result_type="Int32", nullable=True)
        concat = Expr("text_call", (a, a), result_type="Utf8", nullable=False, fingerprint="Concat")
        self.assertTrue(effects.total_probe_expression(divide))
        self.assertFalse(effects.total_probe_expression(concat))
        self.assertTrue(effects.preserve_demand(concat))
        decimal = replace(divide, result_type="Decimal(7,2)")
        self.assertFalse(effects.total_probe_expression(decimal))
        self.assertTrue(effects.total_probe_expression(decimal, decimal_arithmetic=True))
        self.assertTrue(effects.preserve_demand(Expr("stable_pickle", source_type="String")))
        self.assertFalse(effects.preserve_demand(Expr("stable_pickle", source_type="Int32")))

    def test_probe_reuse_checks_both_branches_and_fails_closed(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import NATIVE_UDF_FINGERPRINT_PREFIX

        a = Expr("column", column="a")
        udf = Expr("opaque", (a,), fingerprint=NATIVE_UDF_FINGERPRINT_PREFIX + "f")
        self.assertFalse(effects.total_probe_expression(udf))
        self.assertTrue(effects.total_probe_expression(udf, native_udfs=True))
        for child in (Expr("unknown"), replace(udf, fingerprint="other"), Expr("text_call", fingerprint="F")):
            for args in ((a, child, a), (a, a, child)):
                self.assertFalse(effects.total_probe_expression(Expr("if", args), native_udfs=True))
                self.assertFalse(effects.total_probe_expression(replace(udf, args=(child,)), native_udfs=True))

    def test_every_operation_has_one_type_and_value_rule(self):
        self.assertEqual(set(TYPE_HANDLERS), set(ops.OPERATIONS))
        self.assertEqual(set(VALUE_HANDLERS), set(ops.OPERATIONS))
        covered = {}
        for kind, signature in ops.OPERATIONS.items():
            pair = TYPE_HANDLERS[kind], VALUE_HANDLERS[kind]
            self.assertEqual(covered.setdefault(signature.rule, pair), pair)
        self.assertEqual(set(covered), set(ops.Rule))
        for handlers in (TYPE_HANDLERS, VALUE_HANDLERS):
            with self.assertRaises(TypeError):
                handlers["future"] = handlers["column"]

    def test_registration_rejects_missing_or_noncallable_rules(self):
        for handlers in ({}, dict.fromkeys(ops.Rule, None), {**dict.fromkeys(ops.Rule, int), "future": str}):
            with self.assertRaisesRegex(ValueError, "one handler"):
                ops.bind_handlers(handlers)

    def test_invalid_children_fail_before_passive_double_checks_or_overload_resolution(self):
        for mode in (False, True):
            for bad in (None, Expr([])):
                with self.subTest(mode=mode, child=bad), self.assertRaisesRegex(SnapshotError, "named operation"):
                    infer_expression(Expr("not", (bad,)), {}, "root", binary64_mode=mode)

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

    def test_window_shape_checked_on_typed_input_before_name_resolution(self):
        order = SortOrder("key", True, False)
        frame = Expr(
            "window_frame_count", result_type="Uint64", nullable=False, window_input="x", window_name="w",
            partition_by=(), execution_order=0, order_by=(order,), window_frame=WindowFrame("rows", -1, 0),
        )
        ops.check_shape(frame, "root")
        for changes, error in (
            ({"window_name": 1}, "non-empty string"),
            ({"execution_order": False}, "non-negative integer"),
            ({"execution_order": -1}, "non-negative integer"),
            ({"partition_by": ("p", "p")}, "duplicate name"),
            ({"partition_by": "key"}, "tuple of partition columns"),
            ({"order_by": (replace(order, ascending=1),)}, "expected a Boolean"),
            ({"order_by": ()}, "valid frame and ORDER BY"),
            ({"window_frame": WindowFrame("rows", 2, 1)}, "valid frame"),
            ({"kind": "window_count"}, "cannot carry an ordered frame"),
        ):
            with self.subTest(changes=changes), self.assertRaisesRegex(SnapshotError, error):
                infer_expression(replace(frame, **changes), {}, "root")
