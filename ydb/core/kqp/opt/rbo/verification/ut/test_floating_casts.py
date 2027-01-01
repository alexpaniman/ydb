"""Cross-check exact integer and floating slot conversions at rounding boundaries."""

from dataclasses import replace
import math
import struct
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, floating_casts, smt, smt_process
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.arithmetic_proof import Abstraction, ArithmeticProof
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.expression_types import infer_expression
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column, Expr, SnapshotError, ValueType
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.types import INTEGER_TYPES, integer_bounds
from .test_integral_average import SOLVER


def _float(bits):
    return struct.unpack(">f", bits.to_bytes(4, "big"))[0]


def _narrow(value):
    try:
        return int.from_bytes(struct.pack(">f", value), "big")
    except OverflowError:
        return 0x7f800000 if value > 0 else 0xff800000


class FloatingCastTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_exact_round_trip_for_every_non_nan_binary32_payload(self):
        script = smt.Script()
        source = floating.Binary32(script.fresh_constant("source", smt.INT))
        script.assert_term(smt.and_(floating.domain(source), smt.not_(floating.is_nan(source))))
        widened, _ = floating.comparison_pair(source, floating.ZERO)
        recovered = floating._narrow_non_nan(widened)
        script.assert_obligation(smt.not_(smt.eq(recovered.bits, source.bits)))
        answer = smt_process.run_solver(SOLVER, script.render(timeout_ms=10000), 15)
        self.assertEqual(answer.stdout.strip(), "unsat", answer.stderr)

    def test_aligned_comparison_rejects_a_rounded_match(self):
        for raw in (0, 1, 0x7fffff, 0x800000, 0x3f800000, 0x7f7fffff, 0x7f800000, 0x7fc00000):
            for sign in (0, 1 << 31):
                bits = raw | sign
                first = _float(bits)
                small = floating.Binary32(smt.int_value(bits))
                for other in (first, -first, math.nextafter(first, 0), math.nextafter(first, math.inf),
                              math.nextafter(first, -math.inf), 2.**128, math.nan):
                    wide = floating.Binary64(floating.exact_bits(other))
                    for pair in ((small, wide), (wide, small)):
                        self.assertEqual(floating.equal_via_float(*pair), smt.bool_value(first == other))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_promotion_abstraction_is_one_way_and_respects_both_slots(self):
        def query(abstract, source, target, *, constant=False):
            proof = ArithmeticProof()
            script = smt.Script()
            x, y = (script.fresh_constant(k, smt.INT) for k in ("x", "y"))
            left = proof.promote_integer(x, "Int64", "Double")
            right = floating.exact_bits(1) if constant else proof.promote_integer(y, source, target)
            mismatch = smt.not_(smt.eq(left, right))
            if abstract:
                mismatch = proof.abstract_mismatch(script, mismatch, Abstraction.CALLS)
            script.assert_term(smt.and_(smt.eq(x, smt.ONE), smt.eq(x, y)))
            script.assert_obligation(mismatch)
            return smt_process.run_solver(SOLVER, script.render(timeout_ms=3000), 5).stdout.strip()

        self.assertEqual(query(True, "Int64", "Double"), "unsat")
        self.assertEqual(query(True, "Int64", "Float"), "sat")
        self.assertEqual(query(True, "Uint64", "Double"), "sat")
        # A made-up conversion is allowed to disagree on 1. The exact
        # query cannot do so, even if the solver selected that model.
        self.assertEqual(query(True, "Int64", "Double", constant=True), "sat")
        self.assertEqual(query(False, "Int64", "Double", constant=True), "unsat")

    def test_explicit_cast_slots_and_optionality_are_checked_before_evaluation(self):
        x = Expr("column", column="x")
        for target, other in (("Float", "Double"), ("Double", "Float")):
            for source in (*INTEGER_TYPES, other):
                for optional in (False, True):
                    schema = {"x": Column("x", source, optional)}
                    cast = Expr("cast_" + target.lower(), (x,), source_type=source,
                                result_type=target, nullable=optional)
                    result = infer_expression(cast, schema, "cast", binary64_mode=True)
                    self.assertEqual(result, ValueType(target, optional))
                    with self.assertRaises(SnapshotError):
                        infer_expression(cast, schema, "cast")
                    for bad in (replace(cast, source_type=target), replace(cast, result_type=other),
                                replace(cast, nullable=not optional), replace(cast, source_type=None)):
                        with self.assertRaises(SnapshotError):
                            infer_expression(bad, schema, "cast", binary64_mode=True)

    def test_float_to_integer_uses_original_subnormal_and_endpoint_classes(self):
        for target in INTEGER_TYPES:
            low, end = integer_bounds(target)
            for number in (-2.**-149, 0., -0., 2.**-126, -0.5, 1.5, -127.75, 127.5, low, end,
                           math.inf, -math.inf, math.nan):
                with self.subTest(number=number, target=target):
                    bits = floating.exact_bits(number, "Float")
                    kernel = floating.Kernel(smt.Script())
                    valid, whole = kernel.narrow_integer(floating.Binary32(bits), target)
                    if number == end and end > 2**24:
                        self.assertNotIn(valid, (smt.FALSE, smt.TRUE))
                        self.assertEqual(len(kernel.primitives), 2)
                    else:
                        ok = abs(number) < 2.**-126 or low <= number <= end - 1
                        self.assertEqual(valid, smt.bool_value(ok))
                        if ok:
                            self.assertEqual(whole.atom, int(number))
                        self.assertFalse(kernel.primitives)

    def test_integer_rounds_directly_at_all_precisions(self):
        for source in INTEGER_TYPES:
            low, limit = integer_bounds(source)
            examples = {low, limit - 1, 0, 1, -1}
            for exponent in range(64):
                for precision in (24, 53):
                    gap = 1 << max(0, exponent + 1 - precision)
                    for mult in range(4):
                        mid = (1 << exponent) + mult * gap // 2
                        examples.update(sign * (mid + delta) for sign in (-1, 1) for delta in (-1, 0, 1))
            for x in sorted(n for n in examples if low <= n < limit):
                value = smt.int_value(x)
                actual = floating_casts.from_integer(value, source, "Double")
                self.assertEqual(actual, floating.exact_bits(x), (source, x))
                # Python converts via Double. Choose the closest binary32
                # neighbor by *integer* distance instead, including ties.
                near = _narrow(abs(x))
                candidates = [b for b in (near - 1, near, near + 1) if b >= 0 and _float(b).is_integer()]
                best = min(candidates, key=lambda b: (abs(int(_float(b)) - abs(x)), b & 1))
                bits = floating_casts.from_integer(value, source, "Float")
                self.assertEqual(bits.atom, best | ((x < 0) << 31), (source, x))

    def test_width_change_around_subnormal_normal_and_overflow_boundaries(self):
        kernel = floating.Kernel(smt.Script())
        examples = {0., 2.**-1074, 2.**-150, 2.**-126, (2.**128 - 2.**103), 2.**128, math.inf}
        # Every binary32 exponent boundary and both parities of a halfway tie.
        for center in [*(1 << k for k in range(23)), *(n << 23 for n in range(1, 256))]:
            for bits in (center - 1, center, center + 1):
                if bits < 0x7f7fffff:
                    examples.add(_float(bits))
                    examples.add((_float(bits) + _float(bits + 1)) / 2)
        for x in examples:
            for v in (x, math.nextafter(x, 0), math.nextafter(x, math.inf)):
                for number in (v, -v):
                    shrunk = kernel.convert_width(floating.Binary64(floating.exact_bits(number)))
                    self.assertIsInstance(shrunk, floating.Binary32)
                    self.assertEqual(shrunk.bits.atom, _narrow(number), number.hex())
                    back = kernel.convert_width(shrunk)
                    self.assertIsInstance(back, floating.Binary64)
                    self.assertEqual(back.bits, floating.exact_bits(_float(_narrow(number))))
        self.assertFalse(kernel.primitives)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_nan_class_survives_either_width_change_with_unspecified_payload(self):
        for src in (floating.Binary32, floating.Binary64):
            script = smt.Script()
            key = src(script.fresh_constant("key", smt.INT))
            value = floating.Kernel(script).convert_width(key)
            script.assert_term(smt.and_(floating.domain(key), floating.is_nan(key)))
            script.assert_obligation(smt.not_(smt.and_(floating.domain(value), floating.is_nan(value))))
            answer = smt_process.run_solver(SOLVER, script.render(timeout_ms=5000), 10)
            self.assertEqual(answer.stdout.strip(), "unsat", answer.stderr)
