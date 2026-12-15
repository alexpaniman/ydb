"""Ordinary logical Double reductions, including observable bit patterns."""

from itertools import product
import math
import struct
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import SnapshotError, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_scalar import _bag_input
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_rules import bag_consumer, repeatable_lookup_group
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_double_average import double_average
from .test_integral_average import SOLVER


def _raw(op, *, grouped=False, nullable=True):
    raw = double_average(nullable, grouped)
    trait, = raw["plan"]["nodes"][-1]["aggregates"]
    trait.pop("state")
    trait["function"] = op
    return raw


def _payload(value):
    return Value("Double", smt.bool_value(value is None), floating.exact_bits(0. if value is None else value))


class DoubleReductionTest(unittest.TestCase):
    def test_logical_double_reductions_reject_incompatible_metadata(self):
        for op in ("sum", "min", "max"):
            for change in ("mode", "phase", "unwrap", "nullable", "input", "output", "state"):
                raw = _raw(op)
                group = raw["plan"]["nodes"][-1]
                trait, = group["aggregates"]
                if change == "mode":
                    del raw["semantic_mode"]
                elif change == "phase":
                    group["phase"] = "intermediate"
                    # A required input makes every nonempty partial required.
                    raw["schema"]["tables"][0]["columns"][1]["nullable"] = False
                elif change in ("unwrap", "nullable"):
                    trait[change] = not trait[change]
                elif change == "input":
                    trait["input"] = "k"
                elif change == "output":
                    trait["type"] = "Int32"
                else:
                    trait["state"] = {}
                with self.subTest(op=op, change=change), self.assertRaises(SnapshotError):
                    parse_snapshot(raw)
            group = parse_snapshot(_raw(op)).plan.nodes[-1]
            self.assertFalse(bag_consumer(group))
            self.assertFalse(repeatable_lookup_group(group))
            self.assertIsNone(_bag_input(group))

    def test_extrema_return_exactly_the_extreme_peer_payloads(self):
        # Compare with an independent ordering of Python floats. Keep two
        # different NaN payloads, and keep both zeros despite numeric equality.
        nan2 = struct.unpack(">d", bytes.fromhex("fff800000000003a"))[0]
        domain = (None, -math.inf, -1., -0., 0., 2., math.inf, math.nan, nan2)

        def rank(x):
            return (1, 0.) if math.isnan(x) else (0, x)

        for op, choose in (("min", min), ("max", max)):
            trait, = parse_snapshot(_raw(op)).plan.nodes[-1].aggregates
            for numbers in product(domain, repeat=3):
                values = tuple(map(_payload, numbers))
                guards = tuple(smt.not_(v.is_null) for v in values)
                present = [v for v in numbers if v is not None]
                best = choose(map(rank, present), default=None)
                expected = {struct.pack(">d", x).hex() for x in present if rank(x) == best}
                actual = set()
                for i in range(len(values)):
                    result = aggregate.binary64_extremum(trait, values, guards, smt.int_value(i))
                    self.assertEqual(result.is_null, smt.bool_value(not present))
                    if present:
                        actual.add(f"{result.value.atom:016x}")
                self.assertEqual(actual, expected, (op, numbers))

    def test_sum_preserves_first_bits_and_admits_both_operand_orders(self):
        trait, = parse_snapshot(_raw("sum")).plan.nodes[-1].aggregates
        kernel = floating.Kernel(smt.Script())
        values = tuple(map(_payload, (1., -0., 4.)))
        first, second, third = (floating.Binary64(v.value) for v in values)
        for split, reverse1, reverse2 in product((False, True), repeat=3):
            def result(*guards):
                return aggregate.binary64_total(
                    trait, values, tuple(map(smt.bool_value, guards)), kernel,
                    (smt.int_value(int(split)),), (smt.bool_value(reverse1), smt.bool_value(reverse2)))

            self.assertEqual(result(False, False, False).is_null, smt.TRUE)
            self.assertEqual(result(False, True, False).value, second.bits)
            a, b = (second, third) if split else (first, second)
            subtotal = kernel.add(b, a) if reverse1 else kernel.add(a, b)
            a, b = (first, subtotal) if split else (subtotal, third)
            expected = kernel.add(b, a) if reverse2 else kernel.add(a, b)
            self.assertEqual(result(True, True, True).value, expected.bits)
            pair = kernel.add(third, first) if reverse2 else kernel.add(first, third)
            self.assertEqual(result(True, False, True).value, pair.bits)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_distinguishes_aggregates_only_with_two_present_rows(self):
        for grouped in (False, True):
            for function in ("min", "sum"):
                left = parse_snapshot(_raw(function, grouped=grouped))
                right = parse_snapshot(_raw("max", grouped=grouped))
                singleton = build_logical_kernel_problem_for_tests(left, right, 1, 5000)
                self.assertEqual(solve(singleton, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
                problem = build_transformation_pair_problem(left, right, 2, 10000, observation_snapshot=left)
                result = solve(problem, SOLVER, 2, 10000)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
                a, b = result.witness["T"]
                if grouped:
                    self.assertEqual(a["k"], b["k"])
                x, y = (struct.unpack(">d", bytes.fromhex(row["v"]["bits"]))[0] for row in (a, b))
                if function == "min":
                    self.assertFalse(math.isnan(x) and math.isnan(y))
                    self.assertNotEqual(x, y)
                else:
                    self.assertEqual(result.witness_method, "binary64_ground_replay")
                    self.assertNotEqual(x + y, max(x, y))
