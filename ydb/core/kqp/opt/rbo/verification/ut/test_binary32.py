"""Verify binary32 storage, comparison and extrema against independent IEEE decoding."""

import itertools
import math
import struct
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, smt, smt_process
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.aggregate_stability import AggregateFacts, stable_aggregate
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import SnapshotError, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Relation, Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.snapshot_reader import parse_expression
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_transformation_pair_problem, replay_input, solve
from .test_double_distinct import _evaluator
from .test_double_reduction import _raw
from .test_integral_average import SOLVER


def decode(bits):
    return struct.unpack(">f", bits.to_bytes(4, "big"))[0]


def group(function):
    plan = _raw(function)
    plan["schema"]["tables"][0]["columns"][1]["type"] = "Float"
    plan["plan"]["nodes"][-1]["aggregates"][0]["type"] = "Float"
    return plan


SAMPLE = (0, 1, 0x7FFFFF, 0x800000, 0x3F800000, 0x7F7FFFFF, 0x7F800000, 0x7FC00001, 0x7FFFFFFF)
BITS = (*SAMPLE, *(x + (1 << 31) for x in SAMPLE))


class Binary32Test(unittest.TestCase):
    def test_widening_covers_every_exponent_and_subnormal_boundary(self):
        boundaries = {0, 0x7F800001, 0x7FFFFFFF}
        for leading in [*(1 << k for k in range(23)), *(n << 23 for n in range(1, 256))]:
            boundaries.update((leading - 1, leading, leading + 1))
        for sign, magnitude in itertools.product((0, 1 << 31), boundaries):
            bits = sign | magnitude
            small = floating.Binary32(smt.int_value(bits))
            wide, _ = floating.comparison_pair(small, floating.ZERO)
            expected = decode(bits)
            if math.isnan(expected):
                self.assertEqual(floating.is_nan(wide), smt.TRUE)
            else:
                self.assertEqual(wide.bits.atom, int.from_bytes(struct.pack(">d", expected), "big"), hex(bits))

    def test_ordinary_and_grouped_comparisons_are_different(self):
        encoder = Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE)
        for x, y in itertools.product(BITS, repeat=2):
            a, b = decode(x), decode(y)
            peers = a == b or (math.isnan(a) and math.isnan(b))
            left = Value("Float", smt.FALSE, smt.int_value(x))
            right = Value("Float", smt.FALSE, smt.int_value(y))
            for other in (right, Value("Double", smt.FALSE, floating.exact_bits(b))):
                for l, r in ((left, other), (other, left)):
                    self.assertEqual(encoder.equal(l, r).value, smt.bool_value(a == b))
                    self.assertEqual(encoder.equal(l, r, null_safe=True).value, smt.bool_value(peers))
            self.assertEqual(encoder.not_distinct(left, right), smt.bool_value(x == y))
            self.assertEqual(encoder.same_group(left, right), smt.bool_value(peers))

    def test_extrema_keep_only_original_payloads_in_the_selected_peer_class(self):
        def rank(bits):
            f = decode(bits)
            return (1, 0) if math.isnan(f) else (0, f)

        for operation, choose in (("min", min), ("max", max)):
            trait, = parse_snapshot(group(operation)).plan.nodes[-1].aggregates
            self.assertFalse(stable_aggregate(trait, 2, AggregateFacts(finite_sum_bound=None, units=None)))
            for pair in itertools.product((None, *BITS), repeat=2):
                values = tuple(Value("Float", smt.bool_value(x is None), smt.int_value(x or 0)) for x in pair)
                valid = tuple(smt.not_(x.is_null) for x in values)
                winners = [aggregate.floating_extremum(trait, values, valid, i) for i in (smt.ZERO, smt.ONE)]
                present = [x for x in pair if x is not None]
                best = choose(map(rank, present), default=None)
                self.assertTrue(all(v.is_null == smt.bool_value(not present) for v in winners))
                if present:
                    self.assertEqual({v.value.atom for v in winners}, {x for x in present if rank(x) == best})

    def test_float_admission_has_separate_width_and_arithmetic_checks(self):
        for change in ("mode", "partial_distinct", "type", "sum", "unwrap"):
            raw = group("sum" if change == "sum" else "max")
            node = raw["plan"]["nodes"][-1]
            if change == "mode":
                del raw["semantic_mode"]
            if change == "partial_distinct":
                node["phase"] = "intermediate"
                node["aggregates"][0]["distinct"] = True
            if change == "unwrap":
                node["aggregates"][0]["unwrap"] = True
            if change == "type":
                node["aggregates"][0]["type"] = "Double"
            with self.subTest(change=change), self.assertRaises(SnapshotError):
                parse_snapshot(raw)
        for payload in ("00", "0000000000000000", "7FC00000", 0):
            with self.assertRaises(SnapshotError):
                parse_expression({"kind": "literal", "type": "Float", "value": {"bits": payload}}, "value")

    def test_float_choices_keep_the_declared_width(self):
        for op in ("min", "max", "some"):
            raw = group(op)
            node = raw["plan"]["nodes"][-1]
            trait, = node["aggregates"]
            if op != "some":
                trait.update(distinct=True)
            plan = parse_snapshot(raw)
            self.assertEqual(plan.output_schema()[0].type, "Float")

    def test_float_distinct_counts_exhaustive_triples(self):
        raw = group("count")
        raw["plan"]["nodes"][-1]["aggregates"][0].update(type="Uint64", nullable=False, distinct=True)
        plan = parse_snapshot(raw)
        evaluator = _evaluator(plan)
        # A missing value does not count. Neither the zero sign nor a
        # different NaN payload may add a new class.
        for items in itertools.product((None, 0, 1 << 31, 0x7fc00001, 0xffc00002, 0x7f800000, 1), repeat=3):
            rows = tuple(Row(smt.TRUE, {"v": Value("Float", smt.bool_value(v is None), smt.int_value(v or 0))})
                         for v in items)
            relation = Relation(plan.tables[0].columns, rows)
            counted, = evaluator.aggregates.reduce(plan.plan.nodes[-1], relation).rows
            present = (decode(v) for v in items if v is not None)
            expected = {"nan" if math.isnan(v) else v for v in present}
            self.assertEqual(counted.values["avg"].value.atom, len(expected), items)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_hash_classes_equal_exactly_the_aggregate_peers(self):
        script = smt.Script()
        a, b = (floating.Binary32(script.fresh_constant(k, smt.INT)) for k in ("a", "b"))
        for value in (a, b):
            script.assert_term(floating.domain(value))
        same = smt.eq(floating.hash_key(a), floating.hash_key(b))
        script.assert_obligation(smt.not_(smt.eq(same, floating.aggregate_equal(a, b))))
        answer = smt_process.run_solver(SOLVER, script.render(timeout_ms=5000), 10)
        self.assertEqual(answer.stdout.strip(), "unsat", answer.stderr)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_extrema_witness_uses_exact_eight_digit_bits_and_replays(self):
        a, b = map(parse_snapshot, (group("min"), group("max")))

        def problem(rows=2):
            return build_transformation_pair_problem(a, b, rows, 5000, observation_snapshot=a)

        self.assertEqual(solve(problem(1), SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
        result = solve(problem(), SOLVER, 2, 5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        for row in result.witness["T"]:
            self.assertRegex(row["v"]["bits"], r"^[0-9a-f]{8}$")
        self.assertEqual(replay_input(problem(), SOLVER, result.witness).status, "COUNTEREXAMPLE")
