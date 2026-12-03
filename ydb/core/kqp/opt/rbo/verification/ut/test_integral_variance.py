"""Regression cases for native Welford state updates, merges and finalization."""

from dataclasses import asdict, replace
from itertools import combinations
import math
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.integral_variance import (
    _rounded_sqrt, deviation_profile, stable_variance_domain,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Expr, Filter, VarianceStateType, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import proven_observation
from .test_integral_average import snapshot


class IntegralVarianceTest(unittest.TestCase):
    def test_subbags_respect_observed_multiplicities_and_every_reduction(self):
        examples = [
            ([], True), ([None, 0, 0, 1, 1], True), ([0, 1, 1, 6], False),
            ([24, 103, 619, 968], False), ([3, 3, 3, 3, 3], True),
            ([2**62, 2**62 + 1, 2**62 + 2, 2**62 + 3], True),
        ]
        for values, expected in examples:
            with self.subTest(values=values):
                group = deviation_profile("Int64", [(v, 1) for v in values], check_subbags=True)
                self.assertTrue(group["admitted"])
                self.assertEqual(group["subbags_stable"], expected)
                separate = all(deviation_profile("Int64", [(v, 1) for v in subbag])["admitted"]
                               for size in range(len(values) + 1) for subbag in combinations(values, size))
                self.assertEqual(group["subbags_stable"], separate)

    def test_returned_deviation_and_all_proper_state_means(self):
        def check(values):
            return deviation_profile("Int64", [(v, 1) for v in values])
        # These three orders give two different M2 values that finish alike.
        self.assertEqual(check([0, 1, 7])["min_stddev_hex"], math.sqrt(43/3).hex())
        self.assertTrue(check([0, 1, 7])["admitted"])
        self.assertFalse(check([0, 1, 3])["admitted"])
        self.assertTrue(stable_variance_domain((2, 3), 6, 6))
        self.assertFalse(stable_variance_domain((2, 3), 7, 7))
        self.assertTrue(stable_variance_domain((0, 1), 2, 10**18))
        self.assertFalse(stable_variance_domain((0, 1), 3, 10**18))
        risk = check([2]*6 + [3])
        self.assertFalse(risk["admitted"])
        self.assertEqual((risk["min_stddev_hex"], risk["max_stddev_hex"]),
                         ("0x1.83091e6a7f7e6p-2", "0x1.83091e6a7f7e8p-2"))
        self.assertFalse(check([3002399751580331]*4)["admitted"])

    def test_partial_means_and_asymmetric_merge_corrections(self):
        # Using only the merged pair mean would certify the first triple.
        # Computing just one orientation of a 3+5 merge loses the second minimum.
        cases = [
            ([(-1001, 1), (2**53 - 1, 1), (2**53 + 1, 1)],
             "0x1.279a74590355dp+52", "0x1.279a74590355ep+52"),
            ([(23, 1), (423, 1), (2**45 - 3, 6)],
             "0x1.da051794f43c7p+43", "0x1.da051794f43c9p+43"),
        ]
        for runs, low, high in cases:
            result = deviation_profile("Int64", runs)
            self.assertFalse(result["admitted"])
            self.assertEqual((result["min_stddev_hex"], result["max_stddev_hex"]), (low, high))

    def test_q39_second_coefficient_threshold(self):
        for last, expected in [(422, (False, False)), (423, (False, True)), (424, (True, True))]:
            result = deviation_profile("Int64", [(7, 2), (91, 1), (last, 1)])
            mean = (105 + last) / 4
            self.assertEqual(tuple(float.fromhex(result[key]) / mean > 1.5
                                   for key in ("min_stddev_hex", "max_stddev_hex")), expected)

    def test_checked_histograms_and_search_budget(self):
        for rows in ([], [(None, 10**18)], [(None, 100), (2**63-1, 2)], [(4, 10**18)]):
            self.assertTrue(deviation_profile("Int64", rows)["admitted"])
        self.assertFalse(deviation_profile("Int64", [(4, 9), (3, 1)])["admitted"])
        self.assertFalse(stable_variance_domain(tuple(range(20)), 1, 20))
        for rows in ([(True, 1)], [(2**64, 0)], [(1, True)], [(None, -1)]):
            with self.assertRaises(ValueError):
                deviation_profile("Uint64", rows)
        with self.assertRaises(ValueError):
            deviation_profile("Double", [])

    def test_square_root_at_binade_boundaries(self):
        for exp in range(-120, 132):
            value = math.ldexp(1.0, exp)
            for x in (value, math.nextafter(value, 0), math.nextafter(value, math.inf), 1.5*value):
                self.assertEqual(_rounded_sqrt(x), math.sqrt(x))
        self.assertEqual(_rounded_sqrt(0.0), 0.0)

    def test_conditional_proof_matches_the_function_argument_keys_and_bag(self):
        raw = snapshot("Int64", True, grouped=True, binary64=True)
        raw["schema"]["tables"][0]["columns"].append({"name": "other", "type": "Int64", "nullable": True})
        raw["plan"]["nodes"][0]["columns"].append({"source": "other", "output": "other"})
        agg = raw["plan"]["nodes"][-1]
        agg["aggregates"][0].update(function="stddev_samp", state=asdict(VarianceStateType("Int64", True)))
        initial = ValidatedPlan(parse_snapshot(raw))
        scan, group = initial.snapshot.plan.nodes
        select = Filter("selected", scan.id, Expr("literal", result_type="Bool", value=False, nullable=False))

        def prove(nodes, moments):
            plan = replace(initial.snapshot.plan, nodes=nodes)
            right = ValidatedPlan(replace(initial.snapshot, plan=plan))
            return proven_observation(initial.snapshot, right.snapshot, before_evaluation=True,
                                      schemas=(initial.schemas, right.schemas), row_bound=10**18,
                                      preserve_scan_order=False, exact_avg_inputs=not moments, exact_moment_inputs=moments)
        self.assertIsNone(prove((scan, group), False))
        self.assertEqual(prove((scan, group), True), "bag")
        self.assertIsNone(prove((scan, select, replace(group, input=select.id)), True))
        self.assertIsNone(prove((scan, replace(group, keys=("k", "v"))), True))
        self.assertIsNone(prove((scan, replace(group, aggregates=(replace(group.aggregates[0], input="other"),))), True))
