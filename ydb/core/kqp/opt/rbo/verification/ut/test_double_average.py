"""Logical Double AVG has an ordered sum and a count of present inputs."""

from dataclasses import replace
from itertools import product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import SnapshotError, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_integral_average import SOLVER, snapshot


def double_average(nullable=True, grouped=False):
    raw = snapshot("Double", nullable, grouped, binary64=True)
    trait, = raw["plan"]["nodes"][-1]["aggregates"]
    trait["state"] = {"kind": "binary64_average_v1", "source_type": "Double", "sum_type": "Double",
                      "count_type": "Uint64", "nullable": nullable}
    return raw


class DoubleAverageTest(unittest.TestCase):
    def test_requires_exact_logical_state(self):
        for change in ("mode", "phase", "distinct", "unwrap", "nullable", "input", "source_type", "sum_type",
                       "count_type", "state_nullable", "exact_when_count_at_most"):
            raw = double_average()
            group = raw["plan"]["nodes"][-1]
            trait, = group["aggregates"]
            if change == "mode":
                del raw["semantic_mode"]
            elif change == "phase":
                group["phase"] = "intermediate"
            elif change == "input":
                trait["input"] = "k"
            elif change in ("nullable", "distinct", "unwrap"):
                trait[change] = not trait[change]
            elif change == "state_nullable":
                trait["state"]["nullable"] = False
            else:
                trait["state"][change] = 2 if change == "exact_when_count_at_most" else "Int64"
            with self.subTest(change=change), self.assertRaises(SnapshotError):
                parse_snapshot(raw)

    def test_all_merge_shapes_and_null_masks_match_direct_tree_evaluation(self):
        trait, = parse_snapshot(double_average()).plan.nodes[-1].aggregates
        kernel = floating.Kernel(smt.Script())
        payloads = (floating.exact_bits(-0.), floating.exact_bits(2**54), floating.exact_bits(-2**54),
                    floating.exact_bits(1), smt.int_value(0x7ff800000000003a))
        for size in range(len(payloads) + 1):
            for mask in product((False, True), repeat=size):
                guards = tuple(map(smt.bool_value, mask))
                values = tuple(Value("Double", smt.not_(guard), bits) for guard, bits in zip(guards, payloads))
                for schedule in product(*(range(n - 1) for n in range(size, 2, -1))):
                    actual = aggregate.binary64_average_value(
                        trait, values, guards, kernel, tuple(map(smt.int_value, schedule)))
                    self.assertEqual(actual.is_null, smt.bool_value(not any(mask)))
                    if not any(mask):
                        continue
                    items = [floating.Binary64(bits) if present else None for present, bits in zip(mask, payloads)]
                    for index in (*schedule, 0) if size > 1 else ():
                        left, right = items[index:index + 2]
                        merged = kernel.add(left, right) if left and right else left or right
                        items[index:index + 2] = [merged]
                    divisor = kernel.from_integer(smt.int_value(sum(mask)), "Uint64")
                    self.assertEqual(actual.value, kernel.div(items[0], divisor).bits)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_matching_visits_and_independent_orders_have_different_obligations(self):
        for nullable, grouped in product((False, True), repeat=2):
            plan = parse_snapshot(double_average(nullable, grouped))
            scan, group = plan.plan.nodes
            reordered = replace(scan, columns=scan.columns[::-1])
            changed = replace(plan, plan=replace(plan.plan, nodes=(reordered, group)))
            problem = build_transformation_pair_problem(plan, changed, 10**18, observation_snapshot=plan)
            self.assertEqual(problem.proof_method, "logical_projection_congruence")
            self.assertEqual(solve(problem, SOLVER, 10**18, 5000).status, "VERIFIED_BOUNDED")
            problem = build_logical_kernel_problem_for_tests(plan, plan, 1, 5000)
            self.assertEqual(solve(problem, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
        # Abstract addition need not commute on two arbitrary bit patterns.
        problem = build_logical_kernel_problem_for_tests(plan, plan, 2, 5000)
        verdict = solve(problem, SOLVER, 2, 5000)
        self.assertEqual(verdict.status, "UNKNOWN")
        self.assertIsNone(verdict.witness)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_replays_wrong_argument_for_all_merge_orders(self):
        raw = double_average(nullable=False)
        raw["schema"]["tables"][0]["columns"].append({"name": "other", "type": "Double", "nullable": False})
        raw["plan"]["nodes"][0]["columns"].append({"source": "other", "output": "other"})
        plan = parse_snapshot(raw)
        scan, group = plan.plan.nodes
        changed = replace(group, aggregates=(replace(group.aggregates[0], input="other"),))
        wrong = replace(plan, plan=replace(plan.plan, nodes=(scan, changed)))
        for left, right in ((plan, wrong), (wrong, plan)):
            problem = build_transformation_pair_problem(left, right, 3, 10000, observation_snapshot=plan)
            result = solve(problem, SOLVER, 3, 10000)
            self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "binary64_ground_replay"))
            row, = result.witness["T"]
            self.assertNotEqual(row["v"], row["other"])
