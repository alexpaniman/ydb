"""Averaging a grouping key across a reorder of the joined input."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound, TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import AggregateTrait, JoinKey, Project, Projection
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.key_average import matching_key_averages
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_transformation_pair_problem, solve
from .test_join import SOLVER
from .test_lookup_reduction import boolean, change, col
from .test_product_reduction import products


def reversed_join(*, unique=True, unique_driver=False):
    a, b = products(key=("k",) if unique else (), unique_driver=unique_driver)
    b = change(b, "rows", left="s", right="t", keys=(JoinKey("k", "i"),))
    return tuple(change(s, "avg", keys=("w",)) for s in (a, b))


def match(a, b, bound):
    return matching_key_averages(ValidatedPlan(a), ValidatedPlan(b), bound)


class KeyAverageTest(unittest.TestCase):
    def test_limit_applies_to_the_complete_input(self):
        a, b = reversed_join()
        for left, right in ((a, b), (b, a)):
            proof = build_transformation_pair_problem(left, right, 5, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_key_average")
            self.assertFalse(match(left, right, 6))
        # Five equal inputs can round differently. In a single group
        # every schedule can still be replayed on the other side.
        x = float(3602879701896399)
        self.assertNotEqual((4 * x + x) / 5, (3 * x + 2 * x) / 5)
        # A per-key limit is not a bound on the entire stream.
        per_key = TableRowBounds(6, {}, key_row_bounds=(KeyRowBound("s", ("w",), 5),))
        left, right = reversed_join(unique=False)
        self.assertFalse(match(left, right, 5))
        self.assertFalse(match(*reversed_join(unique_driver=True), per_key))

    def test_one_key_across_a_fanout(self):
        pair = reversed_join()
        self.assertTrue(match(*pair, TableRowBounds(10**18, {"s": 1})))
        self.assertFalse(match(*pair, TableRowBounds(10**18, {"s": 2})))
        self.assertFalse(match(*pair, TableRowBounds(1 << 64, {"s": 1})))
        # Fixing a different dimension does not fix the grouping key.
        self.assertFalse(match(*reversed_join(unique=False), TableRowBounds(10**18, {"t": 1})))

    def test_duplicate_counts_and_output_uses(self):
        def result(side, copies, use):
            mean, = side.plan.node_map()["avg"].aggregates
            counts = tuple(AggregateTrait("w", "count", k, "Uint64", False, False, False) for k in copies)
            side = change(side, "avg", keys=("w", "v"), aggregates=(mean, *counts))
            aliases = tuple(Projection(k, col(v)) for k, v in zip(("x", "y", "z"), ("mean", *use)))
            root = Project("aliases", "avg", aliases, False)
            return replace(side, plan=replace(side.plan, nodes=(*side.plan.nodes, root),
                                              root=root.id, output=("x", "y", "z")))

        a, b = reversed_join()
        left = result(a, ("c", "d"), ("d", "w"))
        self.assertTrue(match(left, result(b, ("c",), ("c", "w")), 5))
        self.assertFalse(match(left, result(b, ("c",), ("c", "v")), 5))
        right = result(b, ("c",), ("c", "w"))
        mean, count = right.plan.node_map()["avg"].aggregates
        for altered in ((replace(mean, input="v"), count), (mean, replace(count, input="v"))):
            self.assertFalse(match(left, change(right, "avg", aggregates=altered), 5))

    def test_reject_nonkey_arguments_and_compare_original_rows(self):
        a, b = reversed_join()
        self.assertFalse(match(change(a, "avg", keys=("v",)), change(b, "avg", keys=("v",)), 5))
        for after, expected in ((b, "VERIFIED_BOUNDED"),
                                (change(b, "rows", predicate=boolean(False)), "COUNTEREXAMPLE"),
                                (change(b, "rows", keys=(JoinKey("k", "v"),)), "COUNTEREXAMPLE")):
            self.assertEqual(match(a, after, 5), after is b)
            problem = build_transformation_pair_problem(a, after, 2, 10000, observation_snapshot=a, explicit_rows=True)
            self.assertEqual(solve(problem, SOLVER, 2, 10000).status, expected)
