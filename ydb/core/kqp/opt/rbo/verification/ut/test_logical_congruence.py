"""Cross-check the sufficient logical equality certificate against the SMT row semantics."""
import os
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Expr, Filter, JoinKey, Plan, Project, Projection, Sort, SortOrder,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import equivalent
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from ydb.core.kqp.opt.rbo.verification.ut.test_join import _snapshot


SOLVER = os.environ.get("RBO_Z3")


def grouped_pair():
    base = _snapshot(unique=False)
    left, right, join = base.plan.nodes
    cross = replace(join, kind="cross", keys=())
    a, b = (Expr("column", column=c) for c in ("L.k", "R.k"))
    where = Filter("select", cross.id, Expr("eq", args=(b, a)))
    trait = AggregateTrait("R.k", "count", "n", "Uint64", False, False, False)
    group = Aggregate("group", where.id, ("L.k",), (trait,), "undefined", False)
    before = replace(base, plan=Plan((left, right, cross, where, group), group.id, ("L.k", "n"), ()))
    swapped = replace(join, left=right.id, right=left.id, keys=(JoinKey("R.k", "L.k"),))
    after = replace(base, plan=replace(before.plan, nodes=(right, left, swapped, replace(group, input=swapped.id))))
    return before, after


class LogicalCongruenceTest(unittest.TestCase):
    def test_grouped_join_predicates_and_multiplicity(self):
        before, after = grouped_pair()
        self.assertTrue(equivalent(before, after))
        nodes = after.plan.nodes
        group = nodes[-1]
        variants = [
            (*nodes[:-2], replace(nodes[-2], kind="cross", keys=()), group),
            (*nodes[:-1], replace(group, aggregates=(replace(group.aggregates[0], distinct=True),))),
            (*nodes[:-1], replace(group, keys=("R.k",))),
        ]
        for changed in variants:
            output = (changed[-1].keys[0], "n")
            self.assertFalse(equivalent(before, replace(after, plan=replace(after.plan, nodes=changed, output=output))))

    def test_sort_terms_and_shared_relation_occurrences(self):
        before, _ = grouped_pair()
        key = SortOrder("n", True, False)
        sort = Sort("sorted", before.plan.root, (key,), None, "undefined")
        def ordered(spec):
            return replace(before, plan=replace(before.plan, root=spec.id, nodes=(*before.plan.nodes, spec)))
        self.assertTrue(equivalent(ordered(sort), ordered(sort)))
        self.assertFalse(equivalent(ordered(sort), ordered(replace(sort, order=(replace(key, ascending=False),)))))
        base = _snapshot()
        left, right, join = base.plan.nodes
        other = Project(right.id, left.id, (Projection("R.k", Expr("column", column="L.k")),), True)
        shared = replace(base, plan=replace(base.plan, nodes=(left, other, join)))
        self.assertFalse(equivalent(shared, shared))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_regular_row_model_proof_and_key_mutation(self):
        before, after = grouped_pair()
        generic = build_logical_kernel_problem_for_tests(before, after, 2, 3000)
        self.assertEqual(solve(generic, SOLVER, 2, 3000).status, "VERIFIED_BOUNDED")
        optimized = build_transformation_pair_problem(before, after, 2, 3000, observation_snapshot=before)
        self.assertEqual(optimized.proof_method, "logical_bag_congruence")
        *scans, join, group = after.plan.nodes
        mutated = replace(after, plan=replace(after.plan, nodes=(*scans, replace(join, kind="cross", keys=()), group)))
        problem = build_transformation_pair_problem(before, mutated, 2, 3000, observation_snapshot=before)
        self.assertIsNone(problem.proof_method)
        self.assertEqual(solve(problem, SOLVER, 2, 3000).status, "COUNTEREXAMPLE")
