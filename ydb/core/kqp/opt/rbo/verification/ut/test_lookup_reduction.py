"""Replay changed right inputs underneath a rounded logical AVG."""

import unittest
from dataclasses import replace
from itertools import permutations, product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import join, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_reduction import matching_lookup_reductions
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


def col(name):
    return Expr("column", column=name)


def boolean(value):
    return Expr("literal", result_type="Bool", nullable=False, value=value)


def lookup_plan(kind, *, rewrite, keys=("k",), marker=True, equal_nulls=False):
    tables = tuple(Table(name, tuple(Column(k, "Int64", True) for k in columns), ())
                   for name, columns in (("t", ("v", "i")), ("s", ("k", "d")), ("u", ("e",))))
    nodes = [Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None) for t in tables]
    if rewrite:
        nodes.append(Join("rhs", "s", "u", "inner", (JoinKey("d", "e"),), boolean(True)))
    else:
        nodes.append(Join("cross", "s", "u", "cross", (), boolean(True)))
        nodes.append(Filter("rhs", "cross", Expr("eq", (col("d"), col("e")))))
    if kind == "left":
        if keys:
            nodes.append(Aggregate("unique", "rhs", keys, (), "undefined", False))
        nodes.append(Project("indicator", nodes[-1].id, (
            Projection("k", col("k")), Projection("present", boolean(marker))), False))
    nodes.append(Join("probe", "t", nodes[-1].id, kind, (JoinKey("i", "k", equal_nulls),), boolean(True)))
    if kind == "left":
        nodes.append(Filter("matched", "probe", col("present")))
    mean = AggregateTrait("v", "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE)
    nodes.append(Aggregate("result", nodes[-1].id, ("i",), (mean,), "undefined", False))
    return Snapshot(tables, Plan(tuple(nodes), "result", ("i", "mean"), ()), semantic_mode=BINARY64_SEMANTIC_MODE)


def change(snapshot, key, **fields):
    nodes = tuple(replace(n, **fields) if n.id == key else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))


class LookupReductionTest(unittest.TestCase):
    def test_logical_proof_both_directions(self):
        for kind, equal_nulls in product(("left", "left_semi", "left_anti"), (False, True)):
            pair = [lookup_plan(kind, rewrite=r, equal_nulls=equal_nulls) for r in (False, True)]
            for a, b in permutations(pair):
                with self.subTest(kind=kind, nulls=equal_nulls, before=a.plan.nodes[3].kind):
                    proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
                    self.assertIsNotNone(proof)
                    self.assertEqual(proof.proof_method, "logical_lookup_reduction")

    def test_grouping_must_prevent_two_live_matches(self):
        for keys in ((), ("k", "d")):
            a, b = [ValidatedPlan(lookup_plan("left", rewrite=r, keys=keys)) for r in (False, True)]
            self.assertFalse(matching_lookup_reductions(a, b, 10**18))

    def test_two_lookups_require_separate_bag_proofs_and_private_inputs(self):
        def chain(rewrite, *, shared=False, changed=False):
            s = lookup_plan("left", rewrite=rewrite)
            scan = s.plan.nodes[1]
            use = scan if shared else replace(scan, id="other")
            semi = Join("semi", "t", use.id, "left_semi", (JoinKey("i", "d" if changed else "k"),), boolean(True))
            nodes = s.plan.nodes[:3] + (() if shared else (use,)) + (semi,) + s.plan.nodes[3:]
            return ValidatedPlan(change(replace(s, plan=replace(s.plan, nodes=nodes)), "probe", left=semi.id))

        self.assertTrue(matching_lookup_reductions(chain(False), chain(True), 10**18))
        self.assertFalse(matching_lookup_reductions(chain(False), chain(True, changed=True), 10**18))
        self.assertFalse(matching_lookup_reductions(chain(False, shared=True), chain(True, shared=True), 10**18))

    def test_changed_lookups_and_surrounding_operators(self):
        before = ValidatedPlan(lookup_plan("left", rewrite=False))
        after = lookup_plan("left", rewrite=True)
        for changed in (
            lookup_plan("left", rewrite=True, marker=False),
            lookup_plan("left", rewrite=True, equal_nulls=True),
            change(after, "rhs", keys=(JoinKey("k", "e"),)),
            change(after, "probe", predicate=boolean(False)),
            change(after, "t", predicate=boolean(False)),
            change(after, "matched", predicate=boolean(True)),
            change(after, "result", aggregates=(replace(after.plan.nodes[-1].aggregates[0], input="i"),)),
        ):
            self.assertFalse(matching_lookup_reductions(before, ValidatedPlan(changed), 10**18))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_row_evaluator_cross_check(self):
        for kind in ("left", "left_semi", "left_anti"):
            before, after = [lookup_plan(kind, rewrite=r) for r in (False, True)]
            broken = change(after, "rhs", predicate=boolean(False))
            for pair, expected in ((after, "VERIFIED_BOUNDED"), (broken, "COUNTEREXAMPLE")):
                problem = build_logical_kernel_problem_for_tests(before, pair, 1, 10000)
                self.assertEqual(solve(problem, SOLVER, 1, 10000).status, expected)

    def test_reference_stream_under_every_permutation(self):
        # Compare live occurrences in order, including repeated left keys,
        # unmatched rows and nullable keys. A general left join fails this test.
        left = (None, 1, 0, 1)

        def emissions(kind, right, nulls):
            conditions = tuple(tuple(smt.TRUE if l == r and (l is not None or nulls) else smt.FALSE
                                     for r, _ in right) for l in left)
            rows = join.reference_rows(join.shape(kind), (smt.TRUE,) * len(left), (smt.TRUE,) * len(right), conditions)
            return tuple((e.left, "missing" if e.right is None else right[e.right]) for e in rows if e.present == smt.TRUE)

        for kind, nulls in product(("left", "left_semi", "left_anti"), (False, True)):
            right = ((None, "n"), (1, "x"), (2, "y"))
            if kind != "left":
                right += ((1, "z"),)
            expected = emissions(kind, right, nulls)
            for order in permutations(right):
                self.assertEqual(emissions(kind, order, nulls), expected)
        duplicate = ((1, "first"), (1, "second"))
        self.assertNotEqual(emissions("left", duplicate, False), emissions("left", duplicate[::-1], False))
