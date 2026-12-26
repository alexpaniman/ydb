"""Replay changed right inputs underneath a rounded logical AVG."""

import unittest
from dataclasses import replace
from itertools import permutations, product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import join, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Join, JoinKey, MarkJoin, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_reduction import matching_lookup_reductions
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER
from .test_logical_congruence import lateral_exists_pair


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
    group = (JoinKey("i", "k", equal_nulls),)
    if kind in {"exists", "in"}:
        comparisons = (JoinKey("v", "d"),) if kind == "in" else ()
        nodes.append(MarkJoin("probe", "t", nodes[-1].id, group, comparisons, "present"))
    else:
        nodes.append(Join("probe", "t", nodes[-1].id, kind, group, boolean(True)))
    if kind in {"left", "exists", "in"}:
        nodes.append(Filter("matched", "probe", col("present")))
    mean = AggregateTrait("v", "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE)
    nodes.append(Aggregate("result", nodes[-1].id, ("i",), (mean,), "undefined", False))
    return Snapshot(tables, Plan(tuple(nodes), "result", ("i", "mean"), ()), semantic_mode=BINARY64_SEMANTIC_MODE)


def change(snapshot, key, **fields):
    nodes = tuple(replace(n, **fields) if n.id == key else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))


def decorrelated_average():
    """Compare distinct probes of their own domain with all inner keys, including NULL."""
    _, lateral = lateral_exists_pair()
    nodes = lateral.plan.node_map()
    mean = AggregateTrait("outer.z", "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE)
    group = Aggregate("avg", lateral.plan.root, ("outer.x",), (mean,), "undefined", False)
    plan = replace(lateral.plan, nodes=(*lateral.plan.nodes, group), root=group.id, output=("outer.x", "mean"))
    before = replace(lateral, plan=plan, semantic_mode=BINARY64_SEMANTIC_MODE)
    hits = replace(nodes["hits"], input="inner_scan", keys=("inner.x",))
    marker = Project("flags", hits.id, (Projection("seen", boolean(True)), Projection("alias", col("inner.x"))), False)
    probe = replace(nodes["lookup"], right=marker.id, keys=(JoinKey("outer.x", "alias"),))
    after = (nodes["outer_scan"], nodes["inner_scan"], hits, marker, probe, nodes["main_filter"], group)
    return before, replace(before, plan=replace(plan, nodes=after))


class LookupReductionTest(unittest.TestCase):
    def test_logical_proof_both_directions(self):
        for kind, equal_nulls in product(("left", "left_semi", "left_anti"), (False, True)):
            pair = [lookup_plan(kind, rewrite=r, equal_nulls=equal_nulls) for r in (False, True)]
            for a, b in permutations(pair):
                with self.subTest(kind=kind, nulls=equal_nulls, before=a.plan.nodes[3].kind):
                    proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
                    self.assertIsNotNone(proof)
                    self.assertEqual(proof.proof_method, "logical_lookup_reduction")

    def test_mark_comparisons_and_group_null_modes_stay_separate(self):
        for kind in ("exists", "in"):
            a, b = [lookup_plan(kind, rewrite=r) for r in (False, True)]
            source = ValidatedPlan(a)
            self.assertTrue(matching_lookup_reductions(source, ValidatedPlan(b), 10**18))
            for altered in (
                change(b, "probe", keys=(JoinKey("i", "k", True),)),
                change(b, "probe", keys=(JoinKey("i", "d"),)),
                change(b, "probe", keys=(JoinKey("v", "d"),), mark_keys=(JoinKey("i", "k"),)),
                change(b, "probe", mark_keys=() if kind == "in" else (JoinKey("v", "d"),)),
            ):
                self.assertFalse(matching_lookup_reductions(source, ValidatedPlan(altered), 10**18))

    def test_grouping_must_prevent_two_live_matches(self):
        for keys in ((), ("k", "d")):
            a, b = [ValidatedPlan(lookup_plan("left", rewrite=r, keys=keys)) for r in (False, True)]
            self.assertFalse(matching_lookup_reductions(a, b, 10**18))

    def test_domain_expansion_preserves_only_the_requested_keys(self):
        before, after = decorrelated_average()
        for a, b in ((before, after), (after, before)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_lookup_reduction")
        # A domain built from a different column or a filtered copy can
        # omit a key reached by the original left input.
        empty = Filter("empty", "outer_scan", boolean(False))
        filtered = change(before, "names", input=empty.id)
        filtered = replace(filtered, plan=replace(filtered.plan, nodes=(*filtered.plan.nodes, empty)))
        where = before.plan.node_map()["where"].predicate
        for altered in (
            filtered,
            change(before, "names", columns=(Projection("d", col("outer.z")),)),
            change(before, "where", predicate=replace(where, null_safe=True)),
            change(before, "where", predicate=Expr("and", (where, boolean(False)))),
            change(before, "lookup", keys=(JoinKey("outer.x", "key", True),)),
        ):
            for a, b in ((altered, after), (after, altered)):
                self.assertFalse(matching_lookup_reductions(ValidatedPlan(a), ValidatedPlan(b), 10**18))

    def test_null_safe_probe_can_observe_a_null_key(self):
        _, after = decorrelated_average()
        filtered = change(after, "inner_scan", predicate=Expr("eq", (col("inner.x"), col("inner.x"))))
        self.assertTrue(matching_lookup_reductions(ValidatedPlan(after), ValidatedPlan(filtered), 10**18))
        keys = (JoinKey("outer.x", "alias", True),)
        a, b = [change(s, "lookup", keys=keys) for s in (after, filtered)]
        self.assertFalse(matching_lookup_reductions(ValidatedPlan(a), ValidatedPlan(b), 10**18))
        if SOLVER:
            raw = build_logical_kernel_problem_for_tests(a, b, 1, 10000)
            self.assertEqual(solve(raw, SOLVER, 1, 10000).status, "COUNTEREXAMPLE")

    def test_renamed_marker_must_reach_the_same_consumer(self):
        _, after = decorrelated_average()
        flags = after.plan.node_map()["flags"]
        # Two Bool payloads of exactly the same type. A copy of the
        # other field must not stand in for the one used by the filter.
        pair = change(after, "flags", columns=(*flags.columns, Projection("unused", boolean(False))))
        renamed = change(pair, "flags", columns=(
            Projection("hit", boolean(True)), flags.columns[1], Projection("unused", boolean(False))))
        condition = after.plan.node_map()["main_filter"].predicate
        for field in ("hit", "unused"):
            expr = replace(condition, args=(col(field), *condition.args[1:]))
            other = change(renamed, "main_filter", predicate=expr)
            self.assertEqual(matching_lookup_reductions(ValidatedPlan(pair), ValidatedPlan(other), 10**18),
                             field == "hit")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_domain_expansion_against_independent_rows(self):
        before, after = decorrelated_average()
        wrong_key = change(before, "names", columns=(Projection("d", col("outer.z")),))
        for source, expected in ((before, "VERIFIED_BOUNDED"), (wrong_key, "COUNTEREXAMPLE")):
            raw = build_logical_kernel_problem_for_tests(source, after, 1, 10000)
            self.assertEqual(solve(raw, SOLVER, 1, 10000).status, expected)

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
            conditions = tuple(tuple(smt.TRUE if a == b and (a is not None or nulls) else smt.FALSE
                                     for b, _ in right) for a in left)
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
