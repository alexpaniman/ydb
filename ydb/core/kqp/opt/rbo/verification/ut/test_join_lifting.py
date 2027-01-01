"""Cross-check the small-support argument with original, unreduced plans."""

import unittest
from dataclasses import replace
from itertools import product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, join, join_lifting
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, Column, Expr, Filter, Join, JoinKey, Limit, MarkJoin, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.methods import Method
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_transformation_pair_problem, solve
from .test_full_join import TRUE, column, pair
from .test_join import SOLVER


FALSE = replace(TRUE, value=False)
LIMIT = Expr("literal", result_type="Uint64", nullable=False, value=2)
LARGE = 10**18


def basic(kind="left", predicate=TRUE, *, keyed=True):
    tables = tuple(Table(t, (Column("x", "Int64", True),), ()) for t in ("L", "R"))
    a = Scan("a", "L", (ScanColumn("x", "a"),), None, None)
    b = Scan("b", "R", (ScanColumn("x", "b"),), None, None)
    keys = (JoinKey("a", "b"),) if keyed and kind != "cross" else ()
    root = Join("j", a.id, b.id, kind, keys, predicate)
    output = ("b",) if kind in {"right_semi", "right_anti"} else ("a",)
    return Snapshot(tables, Plan((a, b, root), root.id, output, ()), unordered_result=True)


def changed(snapshot, *nodes):
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes, root=nodes[-1].id))


def domain(dtype, *, condition="eq", equal_nulls=True):
    """Use a fresh scan to supply the keys used by a correlated membership test."""
    snapshot = basic("left_semi")
    tables = tuple(replace(t, columns=(Column("x", dtype, True),)) for t in snapshot.tables)
    a, b, probe = snapshot.plan.nodes
    copy = replace(a, id="copy", columns=(ScanColumn("x", "d"),))
    groups = Aggregate("groups", copy.id, ("d",), (), "undefined", False)
    test = Expr(condition, (column("d"), column("b")))
    matches = Join("matches", groups.id, b.id, "inner", (), test)
    link = Expr("eq", (column("a"), column("d")), null_safe=equal_nulls)
    node = replace(probe, right=matches.id, keys=(), predicate=link)
    mode = floating.SEMANTIC_MODE if dtype in {"Float", "Double"} else None
    return changed(replace(snapshot, tables=tables, semantic_mode=mode), a, copy, groups, b, matches, node)


def certify(a, b):
    return join_lifting.certify((ValidatedPlan(a), ValidatedPlan(b)))


class JoinSupportTest(unittest.TestCase):
    def compare(self, a, b, bound, *, explicit=False):
        problem = build_transformation_pair_problem(
            a, b, bound, 5000, observation_snapshot=a, explicit_rows=explicit)
        result = solve(problem, SOLVER, bound, 5000)
        return problem, result

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_one_match_can_hide_a_lost_duplicate(self):
        # The probe always appears at least once with LEFT JOIN. A second
        # matching R occurrence is observable even when we hide R's columns.
        a, b = basic(), basic(predicate=FALSE, keyed=False)
        _, small = self.compare(a, b, 1, explicit=True)
        self.assertEqual(small.status, "VERIFIED_BOUNDED")
        for bound, explicit in [(2, False), (3, True), (LARGE, False)]:
            p, r = self.compare(a, b, bound, explicit=explicit)
            self.assertEqual(r.status, "COUNTEREXAMPLE")
            self.assertGreaterEqual(len(r.witness["R"]), 2)
            if bound == LARGE:
                self.assertEqual(len(r.witness["R"]), 2)
                self.assertIs(p.method, Method.JOIN_SUPPORT)
                self.assertFalse(p.semantic_proof)
                self.assertFalse(p.unconditional_certificate)
                evidence = p.evidence.to_json()
                self.assertEqual(evidence["origin"], "reduction_and_smt")
                self.assertEqual(evidence["solver_row_bound"], 2)
                self.assertEqual(evidence["bounds"]["row_bound"], LARGE)
                self.assertEqual(evidence["residual_obligations"], [{"name": "semantic_mismatch"}])
            else:
                self.assertIsNone(p.method)
        # Per-table bounds survive reduction. A unique match is harmless.
        p, r = self.compare(a, b, TableRowBounds(LARGE, {"R": 1}))
        self.assertEqual(r.status, "VERIFIED_BOUNDED")
        self.assertEqual(len(p.witness["R"]), 1)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_each_join_kind_can_be_compared_with_explicit_rows(self):
        for kind in join.SHAPES:
            a = basic(kind)
            b = basic(kind, FALSE, keyed=False) if kind != "cross" else basic("inner")
            with self.subTest(kind=kind):
                self.assertIsNotNone(certify(a, b))
                _, small = self.compare(a, b, 3, explicit=True)
                p, large = self.compare(a, b, LARGE)
                self.assertIs(p.method, Method.JOIN_SUPPORT)
                self.assertEqual(large.status, "COUNTEREXAMPLE")
                self.assertEqual(large.status, small.status)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_one_boolean_decision_per_probe(self):
        source = basic("left_semi")
        a, b, node = source.plan.nodes
        mark = MarkJoin("mark", a.id, b.id, node.keys, (), "found")
        guarded = changed(source, a, b, mark, Filter("probe", mark.id, column("found")))
        self.assertIsNotNone(certify(source, guarded))
        for bound in (3, LARGE):
            _, r = self.compare(source, guarded, bound, explicit=bound == 3)
            self.assertEqual(r.status, "VERIFIED_BOUNDED")
        membership = replace(mark, keys=(), mark_keys=node.keys)
        self.assertIsNone(certify(source, changed(guarded, a, b, membership, guarded.plan.nodes[-1])))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_reattachment_requires_a_unique_key_even_when_the_payload_is_hidden(self):
        before, after = pair(equal_nulls=True, substitute_default=True)
        self.assertEqual(certify(before, after).after.form, "reattached_full")
        p, r = self.compare(before, after, LARGE)
        self.assertIs(p.method, Method.JOIN_SUPPORT)
        self.assertEqual(r.status, "COUNTEREXAMPLE")
        self.assertIsNone(certify(*pair(key=("id", "k"))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_domain_representative_must_be_irrelevant(self):
        for dtype in ("Int64", "Float", "Double"):
            after = domain(dtype)
            a, copy, groups, b, _, _ = after.plan.nodes
            direct = Join("direct", a.id, b.id, "left_semi", (), Expr("eq", (column("a"), column("b"))))
            before = changed(after, a, b, direct)
            with self.subTest(dtype=dtype):
                self.assertEqual(certify(before, after).after.form, "domain_left_semi")
                p, r = self.compare(before, after, LARGE)
                self.assertEqual(r.status, "VERIFIED_BOUNDED")
                self.assertIn(p.method, {Method.JOIN_SUPPORT, Method.BAG})
                self.assertIsNone(certify(before, domain(dtype, equal_nulls=False)))
                filtered_copy = replace(copy, predicate=FALSE)
                self.assertIsNone(certify(before, changed(after, a, filtered_copy, groups, b, *after.plan.nodes[-2:])))
        # Restrict the representative rule to the two reviewed consumers.
        self.assertIsNone(certify(before, domain("Double", condition="gt")))

    def test_rejects_nonlocal_or_fallible_operations(self):
        s = basic()
        a, b, j = s.plan.nodes
        for other in (
            changed(s, a, replace(b, table=a.table), j),
            changed(s, a, b, j, Aggregate("g", j.id, ("a",), (), "undefined", False)),
            changed(s, a, b, j, Limit("cap", j.id, LIMIT, None, "undefined")),
            changed(s, a, b, j, Project("map", j.id, (
                Projection("a", column("a"), error_on_null=True, require_total=True),
            ), False)),
        ):
            with self.subTest(node=other.plan.root):
                self.assertIsNone(certify(s, other))

    def test_all_four_neighbor_patterns_are_fixed_by_subsets_of_size_two(self):
        # Independent finite oracle for one fixed probe occurrence and one
        # visible result tuple. A leaf may contribute a pair, and the probe
        # can survive with or without matches. Forget the predicates.
        subsets = sorted(range(16), key=int.bit_count)
        short = sum(s.bit_count() <= 2 for s in subsets)
        fingerprints = {}
        for neighbors, pairs, empty, hit in product(range(16), range(16), range(2), range(2)):
            counts = tuple((pairs & s).bit_count() + (hit if neighbors & s else empty) for s in subsets)
            self.assertEqual(fingerprints.setdefault(counts[:short], counts), counts)
        # If three independent membership bits were admitted, their AND
        # would agree with false on all two-row inputs and differ on three.
        self.assertFalse(any(s & 7 == 7 for s in subsets[:short]))
        self.assertTrue(any(s & 7 == 7 for s in subsets[short:]))
