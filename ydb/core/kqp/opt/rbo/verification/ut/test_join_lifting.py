"""Cross-check the small-support argument with original, unreduced plans."""

import unittest
from dataclasses import replace
from itertools import product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, join, join_lifting
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.existence_join import existence_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, Column, ExistsSubplan, Expr, Filter, Join, JoinKey, Limit, MarkJoin, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, Sort, SortOrder, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.methods import Method
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_congruence import probe_support_match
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


def exists_pair(dtype="Float", *, anti=False, safe=False):
    after = domain(dtype)
    a, copy, groups, b, pairs, node = after.plan.nodes
    test = Expr("eq", (column("a"), column("b")), null_safe=safe)
    keep = Filter("keep", a.id, Expr("not", (column("hit"),)) if anti else column("hit"))
    call = ExistsSubplan("hit", b.id, test, ("a",), (keep.id,))
    before = replace(after, plan=Plan((a, b, keep), keep.id, ("a",), (call,)))
    pairs = replace(pairs, predicate=replace(pairs.predicate, null_safe=safe))
    node = replace(node, kind="left_anti" if anti else "left_semi")
    return before, changed(after, a, copy, groups, b, pairs, node)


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
        using_in = changed(guarded, a, b, membership, guarded.plan.nodes[-1])
        self.assertEqual(certify(source, using_in).after.form, "in_mark")
        for bound in (3, LARGE):
            _, r = self.compare(source, using_in, bound, explicit=bound == 3)
            self.assertEqual(r.status, "VERIFIED_BOUNDED")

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

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_domain_proof_and_independent_rows_cover_both_polarities(self):
        for dtype, anti in product(("Int64", "Float", "Double"), (False, True)):
            before, after = exists_pair(dtype, anti=anti)
            with self.subTest(dtype=dtype, anti=anti):
                match = existence_match(ValidatedPlan(before), ValidatedPlan(after))
                self.assertEqual(match.check.rule, "existence_join")
                proof, result = self.compare(before, after, LARGE)
                self.assertIs(proof.method, Method.BAG)
                self.assertEqual(result.status, "VERIFIED_BOUNDED")
                _, reference = self.compare(before, after, 2, explicit=True)
                self.assertEqual(reference.status, result.status)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_the_set_of_matching_keys_matters_to_a_probe(self):
        rank = Expr("window_row_number", result_type="Uint64", nullable=False,
                    partition_by=("b",), order_by=(SortOrder("b", True, True),),
                    window_frame="rows_unbounded_preceding_current_row",
                    window_name="ordinal", execution_order=0)

        def prefix(number=rank, count=1):
            window = Project("numbered", b.id, (Projection("b", column("b")), Projection("i", number)),
                             ordered=False, logical_window=True)
            kept = Filter("prefix", window.id, Expr("lte", (column("i"), replace(LIMIT, value=count))))
            return changed(before, a, b, window, kept, replace(probe, right=kept.id))

        for kind in ("left_semi", "left_anti"):
            before = basic(kind)
            a, b, probe = before.plan.nodes
            keys = Aggregate("keys", b.id, ("b",), (), "undefined", False)
            unique = changed(before, a, b, keys, replace(probe, right=keys.id))
            for after, valid in ((unique, True), (prefix(), True), (prefix(count=0), False),
                                 (prefix(replace(rank, partition_by=())), False)):
                with self.subTest(kind=kind, right=after.plan.nodes[-1].right, valid=valid):
                    target = ValidatedPlan(after)
                    support = probe_support_match(ValidatedPlan(before), after, target.schemas, LARGE)
                    self.assertEqual(support is not None, valid)
                    for x, y in ((before, after), (after, before)):
                        proof = build_transformation_pair_problem(x, y, LARGE, observation_snapshot=x,
                                                                  structural_only=True)
                        self.assertEqual(proof is not None, valid)
                    _, result = self.compare(before, after, 2, explicit=True)
                    self.assertEqual(result.status, "VERIFIED_BOUNDED" if valid else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_every_domain_guard_matters(self):
        before, after = exists_pair(safe=True)
        a, copy, groups, b, pairs, node = after.plan.nodes
        mutations = (
            ("missing domain key", replace(copy, predicate=FALSE)),
            ("wrong polarity", replace(node, kind="left_anti")),
            ("NULL link", replace(node, predicate=replace(node.predicate, null_safe=False))),
            ("wrong inner binding", replace(pairs, predicate=Expr("eq", (column("d"), column("d")), null_safe=True))),
            ("changed match", replace(pairs, predicate=FALSE)),
        )
        for name, mutant in mutations:
            with self.subTest(name=name):
                other = changed(after, *(mutant if n.id == mutant.id else n for n in after.plan.nodes))
                self.assertIsNone(existence_match(ValidatedPlan(before), ValidatedPlan(other)))
                _, result = self.compare(before, other, 1, explicit=True)
                self.assertEqual(result.status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_peer_invariance_does_not_authorize_matching_nan(self):
        before, after = exists_pair()
        tables = tuple(replace(t, columns=(Column("x", "Float", False),)) for t in before.tables)
        before = replace(before, tables=tables)
        *inputs, pairs, node = after.plan.nodes
        after = changed(replace(after, tables=tables), *inputs,
                        replace(pairs, predicate=replace(pairs.predicate, null_safe=True)), node)
        self.assertIsNone(existence_match(ValidatedPlan(before), ValidatedPlan(after)))
        for bound, explicit in ((1, True), (LARGE, False)):
            _, result = self.compare(before, after, bound, explicit=explicit)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            for table in ("L", "R"):
                self.assertTrue(any((int(r["x"]["bits"], 16) & 0x7fffffff) > 0x7f800000 for r in result.witness[table]))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_grouped_exists_under_an_ordered_offset_keeps_the_whole_page(self):
        source, _ = exists_pair("Int64")
        a, b, where = source.plan.nodes
        call, = source.plan.subplans
        call = replace(call, predicate=replace(call.predicate, args=call.predicate.args[::-1]))
        source = replace(source, plan=replace(source.plan, subplans=(call,)), unordered_result=False)
        direct = replace(basic("left_semi"), unordered_result=False)
        one = replace(LIMIT, value=1)

        def page(s, cap):
            unique = Aggregate("groups", s.plan.root, ("a",), (), "undefined", False)
            top = Sort("sorted", unique.id, (SortOrder("a", False, False),), cap, "undefined")
            take = Limit("page", top.id, one, one, "undefined")
            outer = Sort("output", take.id, (SortOrder("a", True, True),), None, "undefined")
            return changed(s, *s.plan.nodes, unique, top, take, outer)

        original = page(source, None)
        for cap in (LIMIT, one):
            candidate = page(direct, cap)
            match = existence_match(ValidatedPlan(original), ValidatedPlan(candidate))
            self.assertEqual(match is not None, cap == LIMIT)
            _, reference = self.compare(original, candidate, 2, explicit=True)
            self.assertEqual(reference.status, "VERIFIED_BOUNDED" if cap == LIMIT else "COUNTEREXAMPLE")
        proof, result = self.compare(original, page(direct, LIMIT), LARGE)
        self.assertEqual(result.status, "VERIFIED_BOUNDED")
        self.assertEqual(proof.observation_kind, "sequence")

    def test_all_four_neighbor_patterns_are_fixed_by_subsets_of_size_two(self):
        # Independent finite oracle for one fixed probe occurrence and one
        # visible result tuple. A leaf may contribute a pair, and the probe
        # can survive with or without matches. Forget the predicates.
        subsets = sorted(range(16), key=int.bit_count)
        short = sum(s.bit_count() <= 2 for s in subsets)
        fingerprints = {}
        # An arbitrary consumer can observe TRUE, UNKNOWN and FALSE in
        # any way. TRUE also wins when the subset includes UNKNOWN.
        for yes, unknown, pairs, weights in product(range(16), range(16), range(16), range(8)):
            if yes & unknown:
                continue
            def contribution(s):
                result = 2 if yes & s else 1 if unknown & s else 0
                return (pairs & s).bit_count() + ((weights >> result) & 1)

            counts = tuple(map(contribution, subsets))
            self.assertEqual(fingerprints.setdefault(counts[:short], counts), counts)
        # If three independent membership bits were admitted, their AND
        # would agree with false on all two-row inputs and differ on three.
        self.assertFalse(any(s & 7 == 7 for s in subsets[:short]))
        self.assertTrue(any(s & 7 == 7 for s in subsets[short:]))
