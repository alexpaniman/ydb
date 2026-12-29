"""Cross-check singleton SMT against evaluation of the original multi-row plans."""
from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Limit, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, Sort, SortOrder, Stage, StageEdge, StageGraph, StageOutput, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.methods import Method
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.native_context import ArchiveProof, NativeContextCheck
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.row_lifting import bag_shape, ordered_shape
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    VerificationError, build_problem, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER


def col(name):
    return Expr("column", column=name)


def count(n):
    return Expr("literal", result_type="Uint64", nullable=False, value=n)


def plan(steps, *, kind="gt", value=10, pushed=False):
    table = Table("items", (Column("x", "Int32", True), Column("y", "Int32", False)), ())
    predicate = Expr(kind, (col("x"), Expr("literal", result_type="Int32", value=value, nullable=False)))
    scan = Scan("s", table.name, (ScanColumn("x", "x"), ScanColumn("y", "y")), predicate if pushed else None, None)
    nodes = [scan]
    output = "x"
    for step in steps:
        key, src = f"n{len(nodes)}", nodes[-1].id
        if step == "filter":
            node = Filter(key, src, predicate)
        elif step == "alias":
            node = Project(key, src, (Projection("copy", col(output)),), False)
            output = "copy"
        elif step == "distinct":
            trait = AggregateTrait(output, "distinct", "value", "Int32", True, False, False)
            node = Aggregate(key, src, (output,), (trait,), "undefined", True)
            output = "value"
        elif step in ("group", "hidden"):
            keys = (output,) if step == "group" else (output, "y")
            node = Aggregate(key, src, keys, (), "undefined", False)
        else:
            node = Limit(key, src, count(step), None, "undefined")
        nodes.append(node)
    nodes.append(Project("out", nodes[-1].id, (Projection("result", col(output)),), False))
    return Snapshot((table,), Plan(tuple(nodes), "out", ("result",), ()), unordered_result=True)


def ordered(*, pushed=False, threshold=11, key="x", ascending=True, nulls_first=True, cap=2, staged=False):
    source = plan(() if pushed else ("filter",), kind="gte" if pushed else "gt",
                  value=threshold if pushed else 10, pushed=pushed)
    *body, out = source.plan.nodes
    order = (SortOrder(key, ascending, nulls_first),)
    top = Sort("sorted", body[-1].id, order, count(cap) if pushed else None, "undefined")
    take = Limit("take", top.id, count(cap), None, "undefined")
    graph = None
    if staged:
        body[0] = replace(body[0], storage="column")
        top = replace(top, phase="intermediate")
        take = replace(take, phase="final")
        stages = (
            Stage("src", (body[0].id, top.id), (), (StageOutput(0, top.id),), "column"),
            Stage("out", (take.id, out.id), (top.id,), (StageOutput(0, out.id),), None),
        )
        merge = StageEdge("m", "src", "out", 0, 0, 0, "merge", order=order)
        graph = StageGraph("out", stages, (merge,))
    nodes = (*body, top) if pushed and not staged else (*body, top, take)
    nodes += (replace(out, input=nodes[-1].id, ordered=True),)
    return replace(source, plan=replace(source.plan, nodes=nodes), unordered_result=False, stage_graph=graph)


def staged_distinct(*, threshold=11, mapped=False, local=2, global_limit=2):
    """Filter at the scan, merge local DISTINCT sets, then gather a prefix."""
    source = plan(("distinct", global_limit), kind="gte", value=threshold, pushed=True)
    scan, group, take, out = source.plan.nodes
    scan = replace(scan, storage="column")
    trait, = group.aggregates
    partial = replace(group, id="partial", phase="intermediate",
                      aggregates=(replace(trait, output="key"),))
    final = replace(group, input=partial.id, keys=("key",), phase="final",
                    aggregates=(replace(trait, input="key"),))
    prefix = replace(take, id="local", count=count(local), phase="final")
    take = replace(take, input=prefix.id, phase="final")
    stages = (
        Stage("src", (scan.id, partial.id), (), (StageOutput(0, partial.id),), "column"),
        Stage("keys", (final.id, prefix.id), (partial.id,), (StageOutput(0, prefix.id),), None),
        Stage("out", (take.id, out.id), (prefix.id,), (StageOutput(0, out.id),), None),
    )
    partition = StageEdge("group", "src", "keys", 0, 0, 0, "hash_shuffle", ("key",), "HashV2", False)
    if mapped:
        partition = StageEdge("group", "src", "keys", 0, 0, 0, "map")
    gather = StageEdge("cap", "keys", "out", 0, 0, 0, "union_all", parallel=False)
    return replace(source, plan=replace(source.plan, nodes=(scan, partial, final, prefix, take, out)),
                   stage_graph=StageGraph("out", stages, (partition, gather)))


@unittest.skipUnless(SOLVER, "requires Z3")
class RowLiftingTest(unittest.TestCase):
    def compare(self, a, b, bound, *, explicit=False):
        problem = build_transformation_pair_problem(
            a, b, bound, 5000, observation_snapshot=a, explicit_rows=explicit)
        result = solve(problem, SOLVER, bound, 5000)
        return problem, result

    def test_equivalent_and_changed_filters_through_distinct_and_take(self):
        for suffix, other in [
            ((1,), (1,)), (("group",), ("distinct",)),
            (("distinct", "alias", 2), ("group", 2)), (("group", 1), ("distinct", 1)),
        ]:
            left = plan(("filter", *suffix))
            for threshold, expected in ((11, "VERIFIED_BOUNDED"), (10, "COUNTEREXAMPLE")):
                right = plan(other, kind="gte", value=threshold, pushed=True)
                with self.subTest(suffix=suffix, threshold=threshold):
                    problem, result = self.compare(left, right, 10**18)
                    self.assertEqual(problem.proof_method, "single_row_bag_smt")
                    evidence = problem.evidence.to_json()
                    self.assertEqual(evidence["origin"], "reduction_and_smt")
                    self.assertEqual(evidence["solver_row_bound"], 1)
                    self.assertEqual(evidence["bounds"]["row_bound"], 10**18)
                    self.assertEqual(evidence["residual_obligations"], [{"name": "semantic_mismatch"}])
                    self.assertEqual(len(problem.witness["items"]), 1)
                    self.assertEqual(result.status, expected)
                    if threshold == 10:
                        self.assertEqual([r["x"] for r in result.witness["items"]], [10])
                    for cap in (2, 3):
                        problem, direct = self.compare(left, right, cap, explicit=True)
                        self.assertIsNone(problem.proof_method)
                        self.assertEqual(problem.evidence.origin, "symbolic_rows")
                        self.assertEqual(direct.status, expected)

    def test_visible_order_prefix_and_merge_match_explicit_rows(self):
        for staged in (False, True):
            for threshold, expected in ((11, "VERIFIED_BOUNDED"), (10, "COUNTEREXAMPLE")):
                before, after = ordered(), ordered(pushed=True, threshold=threshold, staged=staged)
                for n in (2, 10**18):
                    with self.subTest(staged=staged, threshold=threshold, rows=n):
                        if staged:
                            problem = build_problem(before, after, n, 5000, use_physical_congruence=True, explicit_rows=n == 2)
                            result = solve(problem, SOLVER, n, 5000)
                        else:
                            problem, result = self.compare(before, after, n, explicit=n == 2)
                        self.assertEqual(problem.proof_method, None if n == 2 else "single_row_ordered_smt")
                        self.assertEqual(len(problem.witness["items"]), 2 if n == 2 else 1)
                        self.assertEqual(result.status, expected)

    def test_order_changes_need_two_rows(self):
        a = ordered()
        for change in (dict(ascending=False), dict(cap=1), dict(key="y")):
            b = ordered(**change)
            with self.subTest(change=change):
                self.assertEqual(self.compare(a, b, 1, explicit=True)[1].status, "VERIFIED_BOUNDED")
                problem, result = self.compare(a, b, 2)
                self.assertNotEqual(problem.proof_method, "single_row_ordered_smt")
                self.assertEqual(result.status, "COUNTEREXAMPLE")

    def test_merge_cannot_restore_an_undersized_local_prefix(self):
        a = ordered()
        b = ordered(pushed=True, staged=True)
        scan, top, take, out = b.plan.nodes
        b = replace(b, plan=replace(b.plan, nodes=(scan, replace(top, limit=count(1)), take, out)))
        for n, status in ((1, "VERIFIED_BOUNDED"), (2, "COUNTEREXAMPLE")):
            problem = build_problem(a, b, n, 5000, use_physical_congruence=True)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(solve(problem, SOLVER, n, 5000).status, status)

    def test_ordered_shape_requires_visible_keys_and_total_row_maps(self):
        a = ordered()
        self.assertNotEqual(ordered_shape(a), ordered_shape(ordered(nulls_first=False)))
        self.assertIsNone(ordered_shape(ordered(key="y")))
        scan, predicate, sort, take, out = a.plan.nodes
        checked = replace(out, columns=(replace(out.columns[0], error_on_null=True),))
        for nodes in (
            (scan, predicate, sort, replace(take, offset=count(1)), out),
            (scan, predicate, sort, replace(take, count=count(0)), out),
            (scan, predicate, sort, take, checked),
            (scan, replace(sort, input=scan.id), take, replace(predicate, input=take.id), replace(out, input=predicate.id)),
            (scan, predicate, replace(take, input=predicate.id), replace(sort, input=take.id), replace(out, input=sort.id)),
        ):
            self.assertIsNone(ordered_shape(replace(a, plan=replace(a.plan, nodes=nodes))))

    def test_physical_singleton_compares_the_original_stage_routes(self):
        before = plan(("filter", "distinct", 2))
        for threshold, expected in ((11, "VERIFIED_BOUNDED"), (10, "COUNTEREXAMPLE")):
            after = staged_distinct(threshold=threshold)
            lifted = build_problem(before, after, 10**18, 5000, use_physical_congruence=True)
            self.assertEqual(lifted.proof_method, "single_row_bag_smt")
            self.assertEqual(len(lifted.witness["items"]), 1)
            result = solve(lifted, SOLVER, 10**18, 5000)
            self.assertEqual(result.status, expected)
            if threshold == 10:
                self.assertEqual([r["x"] for r in result.witness["items"]], [10])
            full = build_problem(before, after, 2, 5000)
            self.assertIsNone(full.proof_method)
            self.assertEqual(solve(full, SOLVER, 2, 5000).status, expected)

    def test_singleton_misses_bad_partitioning_and_small_limit(self):
        before = plan(("filter", "distinct", 2))
        for kw in (dict(mapped=True), dict(local=1), dict(global_limit=1)):
            after = staged_distinct(**kw)
            with self.subTest(**kw):
                one = build_problem(before, after, 1, 5000)
                self.assertEqual(solve(one, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
                two = build_problem(before, after, 2, 5000, use_physical_congruence=True)
                self.assertIsNone(two.proof_method)
                self.assertEqual(solve(two, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    def test_caps_and_ranges_survive_the_reduction(self):
        a = plan(("filter", "distinct", 2))
        b = plan(("group", 2), kind="gte", value=10, pushed=True)
        for bound in (TableRowBounds(10**18, {"items": 0}),
                      TableRowBounds(10**18, {}, {("items", "x"): (11, 99)})):
            _, result = self.compare(a, b, bound)
            self.assertEqual(result.status, "VERIFIED_BOUNDED")

    def test_singleton_agreement_can_hide_a_real_difference(self):
        for a, b in [
            (("distinct",), ("hidden",)), (("group",), ()), ((1,), (2,)),
            (("filter", 1), (1, "filter")), (("distinct", 2), (2, "distinct")),
        ]:
            left, right = plan(a), plan(b)
            with self.subTest(a=a, b=b):
                self.assertEqual(self.compare(left, right, 1, explicit=True)[1].status, "VERIFIED_BOUNDED")
                cap = 3 if a == ("distinct", 2) else 2
                problem, result = self.compare(left, right, cap)
                self.assertNotEqual(problem.proof_method, "single_row_bag_smt")
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertEqual(self.compare(left, right, cap, explicit=True)[1].status, "COUNTEREXAMPLE")

    def test_checked_limits_and_hidden_grouping_keys_stay_out(self):
        for steps in (("hidden",), (0,), (1, "filter"), (1, "group"), (1, 1)):
            self.assertIsNone(bag_shape(plan(steps)))
        snap = plan((1,))
        scan, take, out = snap.plan.nodes
        for other in (replace(take, offset=count(1)), replace(take, ensure_at_most_one=True)):
            self.assertIsNone(bag_shape(replace(snap, plan=replace(snap.plan, nodes=(scan, other, out)))))

    def test_native_identity_still_proves_both_observations(self):
        pair = plan(("filter",))
        proof = ArchiveProof(Method.ARCHIVE_IDENTITY, "a", "a")
        check = NativeContextCheck(pair, pair, "a", "a", lambda: proof)
        for suffix in (("distinct",), (1,), ("group", 2)):
            problem = build_transformation_pair_problem(
                pair, pair, 10**18, 5000, observation_snapshot=plan(suffix),
                native_context_prover=check)
            self.assertEqual(problem.proof_method, "native_archive_identity")
            self.assertEqual(problem.observation_kind, "bag_and_sequence")


class NativeContextProofTest(unittest.TestCase):
    def setUp(self):
        self.before = plan(("filter",))
        self.after = plan(("filter",), kind="gte")
        self.anchor = plan(("distinct",))

    def build(self, check):
        return build_transformation_pair_problem(
            self.before, self.after, 2, 5000, observation_snapshot=self.anchor, native_context_prover=check)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_a_method_name_cannot_prove_changed_filters_equal(self):
        result = solve(self.build(None), SOLVER, timeout_ms=5000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness["items"][0]["x"], 10)
        for method in (Method.ARCHIVE_IDENTITY, Method.NATIVE_EXPRESSION):
            with self.subTest(method=method):
                def callback():
                    return method.code

                with self.assertRaisesRegex(VerificationError, "NativeContextCheck"):
                    self.build(callback)
                with self.assertRaisesRegex(VerificationError, "ArchiveProof"):
                    self.build(NativeContextCheck(self.before, self.after, "a", "b", callback))

    def test_foreign_pair_is_rejected_before_consulting_the_adapter(self):
        def unreachable():
            self.fail("attempted to reuse a check for other snapshots")

        for left, right in ((self.before, self.before), (self.after, self.before), (replace(self.before), self.after)):
            with self.assertRaisesRegex(VerificationError, "different snapshots"):
                self.build(NativeContextCheck(left, right, "a", "b", unreachable))

    def test_the_evidence_must_match_both_archives_in_order(self):
        for digests in (("x", "b"), ("a", "y"), ("b", "a")):
            proof = ArchiveProof(Method.NATIVE_EXPRESSION, *digests)
            with self.assertRaisesRegex(VerificationError, "different archive bytes"):
                self.build(NativeContextCheck(self.before, self.after, "a", "b", lambda: proof))
        for method in (Method.ARCHIVE_IDENTITY, Method.NATIVE_EXPRESSION):
            proof = ArchiveProof(method, "a", "a")
            with self.assertRaisesRegex(VerificationError, "identical archives"):
                self.build(NativeContextCheck(self.before, self.after, "a", "a", lambda: proof))

    def test_only_the_two_native_checks_can_produce_archive_evidence(self):
        for args in ((Method.BAG, "a", "a"), (Method.ARCHIVE_IDENTITY, "a", "b"),
                     (Method.NATIVE_EXPRESSION, "", "b"), (Method.ARCHIVE_IDENTITY, None, None)):
            with self.subTest(args=args), self.assertRaises(VerificationError):
                ArchiveProof(*args)
