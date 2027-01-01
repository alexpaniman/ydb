"""Check the support bound on SQL membership, markers and NULL statistics."""

from dataclasses import replace
from functools import reduce
from itertools import combinations, product
from operator import or_
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, join_lifting
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, InSubplan, Join, JoinKey, MarkJoin, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, SubplanOutput, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.methods import Method
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_transformation_pair_problem, replay_input, solve

from .test_boolean_lookup import change, field
from .test_join import SOLVER
from .test_join_lifting import FALSE, LARGE, TRUE


def initial(dtype="Int32", *, correlated=False):
    key = (UniqueKey(("id",), False),) if correlated else ()
    columns = (Column("id", "Int32", False), Column("v", dtype, True))
    left = Scan("l", "L", (ScanColumn("id", "k"), ScanColumn("v", "x")), None, None)
    right = Scan("r", "R", (ScanColumn("id", "g"), ScanColumn("v", "y")), None, None)
    call = InSubplan("hit", "r", SubplanOutput("x", dtype, True), SubplanOutput("y", dtype, True),
                     ("use",), True, ("k",) if correlated else (),
                     Expr("eq", (field("k"), field("g"))) if correlated else None)
    use = Project("use", "l", (Projection("answer", field("hit")),), False)
    mode = floating.SEMANTIC_MODE if dtype in {"Float", "Double"} else None
    return Snapshot((Table("L", columns, ()), Table("R", columns, key)),
                    Plan((left, right, use), use.id, ("answer",), (call,)), semantic_mode=mode, unordered_result=True)


def present(name):
    return Expr("exists", (field(name),))


def missing(name):
    return Expr("not", (present(name),))


def count(name, alias):
    return AggregateTrait(name, "count", alias, "Uint64", False, False, False)


def with_answer(source, expr, *nodes):
    result = Project("output", nodes[-1].id, (Projection("answer", expr),), False)
    return replace(source, plan=Plan((*nodes, result), result.id, ("answer",), ()))


def global_flags(source, *, reverse_priority=False):
    """Match the domain once and attach global COUNT-derived flags separately."""
    left, right, _ = source.plan.nodes
    copy = replace(left, id="copy", columns=(ScanColumn("v", "d"),))
    domain = Aggregate("domain", copy.id, ("d",), (), "undefined", False)
    pairs = Join("pairs", domain.id, right.id, "inner", (), Expr("eq", (field("d"), field("y"))))
    hits = replace(domain, id="hits", input=pairs.id)
    marker = Project("marker", hits.id, (Projection("d", field("d")), Projection("matched", TRUE)), False)
    link = Expr("eq", (field("x"), field("d")), null_safe=True)
    attach = Join("attach", left.id, marker.id, "left", (), link)

    counts = Aggregate("counts", right.id, (), (count("g", "rows"), count("y", "values")), "undefined", False)
    zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
    flags = Project("flags", counts.id, (
        Projection("some", Expr("gt", (field("rows"), zero))),
        Projection("has_null", Expr("gt", (field("rows"), field("values")))),
        Projection("raw", field("rows")),
    ), False)
    cross = Join("cross", attach.id, flags.id, "cross", (), TRUE)
    unknown = Expr("or", (field("has_null"), Expr("and", (missing("x"), field("some")))))
    null = Expr("null", result_type="Bool", nullable=True)
    if reverse_priority:
        answer = Expr("if", (unknown, null, present("matched")), result_type="Bool", nullable=True)
    else:
        answer = Expr("or", (present("matched"), Expr("and", (unknown, null))))
    return with_answer(source, answer, left, copy, domain, right, pairs, hits, marker, attach, counts, flags, cross)


def per_key(source):
    """Two independent reads of the same single supplier for each k."""
    left, right, _ = source.plan.nodes
    distinct = Aggregate("distinct", right.id, ("g", "y"), (), "undefined", False)
    matched = Join("match", left.id, distinct.id, "left", (JoinKey("k", "g"), JoinKey("x", "y")), TRUE)
    copy = replace(right, id="copy", columns=(ScanColumn("id", "h"), ScanColumn("v", "value")))
    count_present = Aggregate("counts", copy.id, ("h",), (count("value", "n"),), "undefined", False)
    attach = Join("attach", matched.id, count_present.id, "left", (JoinKey("k", "h", True),), TRUE)
    zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
    absent = Expr("eq", (field("n"), zero))
    unknown = Expr("and", (present("h"), Expr("or", (missing("x"), absent))))
    answer = Expr("or", (present("g"), Expr("and", (unknown, Expr("null", result_type="Bool", nullable=True)))))
    return with_answer(source, answer, left, right, distinct, matched, copy, count_present, attach)


def certificate(a, b, bound=LARGE):
    return join_lifting.certify((ValidatedPlan(a), ValidatedPlan(b)), bound)


class MembershipSupportTest(unittest.TestCase):
    def test_two_arbitrary_bits_on_each_side_on_all_four_row_subsets(self):
        # A minimal disagreement has at most four rows, one per bit.
        # A single ranked answer is included via nested threshold flags.
        masks = [subset for n in range(1, 5) for subset in combinations(range(4), n)]
        small = sum(len(subset) <= 2 for subset in masks)
        assignments = [[reduce(or_, (flags[i] for i in subset)) for subset in masks]
                       for flags in product(range(4), repeat=4)]
        for lhs in assignments:
            for rhs in assignments:
                # Agreement on small sets identifies the answers at some
                # flag combinations. Every larger set must respect this.
                matches = {}
                classes = [0, 1, 2, 3]
                for a, b in zip(lhs[:small], rhs[:small]):
                    other = matches.setdefault(b, a)
                    classes = [classes[other] if c == classes[a] else c for c in classes]
                for a, b in zip(lhs[small:], rhs[small:]):
                    self.assertEqual(classes[a], classes[matches[b]])

    def test_global_flags_require_hidden_counts_and_exact_domain(self):
        before = initial()
        after = global_flags(before)
        self.assertEqual(certificate(before, after).after.form, "global_flags")
        self.assertIsNotNone(certificate(after, before))
        self.assertIsNotNone(certificate(after, after))
        self.assertIsNone(certificate(before, after, 1 << 64))
        nodes = after.plan.node_map()
        zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
        changes = (
            change(after, nodes["copy"], predicate=FALSE),
            change(after, nodes["attach"], predicate=TRUE),
            change(after, nodes["r"], predicate=TRUE),
            change(after, nodes["flags"], columns=(nodes["flags"].columns[0],
                   Projection("has_null", Expr("gt", (field("values"), zero))))),
            change(after, nodes["output"], columns=(Projection("answer", Expr("gt", (field("raw"), zero))),)),
        )
        for candidate in changes:
            self.assertIsNone(certificate(before, candidate))

    def test_no_representative_can_leak_from_a_floating_class(self):
        before = initial("Float")
        after = global_flags(before)
        self.assertIsNotNone(certificate(before, after))
        output = after.plan.node_map()["output"]
        self.assertIsNone(certificate(before, change(after, output, columns=(Projection("answer", field("d")),))))

    def test_attachment_requires_the_same_unique_key(self):
        before = initial(correlated=True)
        after = per_key(before)
        self.assertEqual(certificate(before, after).after.form, "keyed_attachments")
        no_key = replace(after, tables=(after.tables[0], replace(after.tables[1], unique_keys=())))
        self.assertIsNone(certificate(before, no_key))
        attach = after.plan.node_map()["attach"]
        wrong = change(after, attach, keys=(JoinKey("x", "h"),))
        self.assertIsNone(certificate(before, wrong))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_one_match_overrides_a_null_on_a_different_row(self):
        before = initial()
        after = global_flags(before, reverse_priority=True)
        for size in (1, 2, LARGE):
            problem = build_transformation_pair_problem(before, after, size, 10000,
                                                        observation_snapshot=before, explicit_rows=size <= 2)
            verdict = solve(problem, SOLVER, size, 10000)
            self.assertEqual(verdict.status, "VERIFIED_BOUNDED" if size == 1 else "COUNTEREXAMPLE")
            if size > 1:
                self.assertEqual(len(verdict.witness["R"]), 2)
            if size == LARGE:
                self.assertIs(problem.method, Method.JOIN_SUPPORT)
                self.assertEqual(replay_input(problem, SOLVER, verdict.witness, timeout_ms=10000).status,
                                 "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_two_independent_sets_of_flags_can_also_be_compared(self):
        source = initial()
        before, after = global_flags(source), global_flags(source, reverse_priority=True)
        problem = build_transformation_pair_problem(before, after, LARGE, 10000, observation_snapshot=source)
        self.assertIs(problem.method, Method.JOIN_SUPPORT)
        self.assertEqual(solve(problem, SOLVER, LARGE, 10000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_float_flags_replay_without_pinning_group_representatives(self):
        before = global_flags(initial("Float"))
        match = before.plan.node_map()["pairs"]
        for predicate in (FALSE, replace(match.predicate, null_safe=True)):
            after = change(before, match, predicate=predicate)
            problem = build_transformation_pair_problem(before, after, LARGE, 10000, observation_snapshot=before)
            self.assertIs(problem.method, Method.JOIN_SUPPORT)
            verdict = solve(problem, SOLVER, LARGE, 10000)
            self.assertEqual(verdict.status, "COUNTEREXAMPLE")
            full = build_transformation_pair_problem(before, after, 2, 10000, observation_snapshot=before,
                                                     explicit_rows=True)
            self.assertEqual(replay_input(full, SOLVER, verdict.witness, timeout_ms=10000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_the_original_pair_is_checked_in_both_directions(self):
        for correlated in (False, True):
            before = initial(correlated=correlated)
            after = per_key(before) if correlated else global_flags(before)
            for x, y in ((before, after), (after, before)):
                problem = build_transformation_pair_problem(x, y, LARGE, 10000, observation_snapshot=x)
                self.assertEqual(solve(problem, SOLVER, LARGE, 10000).status, "VERIFIED_BOUNDED")
                self.assertIs(problem.method, Method.JOIN_SUPPORT)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_scalar_in_and_floating_mark_disagree_on_nan(self):
        before = initial("Float", correlated=True)
        left, right, use = before.plan.nodes
        mark = MarkJoin("mark", left.id, right.id, (JoinKey("k", "g"),), (JoinKey("x", "y"),), "hit")
        after = with_answer(before, use.columns[0].expression, left, right, mark)
        problem = build_transformation_pair_problem(before, after, LARGE, 10000, observation_snapshot=before)
        verdict = solve(problem, SOLVER, LARGE, 10000)
        self.assertIs(problem.method, Method.JOIN_SUPPORT)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE")
        self.assertEqual(len(verdict.witness["L"]), 1)
        self.assertEqual(len(verdict.witness["R"]), 1)
        self.assertEqual(replay_input(problem, SOLVER, verdict.witness, timeout_ms=10000).status, "COUNTEREXAMPLE")
