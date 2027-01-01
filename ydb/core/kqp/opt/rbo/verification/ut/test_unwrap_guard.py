"""An Unwrap guard on row-local input can be checked with one symbolic row."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, Limit, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Sort, SortOrder, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_proofs import LogicalComparison
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.outcomes import MismatchBranch, ScalarGuard, UnwrapGuard
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.unwrap_guard import guard_reduction
from .test_join import SOLVER


LARGE = 10**18
ONE = Expr("literal", result_type="Uint64", nullable=False, value=1)


def col(name):
    return Expr("column", column=name)


def selected(*, top, ascending=True, checked_first=True, present=False, pairs=False):
    fields = ("s", "t") if pairs else ("s",)
    columns = (Column("id", "Int64", False), *(Column(name, "String", True) for name in fields))
    table = Table("T", columns, (UniqueKey(("id",), False),))
    nodes = [Scan("data", "T", tuple(ScanColumn(c.name, c.name) for c in columns), None, None)]
    if present:
        nodes.append(Filter("safe", "data", Expr("exists", (col("s"),))))
    result = tuple(f"{k}!" for k in fields)

    def check():
        payloads = tuple(Projection(f"{k}!", col(k), error_on_null=True, require_total=True) for k in fields)
        nodes.append(Project("check", nodes[-1].id, (*payloads, Projection("id", col("id"))), True))

    if checked_first:
        check()
    nodes.append(Sort("sort", nodes[-1].id, (SortOrder("id", ascending, ascending),),
                      ONE if top else None, "undefined"))
    if not top:
        nodes.append(Limit("take", "sort", ONE, None, "undefined"))
    if not checked_first:
        check()
    nodes.append(Project("visible", nodes[-1].id, tuple(Projection(k, col(k)) for k in result), True))
    return Snapshot((table,), Plan(tuple(nodes), nodes[-1].id, result, ()), unordered_result=False)


def reduction(a, b):
    return guard_reduction(LogicalComparison((ValidatedPlan(a), ValidatedPlan(b)), LARGE, True))


def problem(a, b, bound=LARGE, *, explicit=False):
    return verify.build_transformation_pair_problem(a, b, bound, 5000, observation_snapshot=a, explicit_rows=explicit)


class UnwrapGuardTests(unittest.TestCase):
    def test_sites_are_typed_and_exact(self):
        a, b = selected(top=False, pairs=True), selected(top=True, pairs=True)
        proof = reduction(a, b)
        self.assertIsNotNone(proof)
        guards = [
            MismatchBranch(side, smt.FALSE, unwrap_guard=UnwrapGuard(side, "check", ("s", "t")))
            for side in ("before", "after")
        ]
        self.assertTrue(proof.covers(guards))
        first = guards[0]
        for bogus in (
            first,
            replace(first, unwrap_guard=UnwrapGuard("after", "check", ("s",))),
            replace(first, unwrap_guard=UnwrapGuard("after", "other", ("s", "t"))),
            replace(first, unwrap_guard=None, scalar_guard=ScalarGuard("after", "check")),
        ):
            self.assertFalse(proof.covers([first, bogus]))
        self.assertFalse(proof.covers(guards * 2))
        with self.assertRaises(ValueError):
            replace(first, witness_error_side="before")
        with self.assertRaises(ValueError):
            replace(first, scalar_guard=ScalarGuard("before", "check"))

    def test_guard_after_a_page_cannot_be_reduced_by_discarding_rows(self):
        a = selected(top=False, checked_first=False)
        self.assertIsNone(reduction(a, selected(top=True)))
        self.assertIsNone(reduction(selected(top=True), a))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_the_guard_uses_one_row(self):
        for pairs in (False, True):
            a, b = selected(top=False, pairs=pairs), selected(top=True, pairs=pairs)
            for before, after in ((a, b), (b, a)):
                for bound in (2, LARGE):
                    p = problem(before, after, bound)
                    self.assertEqual(p.solver_row_bound, 1)
                    self.assertEqual(p.observation_kind, "sequence")
                    self.assertFalse(p.unconditional_certificate)
                    result = verify.solve(p, SOLVER, bound, 5000)
                    self.assertEqual(result.status, "UNKNOWN")
                    self.assertEqual(result.in_domain_proof_method, "logical_guarded_congruence")
                raw = problem(before, after, 2, explicit=True)
                self.assertIsNone(raw.solver_row_bound)
                self.assertEqual(verify.solve(raw, SOLVER, 2, 5000).status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_all_checked_fields_need_a_presence_proof(self):
        for pairs, expected in ((False, "VERIFIED_BOUNDED"), (True, "UNKNOWN")):
            for present in (False, True):
                a, b = [selected(top=t, present=present, pairs=pairs) for t in (False, True)]
                bound = LARGE if present else TableRowBounds(LARGE, {}, not_null_columns=frozenset({("T", "s")}))
                self.assertEqual(verify.solve(problem(a, b, bound), SOLVER, bound, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_one_row_cannot_check_the_result_order(self):
        a, b = selected(top=False), selected(top=True, ascending=False)
        self.assertIsNone(reduction(a, b))
        p = problem(a, b, 2)
        self.assertIsNone(p.solver_row_bound)
        self.assertEqual(verify.solve(p, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")
