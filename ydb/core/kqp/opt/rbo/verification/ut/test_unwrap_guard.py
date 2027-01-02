"""An Unwrap guard on row-local input can be checked with one symbolic row."""

from dataclasses import replace
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    BINARY64_SEMANTIC_MODE,
    Column, Expr, Filter, Limit, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Sort, SortOrder, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_proofs import LogicalComparison
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.outcomes import MismatchBranch, ScalarGuard, UnwrapGuard
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.unwrap_guard import guard_reduction
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.unwrap_timing import timing_example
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
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_disjoint_replay_identifies_only_forced_failure(self):
        checked = replace(selected(top=True), semantic_mode=BINARY64_SEMANTIC_MODE)
        filtered = replace(selected(top=True, present=True), semantic_mode=BINARY64_SEMANTIC_MODE)
        data = {"T": [{"id": 1, "s": None}]}
        for a, b, side in ((checked, filtered, "before"), (filtered, checked, "after")):
            result = verify.replay_transformation_input(a, b, 1, SOLVER, data, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
            self.assertEqual(result.witness_error_side, side)
        # Both plans can return successfully even though their results differ.
        reverse = replace(selected(top=True, ascending=False), semantic_mode=BINARY64_SEMANTIC_MODE)
        data = {"T": [{"id": 1, "s": "abc"}, {"id": 2, "s": "def"}]}
        result = verify.replay_transformation_input(checked, reverse, 2, SOLVER, data, observation_snapshot=checked)
        self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
        self.assertIsNone(result.witness_error_side)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_returned_null_is_an_observable_failure_if_every_slot_fits(self):
        data = {"T": [{"id": 1, "s": None}]}
        for top in (True, False):
            filtered = selected(top=top, present=True)
            checked = selected(top=top)
            for a, b in ((filtered, checked), (checked, filtered)):
                for explicit in (True, False):
                    query = problem(a, b, 1, explicit=explicit)
                    self.assertFalse(any(g.unwrap_guard for g in query.soundness_exclusions))
                    self.assertEqual(verify.solve(query, SOLVER, 1, 5000).status, "COUNTEREXAMPLE")
                result = verify.replay_transformation_input(a, b, 1, SOLVER, data, observation_snapshot=a)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_non_returned_checks_still_need_totality(self):
        a = selected(top=True, pairs=True)
        hidden = replace(a, plan=replace(a.plan, output=("s!",)))
        early = selected(top=False)
        skipped = replace(early, plan=replace(early.plan, nodes=tuple(
            replace(n, offset=ONE) if isinstance(n, Limit) else n for n in early.plan.nodes)))
        empty = replace(early, plan=replace(early.plan, nodes=tuple(
            replace(n, count=replace(ONE, value=0)) if isinstance(n, Limit) else n for n in early.plan.nodes)))
        for snapshot, rows in ((hidden, 1), (skipped, 1), (empty, 1), (early, 2)):
            query = problem(snapshot, snapshot, rows, explicit=True)
            self.assertTrue(any(g.unwrap_guard for g in query.soundness_exclusions))
            self.assertEqual(verify.solve(query, SOLVER, rows, 5000).status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_demand_is_decided_on_the_original_page_before_terminal_stripping(self):
        def visible(snapshot):
            *nodes, last = snapshot.plan.nodes
            last = replace(last, columns=(*last.columns, Projection("id", col("id"))))
            return replace(snapshot, plan=replace(snapshot.plan, nodes=(*nodes, last), output=("id", "s!")))

        a = visible(selected(top=True))
        b = visible(selected(top=True, present=True))
        rows = {"T": [{"id": 1, "s": "kept"}, {"id": 2, "s": None}]}
        fits = problem(a, b, 1)
        self.assertTrue(fits.compared_terminal_inputs)
        self.assertFalse(any(g.unwrap_guard for g in fits.soundness_exclusions))
        query = problem(a, b, 2)
        self.assertTrue(any(g.unwrap_guard for g in query.soundness_exclusions))
        result = verify.replay_transformation_input(a, b, 2, SOLVER, rows, observation_snapshot=a)
        self.assertNotEqual(result.status, "COUNTEREXAMPLE")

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


@unittest.skipUnless(SOLVER, "requires Z3")
class UnwrapTimingTests(unittest.TestCase):
    def test_only_the_early_map_checks_the_discarded_null(self):
        early = selected(top=True)
        late = selected(top=True, checked_first=False)
        for a, b, expected in ((late, early, ["after"]), (early, late, ["before"]),
                               (early, selected(top=False), ["before", "after"])):
            example = timing_example(a, b, LARGE, SOLVER, 5000)
            self.assertEqual(example["eager_failure_sides"], expected)
            self.assertEqual(example["returned_failure_sides"], [])
            good, bad = sorted(example["witness"]["T"], key=lambda r: r["id"])
            self.assertIsNotNone(good["s"])
            self.assertIsNone(bad["s"])
            self.assertEqual(example["sample_bounds"]["row_bound"], 2)

    def test_no_hazard_without_a_discarded_null(self):
        early = selected(top=True)
        late = selected(top=True, checked_first=False)
        checked = TableRowBounds(LARGE, {}, not_null_columns=frozenset({("T", "s")}))
        for bound in (0, 1, checked):
            self.assertIsNone(timing_example(late, early, bound, SOLVER, 5000))
        self.assertIsNone(timing_example(late, late, 2, SOLVER, 5000))
        # With two opposite unique orders one of the returned rows must
        # contain the NULL. Early evaluation cannot be the only cause.
        self.assertIsNone(timing_example(early, selected(top=True, ascending=False), 2, SOLVER, 5000))

    def test_a_favorable_tie_choice_does_not_establish_a_timing_hazard(self):
        early = selected(top=True)
        # Sort by a constant carried out of the scan instead of the primary key.
        table, = early.tables
        tied = replace(early, tables=(replace(table, unique_keys=()),))
        limits = TableRowBounds(2, {}, integer_ranges={("T", "id"): (0, 0)})
        self.assertIsNone(timing_example(tied, tied, limits, SOLVER, 5000))

    def test_checked_order_keys_and_hidden_consumers_cannot_be_delayed(self):
        early = selected(top=True)
        altered = tuple(replace(n, order=(SortOrder("s!", True, True),)) if isinstance(n, Sort) else n
                        for n in early.plan.nodes)
        key = replace(early, plan=replace(early.plan, nodes=altered))
        self.assertIsNone(timing_example(early, key, 2, SOLVER, 5000))
        two = selected(top=True, pairs=True)
        hidden = replace(two, plan=replace(two.plan, output=("s!",)))
        self.assertIsNone(timing_example(two, hidden, 2, SOLVER, 5000))
