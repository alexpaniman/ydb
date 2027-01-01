"""Small logical plans with a checked COUNT/MIN and an optionally empty probe."""

from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
import io
import json
import os
from pathlib import Path
import unittest
from unittest import mock

from native_adapter.cli import main
from native_adapter.scalar_demand import find_demand_input
from native_adapter.scalar_timing import verify_timing
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.outcomes import GuardKind, ScalarGuard
from rbo_verifier.ir import (
    NATIVE_UDF_FINGERPRINT_PREFIX,
    Aggregate, AggregateTrait, Column, EmptySource, Expr, Filter, InSubplan, Join, JoinKey, Limit, Plan, Project, Projection,
    ResultObservation, ScalarSubplan, Scan, ScanColumn, Snapshot, Sort, SortOrder, SubplanOutput, Table, UnionAll,
    UnionInput, UniqueKey,
)
from rbo_verifier import verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.subquery_congruence import checked_filter_observation
from rbo_verifier.verify import SolverQuery


SOLVER = os.environ.get("RBO_Z3")
TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def col(name):
    return Expr("column", column=name)


def pair():
    tables = tuple(Table(name, (Column(field, "Int64", False),), ())
                   for name, field in (("T", "v"), ("P", "p"), ("A", "k")))
    lookup = Scan("lookup", "T", (ScanColumn("v", "v"),), None, None)
    probe = Scan("probe", "P", (ScanColumn("p", "p"),), None, None)
    scalar = ScalarSubplan("s", lookup.id, SubplanOutput("v", "Int64", False), ("test",))
    test = Filter("test", probe.id, Expr("eq", (col("p"), col("s"))))
    before = Plan((lookup, probe, test), test.id, ("p",), (scalar,))
    group = Aggregate("group", lookup.id, (), (
        AggregateTrait("v", "count", "n", "Uint64", False, False, False),
        AggregateTrait("v", "min", "m", "Int64", True, False, False),
    ), "undefined", False)
    checked = Project("checked", group.id, (Projection("value", col("m"), require_at_most_one="n"),), False)
    alias = Project("alias", checked.id, (Projection("s", col("value")),), False)
    cross = Join("cross", probe.id, alias.id, "cross", (), TRUE)
    after = Plan((lookup, probe, group, checked, alias, cross, replace(test, input=cross.id)), test.id, ("p",), ())
    return tuple(Snapshot(tables, plan, unordered_result=True) for plan in (before, after))


def membership(checked, order):
    """Test a two-valued IN before or after a scalar equality."""
    *prefix, cross, test = checked.plan.nodes
    allowed = Scan("allowed", "A", (ScanColumn("k", "k"),), None, None)
    semi = Join("semi", cross.id, allowed.id, "left_semi", (JoinKey("p", "k"),), TRUE)
    subplans = ()
    if order == "conjunct":
        subplans = (InSubplan("member", allowed.id, SubplanOutput("p", "Int64", False),
                              SubplanOutput("k", "Int64", False), (test.id,)),)
        tail = (cross, replace(test, predicate=Expr("and", (col("member"), test.predicate))))
    elif order == "first":
        tail = (cross, semi, replace(test, input=semi.id))
    else:
        inner = replace(cross, kind="inner", keys=(JoinKey("p", "s"),))
        tail = (inner, semi)
    return replace(checked, plan=Plan((*prefix, allowed, *tail), tail[-1].id, ("p",), subplans))


def search(before, after, bound=2):
    return find_demand_input(before, after, before, bound, SOLVER, 5000, 5000)


def pushed_filter(gate_value=None):
    """A probe can demand the raw scalar before the independent test rejects it."""
    before, after = pair()
    gate = Expr("eq", (col("p"), gate_value or Expr("literal", result_type="Int64", nullable=False, value=1)))
    *prefix, test = before.plan.nodes
    test = replace(test, predicate=Expr("and", (test.predicate, gate)))
    before = replace(before, plan=replace(before.plan, nodes=(*prefix, test)))
    *prefix, cross, test = after.plan.nodes
    early = Filter("early", cross.left, gate)
    after = replace(after, plan=replace(after.plan, nodes=(*prefix, early, replace(cross, left=early.id), test)))
    return before, after


class ScalarTimingTests(unittest.TestCase):
    @staticmethod
    def joined_pair():
        _, before = pair()
        *prefix, cross, test = before.plan.nodes
        joined = replace(cross, kind="inner", predicate=test.predicate)
        after = replace(before, plan=replace(before.plan, nodes=(*prefix, joined), root=joined.id))
        return before, after

    def test_move_comparison_into_product_of_probe_and_global_scalar(self):
        before, after = self.joined_pair()
        for left, right in ((before, after), (after, before)):
            problem = verify.build_transformation_pair_problem(left, right, 10**18, observation_snapshot=before)
            self.assertEqual(problem.proof_method, "logical_checked_filter_congruence")
            self.assertFalse(problem.soundness_exclusions)
            self.assertEqual(verify.solve(problem, "unused", 10**18).status, "VERIFIED_BOUNDED")
            for timing in ("producer", "consumer"):
                result = self.check(left, right, timing, 10**18)
                self.assertEqual(result["proof_method"], "logical_checked_filter_congruence")
                self.assertEqual(result["status"], "VERIFIED_BOUNDED_CONDITIONAL")

    def test_decimal_sum_can_need_a_dependency_visible_only_before_inlining(self):
        from rbo_verifier import decimal_probe

        def with_sum(side):
            # The scalar selects DISTINCT v for one year. An independent
            # cross product can multiply each amount by the full row bound.
            lookup_table, amounts, copies = side.tables
            lookup_table = replace(lookup_table, columns=(*lookup_table.columns, Column("year", "Int64", False)))
            amounts = replace(amounts, columns=(*amounts.columns, Column("amount", "Decimal(7,2)", True)))
            lookup, probe, *rest = side.plan.nodes
            year = Expr("literal", result_type="Int64", value=2020, nullable=False)
            raw = replace(lookup, id="raw", columns=(*lookup.columns, ScanColumn("year", "year")),
                          predicate=Expr("eq", (col("year"), year)))
            distinct = Aggregate(lookup.id, raw.id, ("v",), (), "undefined", False)
            probe = replace(probe, columns=(*probe.columns, ScanColumn("amount", "amount")))
            repeat = Scan("copies", copies.name, (ScanColumn("k", "k"),), None, None)
            join = Join("duplicate", side.plan.root, repeat.id, "cross", (), TRUE)
            trait = AggregateTrait("amount", "sum", "total", "Decimal(35,2)", True, False, False)
            total = Aggregate("total", join.id, (), (trait,), "undefined", False)
            nodes = (raw, distinct, probe, *rest, repeat, join, total)
            plan = replace(side.plan, nodes=nodes, root=total.id, output=("total",))
            return replace(side, tables=(lookup_table, amounts, copies), plan=plan)

        source, expanded = map(with_sum, pair())
        with mock.patch.object(decimal_probe, "prove_restricted_pair",
                               wraps=decimal_probe.prove_restricted_pair) as check:
            report = decimal_probe.explain(expanded, source, source, 10**18, 5000, "unused")
        self.assertEqual(report["status"], "UNKNOWN")
        seen = []
        for call in check.call_args_list:
            self.assertEqual(call.args[:3], (expanded, source, source))
            self.assertNotIn(call.args[3], seen)
            seen.append(call.args[3])
        proof = report["restricted_proofs"]["decimal_abs_sums"]
        self.assertEqual(proof["replay_bounds"], [
            f"--rows={10**18}", "--determines=T:year=v", f"--max-decimal-abs-sum=P.amount={10**17 - 1}",
        ])
        self.assertEqual(report, decimal_probe.explain(source, expanded, source, 10**18, 5000, "unused"))

    def test_checked_comparison_needs_private_uses_and_the_same_predicate(self):
        before, after = self.joined_pair()

        def proof(a, b, bound=2):
            return checked_filter_observation(ValidatedPlan(a), ValidatedPlan(b), bound, (a, b))

        def changed(snapshot, node):
            nodes = tuple(node if n.id == node.id else n for n in snapshot.plan.nodes)
            return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))

        join = after.plan.nodes[-1]
        self.assertIsNone(proof(before, changed(after, replace(join, predicate=TRUE))))
        self.assertIsNone(proof(before, changed(after, replace(join, left=join.right, right=join.left))))
        self.assertIsNone(proof(before, after, 2**64))
        self.assertEqual(proof(before, after, 2**64 - 1), "bag")
        self.assertIsNone(proof(*(replace(s, plan=replace(s.plan, output=("p", "s"))) for s in (before, after))))
        tables = (before.tables[0], Table("P", (Column("p", "Int64", True),), ()), before.tables[2])
        self.assertIsNone(proof(replace(before, tables=tables), replace(after, tables=tables)))
        # Removing the check leaves all ordinary values unchanged.
        check = after.plan.node_map()["checked"]
        plain = replace(check, columns=(replace(check.columns[0], require_at_most_one=None),))
        self.assertIsNone(proof(before, changed(after, plain)))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_checked_comparison_against_explicit_rows_at_both_timings(self):
        from native_adapter.scalar_demand import _sites
        from native_adapter.scalar_timing import _problem

        before, after = self.joined_pair()
        *prefix, join = after.plan.nodes
        wrong = replace(join, predicate=replace(join.predicate, kind="gt"))
        changed = replace(after, plan=replace(after.plan, nodes=(*prefix, wrong)))
        for left, right in ((before, changed), (changed, before)):
            problem = verify.build_transformation_pair_problem(left, right, 2, 5000, observation_snapshot=before)
            self.assertIsNone(problem.proof_method)
            self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")
        for timing in ("consumer", "producer"):
            for candidate, different in ((after, False), (changed, True)):
                plans = {"before": ValidatedPlan(before), "after": ValidatedPlan(candidate)}
                sites = {k: _sites(v) for k, v in plans.items()}
                trial = _problem(plans, sites, 2, timing, 5000, errors_only=False)
                errors, values = verify.query_diagnostic_obligations(trial.problem, trial.branches, SOLVER, 5000)
                self.assertEqual(errors.status, "unsat")
                self.assertEqual(values.status, "sat" if different else "unsat")

    def check(self, before, after, timing, bound=2):
        return verify_timing(before, after, before, bound, SOLVER, 5000, 5000, timing)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_paired_timing_slots_only_transfer_refutations_at_the_requested_bound(self):
        dtype = "Decimal(12,2)"
        before, after = pair()
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)

        def prices(snapshot, divisor, *, changed=False):
            t, p, a = snapshot.tables
            p = replace(p, columns=(*p.columns, Column("amount", dtype, True)))
            nodes = []
            for n in snapshot.plan.nodes:
                if n.id == "probe":
                    n = replace(n, columns=(*n.columns, ScanColumn("amount", "amount")))
                if n.id == "test" and changed:
                    n = replace(n, predicate=replace(n.predicate, kind="lt"))
                nodes.append(n)
            ratio = Expr("div", (col("amount"), divisor), result_type=dtype, nullable=True)
            nodes.append(Project("prices", snapshot.plan.root, (Projection("price", ratio),), False))
            plan = replace(snapshot.plan, nodes=tuple(nodes), root="prices", output=("price",))
            return replace(snapshot, tables=(t, p, a), plan=plan)

        # An arbitrary common division function still agrees on equal arguments.
        branch = Expr("if", (Expr("eq", (col("p"), zero)), zero, col("p")), result_type="Int64", nullable=False)
        left, right = prices(before, col("p")), prices(after, branch)
        proof = self.check(left, right, "consumer")
        self.assertEqual(proof["status"], "VERIFIED_BOUNDED_CONDITIONAL")
        self.assertEqual(proof["sufficient_check"], "paired_timing_rows")

        # Forgetting integer addition permits a different divisor. One
        # row suffices to exercise exact fallback without cross-products
        # between divisions with unrelated symbolic denominators.
        shifted = Expr("add", (col("p"), zero), result_type="Int64", nullable=False)
        with mock.patch.object(verify, "query_diagnostic_obligations", wraps=verify.query_diagnostic_obligations) as probes:
            exact = self.check(left, prices(after, shifted), "consumer", bound=1)
        self.assertEqual(exact["status"], "VERIFIED_BOUNDED_CONDITIONAL", exact)
        self.assertNotIn("sufficient_check", exact)
        self.assertIn("paired_timing_rows", [b.name for call in probes.call_args_list for b in call.args[1]])

        # Equal results on success cannot hide a guard error, and equal
        # guard flags cannot hide a different set of successful rows.
        error = self.check(left, right, "producer")
        self.assertEqual(error["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertEqual(error["witness_error_side"], "after")
        difference = self.check(left, prices(after, branch, changed=True), "consumer")
        self.assertEqual(difference["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertIsNone(difference["witness_error_side"])
        self.assertNotIn("sufficient_check", difference)
        # A two-row sample cannot discharge the requested three-row check.
        attempted = []

        def partial(problem, branches, *args, **kwargs):
            names = tuple(b.name for b in branches)
            attempted.append(names)
            for _ in names:
                status = "unknown" if len(attempted) >= 2 else "unsat"
                yield SolverQuery(status, {}, "timeout" if status == "unknown" else None)

        with mock.patch.object(verify, "query_diagnostic_obligations", partial):
            small = self.check(left, right, "consumer", bound=3)
        ordinary = ("different_errors", "different_successful_bags")
        self.assertEqual(attempted, [ordinary, ("paired_timing_rows",), ordinary])
        self.assertEqual(small["status"], "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_self_read_can_force_raw_call_before_a_pushed_filter(self):
        a, b = map(GlobalScalarTests.same_table, pushed_filter())
        for left, right, side in ((a, b, "before"), (b, a, "after")):
            proof = self.check(left, right, "producer", 10**18)
            self.assertEqual(proof["proof_method"], "scalar_demand_congruence")
            with mock.patch("native_adapter.scalar_timing._structural", return_value=False):
                self.assertEqual(self.check(left, right, "producer")["status"], "VERIFIED_BOUNDED_CONDITIONAL")
            for mode in ("consumer", "independent"):
                result = self.check(left, right, mode, 10**18)
                self.assertEqual(result["status"], "COUNTEREXAMPLE_CONDITIONAL")
                self.assertEqual(result["witness_error_side"], side)
        # A separate table can be empty, so this time an eager check
        # on the very same lookup can fail without a raw invocation.
        original, candidate = pushed_filter()
        early = self.check(original, candidate, "producer", 10**18)
        self.assertEqual(early["witness_error_side"], "after")
        self.assertEqual(early["witness"]["P"], [])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_global_join_key_is_checked_on_candidates_before_matching(self):
        raw, expanded = pair()
        *prefix, cross, _ = expanded.plan.nodes
        join = replace(cross, kind="inner", keys=(JoinKey("p", "s"),))
        after = replace(expanded, plan=replace(expanded.plan, nodes=(*prefix, join), root=join.id))
        result = self.check(raw, after, "consumer", 10**18)
        self.assertEqual(result["proof_method"], "scalar_demand_congruence")
        self.assertEqual(self.check(raw, after, "independent")["witness_error_side"], "after")
        lookup, probe, *rest = after.plan.nodes
        empty = replace(probe, predicate=replace(TRUE, value=False))
        lost = replace(after, plan=replace(after.plan, nodes=(lookup, empty, *rest)))
        self.assertEqual(self.check(raw, lost, "consumer")["witness_error_side"], "before")

    def test_distinct_lookup_needs_a_contributor_on_the_probe_table(self):
        def distinct(s):
            lookup, probe, *rest = s.plan.nodes
            group = Aggregate(lookup.id, "raw", ("v",), (), "undefined", False)
            return replace(s, plan=replace(s.plan, nodes=(replace(lookup, id="raw"), group, probe, *rest)))

        for same_table in (True, False):
            a, b = [distinct(GlobalScalarTests.same_table(s) if same_table else s) for s in pair()]
            proof = verify_timing(a, b, a, 10**18, SOLVER, 5000, 5000, "independent", structural_only=True)
            if same_table:
                self.assertEqual(proof["proof_method"], "scalar_demand_congruence")
            else:
                self.assertIsNone(proof)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_uniform_timing_cannot_certify_independent_placements(self):
        before, after = self.joined_pair()
        for timing in ("producer", "consumer"):
            self.assertEqual(self.check(before, after, timing)["status"], "VERIFIED_BOUNDED_CONDITIONAL")
        # A filter moved into a product still has no probe on empty P.
        # Either plan can raise if only that plan checks the producer.
        report = self.check(before, after, "independent")
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertEqual(report["witness"]["P"], [])
        self.assertEqual(len(report["witness"]["T"]), 2)
        self.assertEqual({g["timing"] for g in report["guards"]}, {"producer", "consumer"})
        for guard in report["guards"]:
            self.assertEqual(report["outcomes"][guard["side"]], "error" if guard["timing"] == "producer" else "success")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_independent_placements_keep_all_successful_values(self):
        before, after = map(GlobalScalarTests.same_table, pair())
        with mock.patch("native_adapter.scalar_timing._structural", return_value=False):
            proof = self.check(before, after, "independent")
        self.assertEqual(proof["proof_method"], "scalar_timing_smt")
        *prefix, test = after.plan.nodes
        mutation = replace(test, predicate=replace(test.predicate, kind="lt"))
        changed = replace(after, plan=replace(after.plan, nodes=(*prefix, mutation)))
        report = self.check(before, changed, "independent")
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertIsNone(report["witness_error_side"])
        self.assertEqual(len(report["witness"]["T"]), 1)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_only_a_complete_private_scalar_sort_can_discard_ties(self):
        a, b = pair()
        lookup, probe, test = a.plan.nodes
        sub, = a.plan.subplans

        def ordered(limit=None):
            order = Sort("sorted", lookup.id, (SortOrder("v", True, True),), limit, "undefined")
            return replace(a, plan=replace(a.plan, nodes=(lookup, order, probe, test),
                                           subplans=(replace(sub, root=order.id),)))

        self.assertEqual(self.check(ordered(), b, "consumer")["status"], "VERIFIED_BOUNDED_CONDITIONAL")
        self.assertEqual(self.check(ordered(), b, "producer")["witness_error_side"], "after")
        self.assertEqual(search(ordered(), b)["status"], "CANDIDATE")
        # A top may drop the second lookup row and eliminate the error.
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        self.assertEqual(search(ordered(one), b)["status"], "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_timing_replay_leaves_text_results_free(self):
        text = Expr("parameter", parameter="$s", result_type="String", nullable=False)
        suffix = Expr("literal", result_type="String", nullable=False, value="!@")
        ends = Expr("text_call", (text, suffix), result_type="Bool", nullable=False, fingerprint="EndsWith")

        def label(s, test):
            project = Project("visible", s.plan.root, (Projection("label", test),), False)
            return replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, project), root=project.id, output=("label",)))

        a, b = pair()
        before, after = label(a, ends), label(b, ends)
        self.assertEqual(search(before, after)["timing_replay"], "function_independent")
        hit = self.check(before, after, "independent")
        self.assertEqual((hit["witness_method"], hit["witness_error_side"]), ("function_independent", "after"))
        self.assertEqual(hit["guards"][0]["timing"], "producer")
        # Both plans can succeed. The literal suffix is a known TRUE.
        false = Expr("literal", result_type="Bool", nullable=False, value=False)
        changed = label(b, Expr("and", (ends, false)))
        report = self.check(before, changed, "consumer")
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertTrue(report["parameters"]["$s"].endswith("!@"))
        self.assertEqual(report["outcomes"], {"before": "success", "after": "success"})
        # Even with a plausible string, an unconstrained TRUE cannot
        # establish a difference. Replay must reject that model.
        with mock.patch("rbo_verifier.scalar.Encoder.constrain_text_inputs", return_value=None):
            report = self.check(before, changed, "consumer")
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertNotIn("witness", report)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_two_checked_counts_can_differ_on_a_shared_parsed_date(self):
        base = GlobalScalarTests.same_table(pair()[1])
        lookup, probe, group, *tail = base.plan.nodes
        text = Expr("parameter", parameter="$day", result_type="String", nullable=False)
        parsed = Expr("text_call", (text,), result_type="Date", nullable=True, fingerprint="ParseDate")
        target = Expr("literal", result_type="Date", nullable=False, value=10276)

        def plan(condition):
            keep = Filter("filter", lookup.id, condition)
            nodes = (lookup, probe, keep, replace(group, input=keep.id), *tail)
            return replace(base, plan=replace(base.plan, nodes=nodes))

        before = plan(Expr("eq", (parsed, target)))
        after = plan(Expr("literal", result_type="Bool", nullable=False, value=False))
        for mode in ("producer", "consumer", "independent"):
            result = self.check(before, after, mode)
            self.assertEqual(result["status"], "COUNTEREXAMPLE_CONDITIONAL")
            self.assertEqual(result["parameters"], {"$day": "1998-02-19"})
            self.assertEqual(result["witness_error_side"], "before")
            self.assertEqual(result["witness_method"], "function_independent")
            self.assertEqual(result["sample_bounds"]["table_row_bounds"], {"P": 0, "A": 0})

    def test_matching_probe_and_lookup_avoid_row_expansion_in_both_directions(self):
        a, b = pair()
        for before, after in ((a, b), (b, a)):
            report = self.check(before, after, "consumer", 10**18)
            self.assertEqual(report["status"], "VERIFIED_BOUNDED_CONDITIONAL")
            self.assertEqual(report["proof_method"], "scalar_demand_congruence")
            self.assertEqual(report["timing"], "consumer")
            self.assertEqual(report["row_bound"], 10**18)
        self.assertEqual(self.check(b, b, "producer", 10**18)["proof_method"], "scalar_demand_congruence")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_same_filter_but_eager_error_with_empty_probe(self):
        before, after = pair()
        report = self.check(before, after, "producer", 10**18)
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertEqual(report["witness_error_side"], "after")
        self.assertEqual(report["outcomes"], {"before": "success", "after": "error"})
        self.assertEqual(report["sample_bounds"]["row_bound"], 2)
        rows = report["witness"]
        self.assertEqual(len(rows["T"]), 2)
        self.assertEqual(rows["P"], [])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_probe_filter_and_changed_lookup_break_demand(self):
        before, after = pushed_filter()
        report = self.check(before, after, "consumer")
        self.assertEqual(report["witness_error_side"], "before")
        self.assertTrue(report["witness"]["P"])
        _, checked = pair()
        new = Scan("lookup", "A", (ScanColumn("k", "v"),), None, None)
        right = replace(checked, plan=replace(checked.plan, nodes=(new, *checked.plan.nodes[1:])))
        report = self.check(checked, right, "producer", TableRowBounds(2, {"A": 0, "P": 0}))
        self.assertEqual(report["witness_error_side"], "before")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_successful_bags_are_compared_even_when_errors_agree(self):
        before, after = pair()
        *prefix, test = after.plan.nodes
        changed = replace(test, predicate=replace(test.predicate, kind="lt"))
        after = replace(after, plan=replace(after.plan, nodes=(*prefix, changed)))
        for cap in (2, 10**18):
            with self.subTest(cap=cap):
                report = self.check(before, after, "consumer", cap)
                self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
                self.assertEqual(report["row_bound"], cap)
                self.assertEqual(report["sample_bounds"]["row_bound"], 2)
                self.assertIsNone(report["witness_error_side"])
                self.assertEqual(report["outcomes"], {"before": "success", "after": "success"})
                tables = report["witness"]
                v, = tables["T"]
                self.assertNotEqual([r for r in tables["P"] if r["p"] == v["v"]],
                                    [r for r in tables["P"] if r["p"] < v["v"]])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_direct_smt_checks_both_branches(self):
        before, after = pair()
        with mock.patch("native_adapter.scalar_timing._structural", return_value=False):
            report = self.check(before, after, "consumer")
        self.assertEqual(report["status"], "VERIFIED_BOUNDED_CONDITIONAL")
        self.assertEqual(report["proof_method"], "scalar_timing_smt")

    def test_sample_and_one_unsat_branch_cannot_prove_the_requested_bound(self):
        attempts = []

        def partial(problem, branches, *args, **kwargs):
            attempts.append([b.name for b in branches])
            for b in branches:
                if len(attempts) < 3 or b.name == "different_errors":
                    yield SolverQuery("unsat", {})
                else:
                    yield SolverQuery("unknown", {}, "timeout")

        with mock.patch("native_adapter.scalar_timing.verify.query_diagnostic_obligations", partial):
            report = self.check(*pair(), "producer", 3)
        both = ["different_errors", "different_successful_bags"]
        self.assertEqual(attempts, [["different_errors"], both, both])
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertEqual(report["reason"], "timeout")

    def test_cli_preserves_timing_and_input_hashes(self):
        before, after = pair()
        with mock.patch("native_adapter.cli.load_for_verification", side_effect=[(before, "a"), (after, "b")]):
            with redirect_stdout(io.StringIO()) as out:
                code = main(["verify-scalar-timing", "left", "right", "--observation", "left",
                             "--solver", "unused", "--timing", "consumer"])
        report = json.loads(out.getvalue())
        self.assertEqual(code, 0)
        self.assertEqual(report["timing"], "consumer")
        self.assertIn("filter", report["assumption"])
        self.assertEqual(report["native_structure_sha256"], {"before": "a", "after": "b", "observation": "a"})

    def test_independent_observation_uses_only_admitted_schema_and_order(self):
        before, after = pair()
        anchor = ResultObservation(before.tables, ValidatedPlan(before).output_schema, False, {}, None)
        with mock.patch("native_adapter.cli.load_for_verification",
                        side_effect=[(before, "a"), (after, "b"), (anchor, "c")]) as load:
            with redirect_stdout(io.StringIO()) as out:
                code = main(["verify-scalar-timing", "left", "right", "--observation", "original",
                             "--solver", "unused", "--timing", "consumer"])
        self.assertTrue(load.call_args.kwargs["observation"])
        report = json.loads(out.getvalue())
        self.assertEqual((code, report["status"], report["observation_kind"]),
                         (0, "VERIFIED_BOUNDED_CONDITIONAL", "bag"))
        self.assertEqual(report["native_structure_sha256"], {"before": "a", "after": "b", "observation": "c"})
        with self.assertRaisesRegex(ValueError, "matching terminal order"):
            verify_timing(before, after, replace(anchor, ordered=True), 2, None, 5000, 5000, "consumer")

    def test_both_diagnostics_reject_mismatched_thin_observations(self):
        before, after = pair()
        wrong = ResultObservation(before.tables, (Column("other", "Int64", False),), False, {}, None)
        for observation, reason in ((wrong, "incompatible"), (None, "expected a logical initial")):
            with self.subTest(observation=observation):
                args = before, after, observation, 2, None, 5000, 5000
                with self.assertRaisesRegex(ValueError, reason):
                    find_demand_input(*args)
                with self.assertRaisesRegex(ValueError, reason):
                    verify_timing(*args, "producer")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_cli_conditional_counterexample_has_failure_exit_and_witness(self):
        before, after = pair()
        with mock.patch("native_adapter.cli.load_for_verification", side_effect=[(before, "a"), (after, "b")]):
            with redirect_stdout(io.StringIO()) as out:
                code = main(["verify-scalar-timing", "left", "right", "--observation", "left",
                             "--solver", SOLVER, "--timing", "producer"])
        report = json.loads(out.getvalue())
        self.assertEqual(code, 1)
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertEqual(report["timing"], "producer")
        self.assertEqual(report["witness"]["P"], [])
        self.assertEqual(report["witness"]["A"], [])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_abstract_projection_cannot_hide_a_scalar_filter_count_change(self):
        digest = Expr("opaque", (col("p"),), result_type="Int64", nullable=False,
                      fingerprint=NATIVE_UDF_FINGERPRINT_PREFIX + "test")
        text = Expr("parameter", parameter="$s", result_type="String", nullable=False)
        suffix = Expr("literal", result_type="String", nullable=False, value="b")
        ends = Expr("text_call", (text, suffix), result_type="Bool", nullable=False, fingerprint="EndsWith")

        def project(side, expression, negate=False):
            *prefix, test = side.plan.nodes
            if negate:
                test = replace(test, predicate=Expr("not", (test.predicate,)))
            result = Project("result", test.id, (Projection("x", expression),), False)
            return replace(side, plan=replace(side.plan, nodes=(*prefix, test, result), root=result.id, output=("x",)))

        before, after = pair()
        for expression in (digest, ends):
            left = project(before, expression)
            for explicit in (False, True):
                for negate in (False, True):
                    with self.subTest(call=expression.kind, explicit=explicit, negate=negate):
                        right = project(after, expression, negate)
                        problem = verify.build_transformation_pair_problem(
                            left, right, 2, observation_snapshot=left, explicit_rows=explicit)
                        result = verify.solve(problem, SOLVER, 2, 5000)
                        if not negate:
                            self.assertEqual(result.status, "UNKNOWN")
                            self.assertIn("scalar subquery cardinality", result.reason)
                            continue
                        self.assertEqual(result.status, "COUNTEREXAMPLE")
                        self.assertEqual(result.to_json()["witness_method"], "function_independent")
                        # Two lookup rows can trip the guard. On one row the
                        # predicates are complementary, even if all outputs collide.
                        lookup, = result.witness["T"]
                        probes = result.witness["P"]
                        matches = sum(row["p"] == lookup["v"] for row in probes)
                        self.assertNotEqual(matches, len(probes) - matches)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_ordinary_pair_reports_guard_sites_without_claiming_an_error(self):
        before, after = pair()

        def check(*extra):
            with mock.patch("native_adapter.cli.load_for_verification", side_effect=[(before, "a"), (after, "b")]):
                with redirect_stdout(io.StringIO()) as out, redirect_stderr(out):
                    code = main(["verify", "left", "right", "--observation", "left", "--solver", SOLVER,
                                 "--timeout-ms", "5000", "--integer-range", "T.v=7..7", *extra])
            return code, json.loads(out.getvalue())

        code, result = check("--row-bounds", "2", str(10**18))
        self.assertEqual(code, 2)
        self.assertEqual({r["row_bound"] for r in result["results"]}, {2, 10**18})
        for row in result["results"]:
            self.assertEqual(row["status"], "UNKNOWN")
            self.assertEqual(row["in_domain_proof_method"], "logical_guarded_congruence")
            self.assertFalse({"witness", "witness_error_side", "proof_method"}.intersection(row))
            example = row["guard_example"]
            self.assertEqual(example["witness"], {"T": [{"v": 7}, {"v": 7}], "P": [], "A": []})
            self.assertEqual(example["sample_bounds"]["row_bound"], 2)
            self.assertEqual(example["sample_bounds"]["integer_ranges"], row["integer_ranges"])
            self.assertEqual(example["failed_guards"],
                             [{"side": "after", "node": "checked", "condition": "unprobed_group"}])
            proof = row["restricted_proofs"]["scalar_lookups"]
            self.assertEqual(proof["status"], "VERIFIED_BOUNDED")
            self.assertEqual(proof["row_bound"], row["row_bound"])
            self.assertEqual(proof["integer_ranges"], row["integer_ranges"])
            self.assertEqual(proof["table_row_bounds"], {"T": 1})
            self.assertEqual(proof["replay_bounds"], [
                f"--rows={row['row_bound']}", "--table-rows=T=1", "--integer-range=T.v=7..7"])
        # A failed optional recheck cannot erase the original exclusion.
        from rbo_verifier.deadline import ConstructionTimeout
        with mock.patch("rbo_verifier.guard_probe.restricted_proof", side_effect=ConstructionTimeout):
            code, result = check("--rows", "2")
        self.assertEqual((code, result["status"]), (2, "UNKNOWN"))
        self.assertIn("guard_example", result)
        self.assertNotIn("restricted_proofs", result)
        code, result = check("--rows", "2", "--table-rows", "T=1")
        self.assertEqual((code, result["status"]), (0, "VERIFIED_BOUNDED"))
        self.assertNotIn("guard_example", result)
        code, result = check("--rows", "2", "--explicit-rows")
        self.assertEqual((code, result["status"]), (2, "UNKNOWN"))
        self.assertNotIn("guard_example", result)
        self.assertNotIn("restricted_proofs", result)
        # A failed sample must fall back to the full check at this bound.
        with mock.patch("rbo_verifier.guard_probe.check", return_value=None) as diagnostic:
            code, result = check("--rows", "2")
        diagnostic.assert_called_once()
        self.assertEqual((code, result["status"]), (2, "UNKNOWN"))
        self.assertNotIn("guard_example", result)
        self.assertIn("unprobed scalar group", result["reason"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_guard_example_reports_both_sides_of_the_same_count_failure(self):
        from rbo_verifier import guard_probe

        _, checked = pair()
        # A leading IN and its semijoin now match in either direction.
        # Putting the semijoin last still leaves a real demand question.
        before, after = membership(checked, "first"), membership(checked, "last")
        problem = verify.build_transformation_pair_problem(before, after, 2, observation_snapshot=before)
        probe = guard_probe.at_bound(problem, 2)
        self.assertIsNotNone(probe)
        report = guard_probe.check(probe, SOLVER, 2, 5000)
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertCountEqual(report["guard_example"]["failed_guards"], [
            {"side": side, "node": "checked", "condition": "producer_count"} for side in ("before", "after")
        ])
        self.assertEqual(len(report["guard_example"]["witness"]["T"]), 2)

    def test_order_and_limit_must_match_for_a_sequence_proof(self):
        before, after = pair()

        def sorted_prefix(s, ascending=True, limit=1):
            order = (SortOrder("p", ascending, True),)
            cap = Expr("literal", result_type="Uint64", nullable=False, value=limit)
            sort = Sort("sorted", s.plan.root, order, cap, "undefined")
            return replace(s, unordered_result=False, plan=replace(s.plan, nodes=(*s.plan.nodes, sort), root=sort.id))

        left, right = sorted_prefix(before), sorted_prefix(after)
        report = self.check(left, right, "consumer")
        self.assertEqual(report["observation_kind"], "sequence")
        self.assertEqual(report["status"], "VERIFIED_BOUNDED_CONDITIONAL")
        for changed in (sorted_prefix(after, False), sorted_prefix(after, limit=2)):
            with self.assertRaisesRegex(ValueError, "matching terminal"):
                self.check(left, changed, "consumer")

        # Matching the filter on the right must still respect the anchor
        # and both terminal slices supplied by the caller.
        filtered, joined = self.joined_pair()
        anchor = sorted_prefix(filtered)

        def reverse(left, right=anchor):
            return verify.build_transformation_pair_problem(
                left, right, 2, observation_snapshot=anchor, structural_only=True,
            )

        proof = reverse(sorted_prefix(joined))
        self.assertEqual((proof.proof_method, proof.observation_kind), ("logical_checked_filter_congruence", "sequence"))
        self.assertIsNone(reverse(sorted_prefix(joined, False)))
        self.assertIsNone(reverse(sorted_prefix(joined, limit=2)))
        self.assertIsNone(reverse(joined, filtered))


@unittest.skipUnless(SOLVER, "requires RBO_Z3")
class ScalarSeparationTests(unittest.TestCase):
    """A semijoin can skip the entire lookup. Do not prescribe its timing."""

    @staticmethod
    def checked(*, filtered, operator="eq"):
        _, base = ScalarTimingTests.joined_pair()
        lookup, probe, group, checked, alias, join = base.plan.nodes
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        keep = Filter("filter", lookup.id, Expr("gte", (col("v"), zero)) if filtered else TRUE)
        join = replace(join, predicate=replace(join.predicate, kind=operator))
        outer = Scan("outer", "A", (ScanColumn("k", "k"),), None, None)
        semi = Join("semi", outer.id, join.id, "left_semi", (JoinKey("k", "p"),), TRUE)
        nodes = outer, lookup, probe, keep, replace(group, input=keep.id), checked, alias, join, semi
        return replace(base, plan=replace(base.plan, nodes=nodes, root=semi.id, output=("k",)))

    @staticmethod
    def replay(before, after, key, *, explicit=True):
        data = {"T": [{"v": -1}, {"v": 2}], "P": [{"p": key if key is not None else 2}],
                "A": [{"k": key}] if key is not None else []}
        problem = verify.build_transformation_pair_problem(
            before, after, 2, observation_snapshot=before, explicit_rows=explicit)
        return verify.replay_input(problem, SOLVER, data, timeout_ms=5000)

    def test_one_optional_failure_with_disjoint_successful_results(self):
        # With the filter, one row passes and the only key is 2. Without
        # it the check can fail. Even using the unchecked MIN of -1 would
        # lose the row, so no successful result could match either.
        a, b = self.checked(filtered=True), self.checked(filtered=False)
        for before, after in ((a, b), (b, a)):
            for explicit in (False, True):
                result = self.replay(before, after, 2, explicit=explicit)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertEqual(result.witness_method, "scalar_guard_separation")
                self.assertIsNone(result.witness_error_side)
                with self.assertRaisesRegex(ValueError, "cannot identify an error"):
                    replace(result, witness_error_side="after")

    def test_possible_common_empty_result_or_common_error_is_inconclusive(self):
        a, b = self.checked(filtered=True), self.checked(filtered=False)
        for key in (0, None):
            self.assertEqual(self.replay(a, b, key).status, "UNKNOWN")
        # Both producers fail. A different predicate can change the
        # unchecked result while both checks still raise the same error.
        c = self.checked(filtered=False, operator="gt")
        self.assertEqual(self.replay(b, c, 2).status, "UNKNOWN")

    def test_unconfirmed_separation_cannot_waive_the_guard(self):
        a, b = self.checked(filtered=True), self.checked(filtered=False)
        with mock.patch("rbo_verifier.replay.forced_on_input", return_value=False) as confirm:
            self.assertEqual(self.replay(a, b, 2).status, "UNKNOWN")
        confirm.assert_called_once()


class GlobalScalarTests(unittest.TestCase):
    @staticmethod
    def returned_pair():
        for snapshot in pair():
            *prefix, test = snapshot.plan.nodes
            result = Project(test.id, test.input, (Projection("p", col("p")), Projection("result", col("s"))), False)
            yield replace(snapshot, plan=replace(snapshot.plan, nodes=(*prefix, result), output=("p", "result")))

    @staticmethod
    def page(snapshot, skip, *, cap=None):
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        top = None if cap is None else replace(one, value=cap)
        order = Sort("sorted", snapshot.plan.root, (SortOrder("p", True, True),), top, "undefined")
        limit = Limit("page", order.id, one, replace(one, value=skip), "undefined")
        return replace(snapshot, unordered_result=False,
                       plan=replace(snapshot.plan, nodes=(*snapshot.plan.nodes, order, limit), root=limit.id))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_returned_global_scalar_needs_enough_probes_to_reach_the_page(self):
        for snapshots, use, skip, required in (
            (self.returned_pair(), self.same_table, 1, True),
            (self.returned_pair(), self.same_table, 2, False),
            (self.returned_pair(), lambda s: self.filtered(s, 7), 1, False),
            (self.returned_pair(), self.singleton, 1, False),
            # The comparison must run below a full sort, even on an empty page.
            (pair(), self.same_table, 2, True),
        ):
            raw, checked = (self.page(use(s), skip) for s in snapshots)
            expected = "VERIFIED_BOUNDED" if required else "UNKNOWN"
            for left, right in ((raw, checked), (checked, raw)):
                for rows, explicit in ((2, True), (2, False), (10**18, False)):
                    with self.subTest(skip=skip, returned=len(raw.plan.output) > 1, rows=rows, explicit=explicit):
                        self.assertEqual(self.solve(left, right, rows, explicit=explicit).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_global_page_keeps_the_offset_and_the_original_count_obligation(self):
        raw, checked = map(self.same_table, self.returned_pair())
        second = self.page(checked, 1)
        for explicit in (False, True):
            change = self.solve(self.page(raw, 0), second, explicit=explicit)
            self.assertEqual(change.status, "COUNTEREXAMPLE")
            lost = self.solve(second, self.dedup(second), explicit=explicit)
            self.assertEqual((lost.status, lost.witness_error_side), ("COUNTEREXAMPLE", "before"))
            third = self.page(checked, 2)
            self.assertEqual(self.solve(third, self.dedup(third), explicit=explicit).status, "UNKNOWN")
        self.assertIsNone(verify.build_transformation_pair_problem(
            self.page(raw, 1), second, 1 << 64, observation_snapshot=second, structural_only=True))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_global_sort_cap_must_reach_the_first_requested_position(self):
        from rbo_verifier.global_scalar import offset_use

        raw, checked = map(self.same_table, self.returned_pair())
        self.assertIsNone(offset_use(self.page(checked, 1, cap=1)))
        for skip in (0, 1, 2):
            left = self.page(raw, skip)
            right = self.page(checked, skip, cap=skip + 1)
            self.assertEqual(offset_use(right).skip, skip)
            expected = "VERIFIED_BOUNDED" if skip < 2 else "UNKNOWN"
            for rows, explicit in ((2, True), (10**18, False)):
                self.assertEqual(self.solve(left, right, rows, explicit=explicit).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_gate_pushed_below_checked_comparison_keeps_unused_failures(self):
        def form(s, unique):
            table, *rest = s.tables
            keys = (UniqueKey(("q",), False),) if unique else ()
            table = replace(table, columns=(*table.columns, Column("q", "Int64", True)), unique_keys=keys)
            lookup, probe, *middle, test = self.same_table(s).plan.nodes
            probe = replace(probe, columns=(*probe.columns, ScanColumn("q", "q")))
            present = Expr("exists", (col("q"),))
            if s.plan.subplans:
                test = replace(test, predicate=Expr("and", (test.predicate, present)))
            else:
                gate = Filter("gate", probe.id, present)
                middle = [*middle[:-1], gate, replace(middle[-1], left=gate.id)]
            snap = replace(s, tables=(table, *rest), plan=replace(s.plan, nodes=(lookup, probe, *middle, test)))
            return self.page(snap, 2, cap=3 if not s.plan.subplans else None)

        # A unique key counting NULL permits at most one row to fail
        # the gate. Without it both lookup rows may be filtered away.
        for unique in (False, True):
            a, b = (form(s, unique) for s in pair())
            expected = "VERIFIED_BOUNDED" if unique else "UNKNOWN"
            for rows, explicit in ((2, True), (10**18, False)):
                for left, right in ((a, b), (b, a)):
                    self.assertEqual(self.solve(left, right, rows, explicit=explicit).status, expected)

    def test_global_conjunct_requires_every_gate_and_a_present_operand(self):
        from rbo_verifier.global_scalar import global_use

        _, s = pair()
        t, p, a = s.tables
        p = replace(p, columns=(Column("p", "Int64", True), Column("q", "Int64", True)))
        lookup, probe, *middle, test = s.plan.nodes
        probe = replace(probe, columns=(*probe.columns, ScanColumn("q", "q")))

        def use(gate, comparison):
            predicate = Expr("and", (gate, comparison))
            nodes = (lookup, probe, *middle, replace(test, predicate=predicate))
            snap = replace(s, tables=(t, p, a), plan=replace(s.plan, nodes=nodes))
            return global_use(snap, ValidatedPlan(snap).schemas)

        present = Expr("exists", (col("p"),))
        self.assertEqual(use(present, test.predicate).conditions, (present,))
        absent = Expr("not", (present,))
        self.assertEqual(use(absent, test.predicate).conditions, (absent, present))
        other = Expr("eq", (col("q"), col("s")))
        self.assertEqual(use(present, other).conditions, (present, Expr("exists", (col("q"),))))
        # A repeated scalar requires a decision on the whole predicate.
        self.assertIsNone(use(other, test.predicate).conditions.gates)
        self.assertIsNone(use(present, Expr("or", (test.predicate, other))).conditions.gates)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_global_comparison_needs_a_row_passing_all_conjuncts(self):
        def form(s, excluded):
            filtered = self.filtered(s, *excluded)
            lookup, probe, *middle, test = filtered.plan.nodes
            test = replace(test, predicate=Expr("and", (probe.predicate, test.predicate)))
            nodes = (lookup, replace(probe, predicate=None), *middle, test)
            return replace(filtered, plan=replace(filtered.plan, nodes=nodes))

        # With keys 7 and 8 each conjunct is true on some row, but
        # neither row needs the scalar if both gates are present.
        for excluded, expected in (((7,), "VERIFIED_BOUNDED"), ((7, 8), "UNKNOWN")):
            a, b = (form(s, excluded) for s in pair())
            for left, right in ((a, b), (b, a)):
                self.assertIsNone(verify.build_transformation_pair_problem(
                    left, right, 10**18, observation_snapshot=left, structural_only=True))
                self.assertEqual(self.solve(left, right, 2, explicit=True).status, expected)
                self.assertEqual(self.solve(left, right, 10**18).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_global_scalar_inside_a_disjunction_needs_one_forced_read(self):
        def form(s, bypass):
            filtered = self.filtered(s, 7)
            lookup, probe, *middle, test = filtered.plan.nodes
            # The comparison must run on a row with p != 7, unless
            # that same row satisfies the other branch of the OR.
            gate = Expr("eq", (col("p"), Expr("literal", result_type="Int64", nullable=False, value=bypass)))
            branch = Expr("and", (probe.predicate, test.predicate))
            predicate = Expr("or", (gate, branch))
            nodes = (lookup, replace(probe, predicate=None), *middle, replace(test, predicate=predicate))
            return replace(filtered, plan=replace(filtered.plan, nodes=nodes))

        for bypass, expected in ((7, "VERIFIED_BOUNDED"), (8, "UNKNOWN")):
            a, b = (form(s, bypass) for s in pair())
            for left, right in ((a, b), (b, a)):
                self.assertEqual(self.solve(left, right, 2, explicit=True).status, expected)
                self.assertEqual(self.solve(left, right, 10**18).status, expected)

    def test_boolean_read_paths_use_only_the_checked_value_and_probe(self):
        from rbo_verifier.logical_scalar import read_conditions

        flag = Column("s", "Bool", True)
        fields = {"gate": Column("gate", "Bool", True)}
        scalar, gate = col("s"), col("gate")
        for field in (flag, replace(flag, nullable=False)):
            self.assertEqual(read_conditions(scalar, field, fields), ())
            self.assertEqual(read_conditions(Expr("not", (scalar,)), field, fields), ())
            self.assertEqual(read_conditions(Expr("and", (gate, scalar)), field, fields).gates, (gate,))
            self.assertEqual(read_conditions(Expr("or", (scalar, gate)), field, fields).gates, (Expr("not", (gate,)),))
        self.assertIsNone(read_conditions(scalar, replace(flag, type="Int64"), fields))
        self.assertIsNone(read_conditions(gate, flag, fields))
        self.assertIsNone(read_conditions(Expr("or", (scalar, col("other"))), flag, fields))
        self.assertIsNone(read_conditions(Expr("or", (scalar, scalar)), flag, fields).gates)

    def checked_filter(self, snapshot, dtype, predicate):
        s = self.same_table(snapshot)
        table, *other = s.tables
        table = replace(table, columns=(Column("v", dtype, False),))
        subs = tuple(replace(sub, output=replace(sub.output, type=dtype)) for sub in s.plan.subplans)
        nodes = s.plan.node_map()
        nodes["test"] = replace(nodes["test"], predicate=predicate)
        if "group" in nodes:
            count, minimum = nodes["group"].aggregates
            nodes["group"] = replace(nodes["group"], aggregates=(count, replace(minimum, output_type=dtype)))
        return replace(s, tables=(table, *other), plan=replace(s.plan, nodes=tuple(nodes.values()), subplans=subs))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_integer_candidates_must_change_the_complete_filter(self):
        for dtype in ("Int8", "Uint8"):
            def number(n):
                return Expr("literal", result_type=dtype, nullable=False, value=n)

            s = col("s")
            twice = Expr("mul", (s, number(2)), result_type=dtype, nullable=True)
            wraps = Expr("add", (s, number(1)), result_type=dtype, nullable=True)
            even = Expr("eq", (twice, number(6)))
            # The proposed input 3 / 2 cannot make 2*x odd. All occurrences
            # of the same scalar must change together, including under NOT.
            for predicate, expected in (
                (Expr("eq", (wraps, number(0))), "VERIFIED_BOUNDED"),
                (Expr("and", (even, even)), "VERIFIED_BOUNDED"),
                (Expr("eq", (twice, number(3))), "UNKNOWN"),
                (Expr("eq", (s, s)), "UNKNOWN"),
                (Expr("or", (even, Expr("not", (even,)))), "UNKNOWN"),
            ):
                with self.subTest(dtype=dtype, predicate=predicate):
                    a, b = (self.checked_filter(q, dtype, predicate) for q in pair())
                    self.assertEqual(self.solve(a, b, 2, explicit=True).status, expected)
                    self.assertEqual(self.solve(a, b, 10**18).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_typed_candidates_respect_cast_ranges_and_date_formatting(self):
        def cast(kind, dst, name=None):
            return Expr(kind, (col("s"),), result_type=dst, nullable=True, fingerprint=name)

        for src, term, target, required in (
            ("Date", cast("temporal_to_int", "Int64"), 20000, True),
            ("Date", cast("temporal_to_int", "Int64"), 60000, False),
            ("Int64", cast("int_to_utc", "Date"), 20000, True),
            ("Decimal(3,2)", cast("decimal_to_int", "Int64"), 7, True),
            ("Decimal(3,2)", cast("decimal_to_int", "Int64"), 17, False),
            ("Utf8", cast("text_call", "Int32", "ParseInteger"), -42, True),
            ("String", cast("text_call", "Uint32", "ParseInteger"), 42, True),
            ("Date", cast("text_call", "Utf8", "FormatDate"), "2024-02-29", True),
            ("Date", cast("text_call", "Utf8", "FormatDate"), "2023-02-29", False),
        ):
            target_expr = Expr("literal", result_type=term.result_type, nullable=False, value=target)
            predicate = Expr("eq", (term, target_expr))
            for expr, needed in ((predicate, required), (Expr("and", (predicate, Expr("not", (predicate,)))), False)):
                with self.subTest(src=src, target=target, expr=expr):
                    a, b = (self.checked_filter(q, src, expr) for q in pair())
                    expected = "VERIFIED_BOUNDED" if needed else "UNKNOWN"
                    self.assertEqual(self.solve(a, b, 2, explicit=True).status, expected)
                    self.assertEqual(self.solve(a, b, 10**18).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_global_boolean_filter_can_bypass_the_only_checked_value(self):
        scalar = col("s")
        fallback = Expr("if_present", (scalar, Expr("bound", depth=0), TRUE), result_type="Bool", nullable=False)
        missing = Expr("null", result_type="Bool", nullable=True)
        yes = Expr("if", (TRUE, TRUE, missing), result_type="Bool", nullable=True)
        choice = Expr("if", (fallback, yes, missing), result_type="Bool", nullable=True)
        # TRUE and NULL differ as filter results. Under NOT the same
        # alternatives become FALSE and NULL, both of which discard a row.
        for predicate, expected in ((scalar, "VERIFIED_BOUNDED"), (fallback, "VERIFIED_BOUNDED"),
                                    (choice, "VERIFIED_BOUNDED"), (Expr("not", (choice,)), "UNKNOWN"),
                                    (Expr("or", (scalar, scalar)), "VERIFIED_BOUNDED"),
                                    (Expr("or", (scalar, Expr("not", (scalar,)))), "UNKNOWN"),
                                    (Expr("or", (col("p"), scalar)), "UNKNOWN")):
            a, b = (self.checked_filter(s, "Bool", predicate) for s in pair())
            for left, right in ((a, b), (b, a)):
                self.assertEqual(self.solve(left, right, 2, explicit=True).status, expected)
                self.assertEqual(self.solve(left, right, 10**18).status, expected)

    def test_or_needs_a_false_sibling_even_when_the_operand_is_required(self):
        from rbo_verifier.logical_scalar import read_conditions

        fields = {"p": Column("p", "Int64", False), "q": Column("q", "Int64", True)}
        gate = Expr("lt", (col("q"), col("p")))
        test = Expr("eq", (col("p"), col("s")))
        negated = Expr("not", (gate,))
        for sibling, expected in ((gate, negated), (negated, gate)):
            predicate = Expr("not", (Expr("or", (test, sibling)),))
            conditions = read_conditions(predicate, Column("s", "Int64", True), fields)
            self.assertEqual(conditions, (expected,))
        field = Column("s", "Int64", True)
        self.assertIsNone(read_conditions(Expr("or", (test, test)), field, fields).gates)
        unrelated = Expr("exists", (col("unrelated"),))
        self.assertIsNone(read_conditions(Expr("or", (test, unrelated)), field, fields))

    def test_optional_choices_cannot_leak_bound_values_or_skip_presence(self):
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.logical_scalar import read_conditions

        fields = {"p": Column("p", "Int64", False), "q": Column("q", "Int64", True)}
        bound = Expr("bound", depth=0)
        test = Expr("eq", (col("p"), col("s")))
        missing = Expr("null", result_type="Int64", nullable=True)
        lifted = Expr("if", (TRUE, bound, missing), result_type="Int64", nullable=True)
        fallback = Expr("if_present", (col("q"), lifted, col("s")), result_type="Int64", nullable=True)
        other = Expr("rem", (col("p"), col("q")), result_type="Int64", nullable=True)

        def needs(predicate):
            infer_expression(predicate, {**fields, "s": Column("s", "Int64", True)}, "predicate")
            return read_conditions(predicate, Column("s", "Int64", True), fields)

        self.assertEqual(needs(Expr("eq", (other, fallback))), (
            Expr("exists", (other,)), Expr("not", (Expr("exists", (col("q"),)),))))
        coalesce = Expr("if_present", (test, bound, TRUE), result_type="Bool", nullable=False)
        self.assertEqual(needs(coalesce), ())
        self.assertIsNone(needs(replace(coalesce, args=(test, TRUE, TRUE))))
        self.assertIsNone(needs(replace(coalesce, args=(test, bound, coalesce))).gates)
        inside = replace(test, args=(bound, col("s")))
        self.assertIsNone(needs(replace(coalesce, args=(col("q"), inside, replace(missing, result_type="Bool")),
                                       nullable=True)))
        self.assertIsNone(needs(Expr("if", (test, test, TRUE), result_type="Bool", nullable=True)).gates)
        self.assertIsNone(needs(Expr("eq", (other, replace(other, args=(col("s"), col("p")))))).gates)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_returned_scalar_can_have_a_guaranteed_probe(self):
        for use in (self.same_table, self.singleton):
            raw, checked = map(use, self.returned_pair())
            for left, right in ((raw, checked), (checked, raw)):
                proof = verify.build_transformation_pair_problem(
                    left, right, 10**18, observation_snapshot=left, structural_only=True)
                self.assertEqual(proof.proof_method, "logical_global_scalar_congruence")
                self.assertFalse(proof.soundness_exclusions)
                self.assertEqual(self.solve(left, right, explicit=True).status, "VERIFIED_BOUNDED")
            *prefix, result = checked.plan.nodes
            three = Expr("literal", result_type="Int64", nullable=False, value=3)
            wrong = replace(result, columns=(Projection("p", three), Projection("result", col("s"))))
            changed = replace(checked, plan=replace(checked.plan, nodes=(*prefix, wrong)))
            for explicit in (False, True):
                mismatch = self.solve(raw, changed, explicit=explicit)
                self.assertEqual(mismatch.status, "COUNTEREXAMPLE")
                self.assertIsNone(mismatch.witness_error_side)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_returned_scalar_with_independent_probe_needs_a_timing_contract(self):
        raw, checked = self.returned_pair()
        self.assertEqual(search(raw, checked)["status"], "CANDIDATE")
        for explicit in (False, True):
            self.assertEqual(self.solve(raw, checked, explicit=explicit).status, "UNKNOWN")
        for timing, expected in (("producer", "COUNTEREXAMPLE_CONDITIONAL"),
                                 ("consumer", "VERIFIED_BOUNDED_CONDITIONAL")):
            result = verify_timing(raw, checked, raw, 10**18, SOLVER, 5000, 5000, timing)
            self.assertEqual(result["status"], expected)
            if timing == "consumer":
                self.assertEqual(result["proof_method"], "scalar_demand_congruence")
            else:
                self.assertFalse(result["witness"]["P"])
                self.assertEqual(len(result["witness"]["T"]), 2)
            with mock.patch("native_adapter.scalar_timing._structural", return_value=False):
                small = verify_timing(raw, checked, raw, 2, SOLVER, 5000, 5000, timing)
                self.assertEqual(small["status"], expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_a_visible_copy_must_survive_the_limit_to_force_an_error(self):
        _, returned = self.returned_pair()
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        order = (SortOrder("p", True, True),)
        top = Sort("sorted", returned.plan.root, order, one, "undefined")
        take = Limit("take", top.id, one, one, "undefined")
        for suffix, visible in (((), True), ((top,), True), ((replace(top, limit=replace(one, value=0)),), False),
                                ((top, take), False), ((replace(take, input=returned.plan.root, offset=None),), False)):
            nodes = (*returned.plan.nodes, *suffix)
            side = replace(returned, unordered_result=not suffix,
                           plan=replace(returned.plan, nodes=nodes, root=nodes[-1].id))
            for explicit in (False, True):
                result = self.solve(side, self.dedup(side), explicit=explicit)
                if visible:
                    self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))
                    self.assertTrue(result.witness["P"])
                else:
                    self.assertEqual(result.status, "UNKNOWN")
        hidden = replace(returned, plan=replace(returned.plan, output=("p",)))
        self.assertEqual(self.solve(hidden, self.dedup(hidden)).status, "UNKNOWN")
        no_rows = TableRowBounds(2, {"P": 0})
        self.assertEqual(self.solve(returned, self.dedup(returned), no_rows).status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_follow_the_checked_field_through_copies_after_the_cross(self):
        left, right = map(self.same_table, pair())
        *prefix, test = right.plan.nodes
        for source in ("s", "p"):
            copy = Project("copy", test.input, (Projection("p", col("p")), Projection("alias", col(source))), False)
            use = replace(test, input=copy.id, predicate=Expr("eq", (col("p"), col("alias"))))
            after = replace(right, plan=replace(right.plan, nodes=(*prefix, copy, use)))
            proof = verify.build_transformation_pair_problem(
                left, after, 10**18, 5000, observation_snapshot=left, structural_only=True)
            explicit = self.solve(left, after, explicit=True)
            if source == "s":
                self.assertEqual(proof.proof_method, "logical_global_scalar_congruence")
                self.assertEqual(explicit.status, "VERIFIED_BOUNDED")
            else:
                self.assertIsNone(proof)
                self.assertEqual(explicit.status, "UNKNOWN")

    @staticmethod
    def same_table(s, predicate=None):
        lookup, probe, *tail = s.plan.nodes
        probe = Scan(probe.id, "T", (ScanColumn("v", "p"),), predicate, None)
        return replace(s, plan=replace(s.plan, nodes=(lookup, probe, *tail)))

    @classmethod
    def filtered(cls, s, *excluded, unique=True):
        gates = [Expr("not", (Expr("eq", (col("p"), Expr("literal", result_type="Int64", nullable=False, value=i))),))
                 for i in excluded]
        s = cls.same_table(s, gates[0] if len(gates) == 1 else Expr("and", tuple(gates)))
        table, *rest = s.tables
        if unique:
            table = replace(table, unique_keys=(UniqueKey(("v",), False),))
        return replace(s, tables=(table, *rest))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_two_lookup_rows_force_a_probe_if_only_one_key_is_excluded(self):
        for inputs in (pair(), self.returned_pair()):
            a, b = (self.filtered(s, 7) for s in inputs)
            for left, right in ((a, b), (b, a)):
                self.assertIsNone(verify.build_transformation_pair_problem(
                    left, right, 10**18, observation_snapshot=left, structural_only=True))
                for bound in (10**18, TableRowBounds(10**18, {"P": 0})):
                    p = verify.build_transformation_pair_problem(left, right, bound, observation_snapshot=left)
                    self.assertEqual(p.proof_method, "logical_guarded_congruence")
                    self.assertEqual(p.solver_row_bound, 2)
                    self.assertEqual(len(p.witness["T"]), 2)
                    branch, = p.soundness_exclusions
                    side = "after" if left is a else "before"
                    self.assertEqual(branch.scalar_guard, ScalarGuard(side, "checked", GuardKind.UNPROBED))
                    self.assertEqual(verify.solve(p, SOLVER, bound, 5000).status, "VERIFIED_BOUNDED")
                explicit = verify.build_transformation_pair_problem(
                    left, right, 3, observation_snapshot=left, explicit_rows=True)
                self.assertIsNone(explicit.solver_row_bound)
                self.assertEqual(len(explicit.witness["T"]), 3)
                self.assertEqual(verify.solve(explicit, SOLVER, 3, 5000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_two_unread_rows_still_exclude_a_proof(self):
        for omitted, unique in (((7,), False), ((7, 8), True)):
            left, right = (self.filtered(s, *omitted, unique=unique) for s in pair())
            self.assertEqual(self.solve(left, right, 3, explicit=True).status, "UNKNOWN")
            self.assertEqual(self.solve(left, right, 10**18).status, "UNKNOWN")

    @staticmethod
    def joined_lookup(s):
        # DISTINCT b.v from T a JOIN T b ON a.x=b.v WHERE a.v<0 AND b.v>0.
        # Two different positive keys require two different negative sources.
        table, *rest = s.tables
        table = replace(table, columns=(*table.columns, Column("x", "Int64", False)),
                        unique_keys=(UniqueKey(("v",), False),))
        lookup, *tail = s.plan.nodes
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        a = Scan("a", "T", (ScanColumn("v", "k"), ScanColumn("x", "x")), Expr("lt", (col("k"), zero)), None)
        b = replace(lookup, id="b", predicate=Expr("gt", (col("v"), zero)))
        join = Join("pairs", "a", "b", "inner", (JoinKey("x", "v"),), TRUE)
        distinct = Aggregate(lookup.id, join.id, ("v",), (), "undefined", False)
        plan = replace(s.plan, nodes=(a, b, join, distinct, *tail))
        return replace(s, tables=(table, *rest), plan=plan)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_self_join_needs_four_rows_for_an_unread_scalar(self):
        from rbo_verifier import guard_probe

        a, b = map(self.joined_lookup, pair())
        for left, right in ((a, b), (b, a)):
            for n in (3, 4):
                result = self.solve(left, right, n, explicit=True)
                self.assertEqual(result.status, "VERIFIED_BOUNDED" if n == 3 else "UNKNOWN")
            for cap in (3, 4, 10**18):
                bound = TableRowBounds(10**18, {"T": cap, "P": 0})
                p = verify.build_transformation_pair_problem(left, right, bound, observation_snapshot=a)
                self.assertEqual((p.solver_row_bound, len(p.witness["T"])), (4, min(4, cap)))
                self.assertEqual(verify.solve(p, SOLVER, bound, 5000).status,
                                 "VERIFIED_BOUNDED" if cap == 3 else "UNKNOWN")
            sample = guard_probe.prepare(left, right, a, bound, 5000)
            example = guard_probe.check(sample, SOLVER, bound, 5000)["guard_example"]
            self.assertEqual(example["sample_bounds"]["row_bound"], 4)
            rows = example["witness"]["T"]
            self.assertEqual(len(rows), 4)
            targets = {r["x"] for r in rows if r["v"] < 0}
            self.assertEqual(len(targets & {r["v"] for r in rows if r["v"] > 0}), 2)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_union_occurrences_can_share_one_base_row(self):
        def duplicate(s):
            scan, *tail = s.plan.nodes
            arm = UnionInput("source", ("v",))
            union = UnionAll(scan.id, (arm, arm), ("v",), False)
            return replace(s, plan=replace(s.plan, nodes=(replace(scan, id="source"), union, *tail)))

        a, b = map(duplicate, pair())
        bound = TableRowBounds(10**18, {"T": 1})
        p = verify.build_transformation_pair_problem(a, b, bound, observation_snapshot=a)
        self.assertEqual(p.solver_row_bound, 2)
        self.assertEqual(verify.solve(p, SOLVER, bound, 5000).status, "UNKNOWN")
        self.assertEqual(self.solve(a, b, 1, explicit=True).status, "UNKNOWN")

    def test_outer_join_and_unbounded_product_do_not_use_the_cutoff(self):
        from rbo_verifier.global_scalar import guard_reduction

        for kind in ("left", "cross"):
            def change(snapshot):
                s = self.joined_lookup(snapshot)
                a, b, join, distinct, *rest = s.plan.nodes
                join = replace(join, kind=kind, keys=() if kind == "cross" else join.keys)
                # Count a required field, including on a padded row. The
                # product can exceed Uint64 before any guard can be checked.
                value = Project(distinct.id, join.id, (Projection("v", col("k")),), False)
                return replace(s, plan=replace(s.plan, nodes=(a, b, join, value, *rest)))

            a, b = map(change, pair())
            self.assertIsNone(guard_reduction(ValidatedPlan(a), ValidatedPlan(b), 10**18, (a, b)))

    @staticmethod
    def grouped_lookup(snapshot, *, hidden_key=False):
        table, *rest = snapshot.tables
        table = replace(table, columns=(*table.columns, Column("w", "Int64", False)))
        lookup, probe, *tail = snapshot.plan.nodes
        scan = replace(lookup, id="source", columns=(*lookup.columns, ScanColumn("w", "w")))
        groups = Aggregate("groups", scan.id, ("v", "w"), (), "undefined", False)
        if hidden_key:
            # Two groups can return the same v after projecting w away.
            second = Project(lookup.id, groups.id, (Projection("v", col("v")),), False)
        else:
            second = Aggregate(lookup.id, groups.id, ("v",), (), "undefined", False)
        unique_probe = Aggregate(probe.id, "probes", ("p",), (), "undefined", False)
        nodes = (scan, groups, second, replace(probe, id="probes"), unique_probe, *tail)
        return replace(snapshot, tables=(table, *rest), plan=replace(snapshot.plan, nodes=nodes))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_distinct_lookup_cutoff_preserves_group_occurrences(self):
        for hidden, skipped, expected in ((False, (7,), "VERIFIED_BOUNDED"),
                                          (False, (7, 8), "UNKNOWN"), (True, (7,), "UNKNOWN")):
            a, b = (self.grouped_lookup(self.filtered(s, *skipped, unique=False), hidden_key=hidden)
                    for s in self.returned_pair())
            for left, right in ((a, b), (b, a)):
                p = verify.build_transformation_pair_problem(left, right, 10**18, observation_snapshot=a)
                self.assertEqual(p.solver_row_bound, 2)
                self.assertEqual(verify.solve(p, SOLVER, 10**18, 5000).status, expected)
                self.assertEqual(self.solve(left, right, 3, explicit=True).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_projecting_out_a_key_cannot_replace_deduplication(self):
        raw, expanded = (self.filtered(s, 7, unique=False) for s in self.returned_pair())
        before = self.grouped_lookup(raw)
        wrong = self.grouped_lookup(expanded, hidden_key=True)
        for left, right, side in ((before, wrong, "after"), (wrong, before, "before")):
            p = verify.build_transformation_pair_problem(left, right, 3, observation_snapshot=before)
            self.assertIsNone(p.solver_row_bound)
            result = verify.solve(p, SOLVER, 3, 5000)
            self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", side))
            rows = result.witness["T"]
            values = {r["v"] for r in rows}
            self.assertEqual(len(values), 1)
            self.assertNotIn(7, values)
            self.assertGreater(len({r["w"] for r in rows}), 1)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_distinct_only_demands_a_visible_scalar_alias(self):
        from rbo_verifier.global_scalar import global_use

        def result(s, visible=True):
            aliases = (AggregateTrait("p", "distinct", "key", "Int64", False, False, False),
                       AggregateTrait("result", "distinct", "value", "Int64", True, False, False))
            group = Aggregate("unique", s.plan.root, ("p", "result"), aliases, "undefined", True)
            output = ("key", "value") if visible else ("key",)
            return replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, group), root=group.id, output=output))

        a, b = (self.grouped_lookup(self.filtered(s, 7, unique=False)) for s in self.returned_pair())
        self.assertEqual(self.solve(result(a), result(b), 10**18).status, "VERIFIED_BOUNDED")
        for s in (a, b):
            hidden = result(s, visible=False)
            self.assertIsNone(global_use(hidden, ValidatedPlan(hidden).schemas))

        # A global aggregate returns one row even on empty input. Reading
        # its COUNT alone does not demand the checked field on any row.
        count = Aggregate("count", b.plan.root, (), (
            AggregateTrait("p", "count", "n", "Uint64", False, False, False),), "undefined", False)
        counted = replace(b, plan=replace(b.plan, nodes=(*b.plan.nodes, count), root=count.id, output=("n",)))
        self.assertIsNone(global_use(counted, ValidatedPlan(counted).schemas))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_cutoff_cannot_discharge_a_changed_result_or_a_wrapping_count(self):
        a, b = (self.filtered(s, 7) for s in pair())
        *prefix, test = b.plan.nodes
        wrong = replace(test, predicate=replace(test.predicate, kind="lt"))
        changed = replace(b, plan=replace(b.plan, nodes=(*prefix, wrong)))
        p = verify.build_transformation_pair_problem(a, changed, 3, observation_snapshot=a)
        self.assertIsNone(p.solver_row_bound)
        self.assertEqual(verify.solve(p, SOLVER, 3, 5000).status, "COUNTEREXAMPLE")
        with self.assertRaisesRegex(verify.VerificationError, "construction audit bound"):
            verify.build_transformation_pair_problem(a, b, 2**64, observation_snapshot=a)

    def test_cutoff_requires_the_exact_evaluated_guards(self):
        a, b = (self.filtered(s, 7) for s in pair())
        with mock.patch("rbo_verifier.scalar_failures.demanded_error", side_effect=lambda _, family, *args, **kw: family):
            with self.assertRaisesRegex(verify.VerificationError, "guard obligations"):
                verify.build_transformation_pair_problem(a, b, 3, observation_snapshot=a)

    @staticmethod
    def singleton(s):
        lookup, probe, *tail = s.plan.nodes
        unit = EmptySource("unit")
        one = Expr("literal", result_type="Int64", nullable=False, value=1)
        probe = Project(probe.id, unit.id, (Projection("p", one),), False)
        return replace(s, plan=replace(s.plan, nodes=(lookup, unit, probe, *tail)))

    @staticmethod
    def dedup(s):
        """A wrong rewrite whose only possible difference is an error."""
        lookup, *tail = s.plan.nodes
        unique = Aggregate("dedup", lookup.id, ("v",), (), "undefined", False)
        tail = [replace(n, input=unique.id) if n.id == "group" else n for n in tail]
        return replace(s, plan=replace(s.plan, nodes=(lookup, unique, *tail)))

    @staticmethod
    def solve(left, right, bound=2, *, explicit=False):
        problem = verify.build_transformation_pair_problem(
            left, right, bound, 5000, observation_snapshot=left, explicit_rows=explicit)
        return verify.solve(problem, SOLVER, bound, 5000)

    def test_large_proof_requires_a_probe_for_every_failing_lookup(self):
        for use in (self.same_table, self.singleton):
            raw, checked = map(use, pair())
            for left, right in ((raw, checked), (checked, raw)):
                problem = verify.build_transformation_pair_problem(
                    left, right, 10**18, observation_snapshot=left, structural_only=True)
                self.assertEqual(problem.proof_method, "logical_global_scalar_congruence")
                self.assertFalse(problem.soundness_exclusions)
                self.assertEqual(search(left, right, 10**18)["status"], "NO_CANDIDATE")
                self.assertIsNone(verify.build_transformation_pair_problem(
                    left, right, 2**64, observation_snapshot=left, structural_only=True))
        gate = Expr("eq", (col("p"), Expr("literal", result_type="Int64", nullable=False, value=1)))
        for a, b in (pair(), tuple(self.same_table(s, gate) for s in pair())):
            self.assertIsNone(verify.build_transformation_pair_problem(
                a, b, 10**18, observation_snapshot=a, structural_only=True))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_small_proofs_use_the_original_plans(self):
        for use in (self.same_table, self.singleton):
            raw, checked = map(use, pair())
            for left, right in ((raw, checked), (checked, raw)):
                self.assertEqual(self.solve(left, right, explicit=True).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_equal_error_domains_do_not_discharge_the_result_comparison(self):
        raw, checked = map(self.singleton, pair())
        *prefix, test = checked.plan.nodes
        wrong = replace(test, predicate=replace(test.predicate, kind="lt"))
        changed = replace(checked, plan=replace(checked.plan, nodes=(*prefix, wrong)))
        for explicit in (False, True):
            result = self.solve(raw, changed, explicit=explicit)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertIsNone(result.witness_error_side)
            self.assertEqual(len(result.witness["T"]), 1)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_duplicate_elimination_changes_a_demanded_error(self):
        filtered, joined = ScalarTimingTests.joined_pair()
        *prefix, join = joined.plan.nodes
        keyed = replace(join, keys=(JoinKey("p", "s"),), predicate=TRUE)
        flipped = replace(keyed, left=keyed.right, right=keyed.left, keys=(JoinKey("s", "p"),))
        for original in (filtered, joined, *(replace(joined, plan=replace(joined.plan, nodes=(*prefix, j)))
                                             for j in (keyed, flipped))):
            changed = self.dedup(original)
            for left, right, side in ((original, changed, "before"), (changed, original, "after")):
                for explicit in (False, True):
                    result = self.solve(left, right, explicit=explicit)
                    self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", side))
                    v, w = result.witness["T"]
                    self.assertEqual(v, w)
                    self.assertTrue(result.witness["P"])
            self.assertEqual(self.solve(original, changed, TableRowBounds(2, {"P": 0})).status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_explicit_sort_must_consume_the_comparison(self):
        _, s = pair()
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        order = (SortOrder("p", True, True),)
        sort = Sort("sorted", s.plan.root, order, None, "undefined")
        take = Limit("take", sort.id, one, None, "undefined")
        for suffix in ((sort,), (replace(sort, limit=one),), (sort, take)):
            before = replace(s, unordered_result=False,
                             plan=replace(s.plan, nodes=(*s.plan.nodes, *suffix), root=suffix[-1].id))
            for explicit in (False, True):
                result = self.solve(before, self.dedup(before), explicit=explicit)
                self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))
                self.assertTrue(result.witness["P"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_suppressed_probe_keeps_the_count_exclusion(self):
        _, s = pair()
        *prefix, test = s.plan.nodes
        false = replace(TRUE, value=False)
        lazy = replace(test, predicate=Expr("and", (false, test.predicate)))
        zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
        stop = Sort("sorted", test.id, (SortOrder("p", True, True),), zero, "undefined")
        take = Limit("take", test.id, replace(zero, value=1), None, "undefined")
        for before in (replace(s, plan=replace(s.plan, nodes=(*prefix, lazy))),
                       replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, take), root=take.id)),
                       replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, stop), root=stop.id))):
            for explicit in (False, True):
                result = self.solve(before, self.dedup(before), explicit=explicit)
                self.assertEqual(result.status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_only_a_present_comparison_operand_forces_the_check(self):
        filtered, joined = ScalarTimingTests.joined_pair()
        *prefix, test = filtered.plan.nodes
        negative = replace(test, predicate=Expr("not", (test.predicate,)))
        negated = replace(filtered, plan=replace(filtered.plan, nodes=(*prefix, negative)))
        *prefix, join = joined.plan.nodes
        keyed = replace(join, keys=(JoinKey("p", "s"),), predicate=TRUE)
        for original in (filtered, negated, joined, replace(joined, plan=replace(joined.plan, nodes=(*prefix, keyed)))):
            t, p, a = original.tables
            nullable = replace(p, columns=(replace(p.columns[0], nullable=True),))
            source = replace(original, tables=(t, nullable, a))
            only_null = Expr("not", (Expr("exists", (col("p"),)),))
            nodes = tuple(replace(n, predicate=only_null) if n.id == "probe" else n for n in source.plan.nodes)
            masked = replace(source, plan=replace(source.plan, nodes=nodes))
            for explicit in (False, True):
                result = self.solve(source, self.dedup(source), explicit=explicit)
                self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))
                self.assertTrue(any(row["p"] is not None for row in result.witness["P"]))
                self.assertEqual(self.solve(masked, self.dedup(masked), explicit=explicit).status, "UNKNOWN")


class ScalarDemandTests(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_conditional_proof_without_a_conflict_keeps_short_circuiting_open(self):
        from native_adapter.cli import check_pair

        def guarded(s):
            s = GlobalScalarTests.same_table(s)
            *others, test = s.plan.nodes
            skip = Expr("lte", (col("p"), Expr("literal", result_type="Int64", nullable=False, value=2)))
            test = replace(test, predicate=Expr("or", (skip, test.predicate)))
            return replace(s, plan=replace(s.plan, nodes=(*others, test)))

        a, b = map(guarded, pair())
        def load(path, **kwargs):
            return (a, "a") if str(path) == "left" else (b, "b")

        # Both timing hypotheses demand the check on a nonempty filter
        # input. A lazy implementation could still skip the second term.
        args = ["left", "right", "--observation", "left", "--solver", SOLVER,
                "--row-bounds", "2", str(10**18), "--search-scalar-witness"]
        rc, data = check_pair(args, load)
        self.assertEqual(rc, 2)
        for result in data["results"]:
            self.assertEqual(result["status"], "UNKNOWN")
            self.assertNotIn("scalar_timing_example", result)
            proof = result["scalar_timing_proof"]
            self.assertEqual(proof["timing"], "independent")
            self.assertEqual(proof["status"], "VERIFIED_BOUNDED_CONDITIONAL")
            self.assertEqual(proof["row_bound"], result["row_bound"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_witness_search_explains_timing_once_without_changing_the_verdict(self):
        from native_adapter.cli import check_pair
        from native_adapter.scalar_demand import timing_example

        def check(plans, *flags):
            def load(path, **kwargs):
                return (plans[0], "a") if str(path) == "left" else (plans[1], "b")

            return check_pair(["left", "right", "--observation", "left", "--solver", SOLVER,
                               "--integer-range=T.v=7..7", "--integer-range=P.p=0..0", *flags], load)

        bounds = ("--row-bounds", "1", "2", str(10**18))
        for plans, conflict in ((pair(), "producer"), (pushed_filter(), "every_fixed_placement")):
            with self.subTest(conflict=conflict):
                expected = check(plans, *bounds)
                with mock.patch("native_adapter.scalar_demand.timing_example", wraps=timing_example) as search:
                    code, doc = check(plans, *bounds, "--search-scalar-witness")
                search.assert_called_once()
                one, two, large = doc["results"]
                self.assertNotIn("scalar_timing_example", one)
                self.assertEqual(two["status"], "UNKNOWN")
                self.assertNotIn("witness", two)
                example = two.pop("scalar_timing_example")
                self.assertEqual(example, large.pop("scalar_timing_example"))
                self.assertEqual((example["conflict"], example["row_bound"]), (conflict, 2))
                self.assertEqual(example["candidate"]["witness"]["T"], [{"v": 7}, {"v": 7}])
                if conflict == "producer":
                    self.assertNotIn("lookup_only", example)
                    self.assertEqual(example["outcomes"]["producer"], {"before": "success", "after": "error"})
                    full = large.pop("scalar_timing_proof")
                    self.assertEqual((full["status"], full["timing"]), ("VERIFIED_BOUNDED_CONDITIONAL", "consumer"))
                    self.assertEqual(full["row_bound"], 10**18)
                    self.assertEqual(full["integer_ranges"], large["integer_ranges"])
                    self.assertEqual(two.pop("scalar_timing_proof"), {
                        **full, "row_bound": 2, "implied_by_row_bound": 10**18})
                else:
                    self.assertEqual(example["timing_sensitive_side"], "after")
                    self.assertEqual(example["candidate"]["witness"]["P"], [{"p": 0}])
                    self.assertEqual(example["lookup_only"]["candidate"]["witness"]["P"], [])
                self.assertEqual((code, doc), expected)
        with mock.patch("native_adapter.scalar_demand.timing_example", side_effect=verify.SolverError("diagnostic")):
            self.assertEqual(check(pair(), "--search-scalar-witness"), check(pair()))
        code, result = check(pair(), "--rows", "2", "--search-scalar-witness", "--table-rows=T=1")
        self.assertEqual((code, result["status"]), (0, "VERIFIED_BOUNDED"))
        self.assertNotIn("scalar_timing_example", result)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_timing_proof_is_not_inferred_from_either_a_sample_or_a_smaller_proof(self):
        from native_adapter.cli import check_pair

        before, after = pair()

        def load(path, **kwargs):
            return (before, "a") if str(path) == "left" else (after, "b")

        # COUNT may wrap at 2**64. At that bound a small producer
        # conflict says nothing about the consumer proof.
        with mock.patch("native_adapter.scalar_timing._problem", side_effect=AssertionError("unexpected SMT")):
            code, result = check_pair(["left", "right", "--observation", "left", "--solver", SOLVER,
                                       "--search-scalar-witness", "--row-bounds", "2", "22", str(2**64)], load)
        self.assertEqual(code, 2)
        small, medium, huge = result["results"]
        self.assertEqual(small["scalar_timing_proof"]["implied_by_row_bound"], 22)
        self.assertEqual(medium["scalar_timing_proof"]["row_bound"], 22)
        self.assertEqual(huge["scalar_timing_example"]["conflict"], "producer")
        self.assertNotIn("scalar_timing_proof", huge)

    def test_timing_example_needs_the_original_observation_bytes(self):
        from types import SimpleNamespace
        from rbo_verifier.cli import _explain_scalar_timing

        before, after = pair()
        options = SimpleNamespace(before="a", after="b", diagnostic_observation_snapshot="o",
                                  construction_timeout_ms=None)
        verdict = {"status": "UNKNOWN", "native_structure_sha256": {
            "before": "a", "after": "b", "observation": "original"}}
        plans = {"a": (before, "a"), "b": (after, "b"), "o": (before, "changed")}
        search = mock.Mock()
        _explain_scalar_timing(options, {2: verdict}, plans.__getitem__, search)
        search.assert_not_called()
        self.assertNotIn("scalar_timing_example", verdict)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_scalar_search_reuses_the_primary_observation_and_keeps_unknown(self):
        from native_adapter.cli import check_pair

        before, after = pair()
        anchor = ResultObservation(before.tables, ValidatedPlan(before).output_schema, False, {}, None)
        def load(path, **kwargs):
            if str(path) == "original":
                self.assertTrue(kwargs.get("observation"))
                return anchor, "c"
            return (before, "a") if str(path) == "left" else (after, "b")

        _, doc = check_pair(["left", "right", "--observation", "original", "--solver", SOLVER,
                             "--search-scalar-witness", "--rows", "2"], load)
        self.assertEqual(doc["status"], "UNKNOWN")
        self.assertEqual(doc["native_structure_sha256"]["observation"], "c")
        self.assertEqual(doc["scalar_timing_example"]["conflict"], "producer")
        self.assertNotIn("witness", doc)

    def test_wide_example_never_flows_to_a_smaller_inconclusive_bound(self):
        from types import SimpleNamespace
        from rbo_verifier.cli import _explain_scalar_timing

        before, after = pair()
        options = SimpleNamespace(before="a", after="b", diagnostic_observation_snapshot="a",
                                  solver="unused", timeout_ms=1000, construction_timeout_ms=None)
        verdict = {"status": "UNKNOWN", "native_structure_sha256": {"before": "a", "after": "b", "observation": "a"}}
        plans = {"a": (before, "a"), "b": (after, "b")}
        example = {"row_bound": 4}
        search = mock.Mock(return_value=(example, None))
        results = {n: dict(verdict) for n in (2, 3, 4, 100)}
        results[100]["guard_example"] = {"witness": {"T": [{"v": n} for n in range(4)]}}
        with mock.patch("rbo_verifier.cli.resolve_input_bounds", return_value=100):
            _explain_scalar_timing(options, results, plans.__getitem__, search)
        self.assertEqual(search.call_args.kwargs["candidate_rows"], 4)
        self.assertEqual([n for n, result in results.items() if "scalar_timing_example" in result], [4, 100])

    def test_validate_anchor_even_without_guards(self):
        before, _ = pair()
        self.assertEqual(search(before, before)["status"], "NO_GUARD")
        wrong = replace(before, plan=replace(before.plan, output=()))
        with self.assertRaisesRegex(ValueError, "incompatible"):
            find_demand_input(before, before, wrong, 2, None, 5000, 5000)

    def test_one_lookup_row_needs_no_solver(self):
        for bound in (0, 1, TableRowBounds(10**18, {"T": 1})):
            result = search(*pair(), bound)
            self.assertEqual(result["status"], "NO_CANDIDATE")
            self.assertEqual(result["proof_method"], "scalar_guard_cardinality")
            self.assertFalse(result["attempts"])

    def test_streaming_limit_is_outside_timing_model(self):
        before, after = pair()
        limit = Limit("take", after.plan.root, Expr("literal", result_type="Uint64", nullable=False, value=1),
                      None, "undefined")
        plan = replace(after.plan, nodes=(*after.plan.nodes, limit), root=limit.id)
        with self.assertRaisesRegex(ValueError, "streaming"):
            search(before, replace(after, plan=plan))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_integer_operand_materialized_at_the_comparison(self):
        before, after = pair()
        add = Expr("add", (col("s"), col("p")), result_type="Int64", nullable=True)
        *prefix, test = before.plan.nodes
        before = replace(before, plan=replace(before.plan, nodes=(
            *prefix, replace(test, predicate=Expr("eq", (col("p"), add))))))
        *prefix, test = after.plan.nodes
        project = Project("operand", test.input, (Projection("p", col("p")), Projection("t", add)), False)
        test = replace(test, input=project.id, predicate=Expr("eq", (col("p"), col("t"))))
        after = replace(after, plan=replace(after.plan, nodes=(*prefix, project, test)))
        result = search(before, after)
        self.assertEqual(result["status"], "CANDIDATE")
        self.assertEqual(result["guards"][0]["consumers"], ["test"])
        self.assertEqual(result["outcomes"]["consumer"], {"before": "success", "after": "success"})
        self.assertEqual(result["outcomes"]["producer"], {"before": "success", "after": "error"})
        proof = verify_timing(before, after, before, 2, SOLVER, 5000, 5000, "consumer")
        self.assertEqual(proof["status"], "VERIFIED_BOUNDED_CONDITIONAL")

        # A dead computation or one made before another filter has
        # different demand. Do not silently use the later test for it.
        skipped = replace(test, id="early", predicate=TRUE)
        for nodes in ((*prefix, project, replace(test, predicate=TRUE)),
                      (*prefix, project, skipped, replace(test, input=skipped.id))):
            rejected = search(before, replace(after, plan=replace(after.plan, nodes=nodes)))
            self.assertEqual(rejected["status"], "UNKNOWN")
            self.assertIn("computed use", rejected["reason"])

    def test_computed_use_is_inconclusive(self):
        before, after = pair()
        nodes = after.plan.node_map()
        nodes["alias"] = replace(nodes["alias"], columns=(
            Projection("s", Expr("eq", (col("value"), col("value")))),))
        nodes["test"] = replace(nodes["test"], predicate=col("s"))
        result = search(before, replace(after, plan=replace(after.plan, nodes=tuple(nodes.values()))))
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertIn("computed use", result["reason"])

    def test_partial_absence_never_rules_out_full_bound(self):
        def inconclusive(problem, branches, *args, **kwargs):
            for branch in branches:
                yield SolverQuery("unknown", {}, "timeout") if branch.name == "full" else SolverQuery("unsat", {})

        with mock.patch("native_adapter.scalar_demand.verify.query_diagnostic_obligations", inconclusive):
            result = search(*pair(), 3)
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertEqual(result["reason"], "timeout")
        self.assertEqual([a["row_bound"] for a in result["attempts"] if a["search"] == "full"], [2, 3])

    def test_pair_and_capture_options_are_exclusive(self):
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as caught:
            main(["find-scalar-input", "a", "b", "--observation", "a", "--capture", "c", "--solver", "z3"])
        self.assertEqual(caught.exception.code, 2)
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as caught:
            main(["find-scalar-input", "--paired", "--capture", "c", "--solver", "z3"])
        self.assertEqual(caught.exception.code, 2)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_paired_search_fixes_lookup_and_flips_only_the_unchecked_side(self):
        before, after = pushed_filter()
        bound = TableRowBounds(10**18, {"P": 1, "A": 0}, integer_ranges={("T", "v"): (7, 7), ("P", "p"): (0, 0)})
        for left, right, side, other in ((before, after, "after", "before"), (after, before, "before", "after")):
            result = find_demand_input(left, right, left, bound, SOLVER, 5000, 5000, paired=True)
            self.assertEqual(result["status"], "CANDIDATE")
            self.assertEqual(result["timing_sensitive_side"], side)
            self.assertEqual(result["shared_lookup_tables"], ["T"])
            self.assertEqual(result["attempts"][-1]["row_bound"], 2)
            sparse = result["lookup_only"]
            self.assertEqual(sparse["guards"], result["guards"])
            for view, probe, outcome in ((sparse, [], "success"), (result, [{"p": 0}], "error")):
                self.assertEqual(view["candidate"]["witness"], {"T": [{"v": 7}, {"v": 7}], "P": probe, "A": []})
                self.assertEqual(view["outcomes"]["consumer"], {side: "success", other: outcome})
                self.assertEqual(view["outcomes"]["producer"], {side: "error", other: outcome})
                self.assertTrue(view["guards"][0]["count_exceeded"])
                self.assertFalse(view["guards"][0]["has_consumer_input"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_single_timing_example_need_not_have_a_paired_conflict(self):
        before, after = pair()
        self.assertEqual(search(before, after)["status"], "CANDIDATE")
        for a, b, bound in ((before, after, 2), (*pushed_filter(), TableRowBounds(2, {"P": 0})),
                            (*pushed_filter(), TableRowBounds(2, {}, integer_ranges={("P", "p"): (1, 1)}))):
            report = find_demand_input(a, b, a, bound, SOLVER, 5000, 5000, paired=True)
            self.assertEqual(report["status"], "NO_CANDIDATE")
            self.assertEqual(report["attempts"][-1]["status"], "UNSAT")
            self.assertNotIn("lookup_only", report)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_paired_search_shares_parameters_and_tracks_indexes_by_base_table(self):
        def indexed(snapshot):
            tables = []
            for table in snapshot.tables:
                keys = (table.columns[0].name,)
                base = replace(table, primary_key=keys, unique_keys=(UniqueKey(keys, False),))
                tables.extend((base, replace(base, name="index_" + table.name, derived_from=table.name)))
            nodes = snapshot.plan.node_map()
            for key in ("lookup", "probe"):
                scan = nodes[key]
                nodes[key] = replace(scan, table="index_" + scan.table)
            return replace(snapshot, tables=tuple(tables), plan=replace(snapshot.plan, nodes=tuple(nodes.values())))

        parameter = Expr("parameter", parameter="$key", result_type="Int64", nullable=False)
        before, after = map(indexed, pushed_filter(parameter))
        report = find_demand_input(before, after, before, 2, SOLVER, 5000, 5000, paired=True)
        self.assertEqual(report["status"], "CANDIDATE")
        full = report["candidate"]
        sparse = report["lookup_only"]["candidate"]
        self.assertEqual(report["shared_lookup_tables"], ["T"])
        self.assertEqual(full["parameters"], sparse["parameters"])
        self.assertEqual(full["witness"]["T"], sparse["witness"]["T"])
        self.assertTrue(full["witness"]["P"])
        self.assertFalse(sparse["witness"]["P"])
        self.assertEqual(set(sparse["witness"]), {"T", "P", "A"})

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_paired_search_keeps_membership_input_used_by_the_lookup(self):
        before, after = pushed_filter()
        nodes = after.plan.node_map()
        allowed = Scan("allowed", "A", (ScanColumn("k", "k"),), None, None)
        keep = Filter("keep", "lookup", col("member"))
        member = InSubplan("member", allowed.id, SubplanOutput("v", "Int64", False),
                           SubplanOutput("k", "Int64", False), (keep.id,))
        nodes.update({allowed.id: allowed, keep.id: keep, "group": replace(nodes["group"], input=keep.id)})
        after = replace(after, plan=replace(after.plan, nodes=tuple(nodes.values()), subplans=(member,)))
        report = find_demand_input(before, after, before, 2, SOLVER, 5000, 5000, paired=True)
        self.assertEqual(report["status"], "CANDIDATE")
        self.assertEqual(report["shared_lookup_tables"], ["A", "T"])
        sparse = report["lookup_only"]["candidate"]["witness"]
        self.assertTrue(sparse["A"])
        self.assertEqual(sparse["A"], report["candidate"]["witness"]["A"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_paired_cli_includes_both_databases_and_archive_identities(self):
        before, after = pushed_filter()
        with mock.patch("native_adapter.cli.load_for_verification", side_effect=[(before, "a"), (after, "b")]):
            with redirect_stdout(io.StringIO()) as out:
                status = main(["find-scalar-input", "left", "right", "--observation", "left",
                               "--solver", SOLVER, "--paired"])
        self.assertEqual(status, 0)
        report = json.loads(out.getvalue())
        self.assertEqual(report["scope"], "logical_scalar_demand_pair")
        self.assertEqual(report["native_structure_sha256"], {"before": "a", "after": "b", "observation": "a"})
        for view in (report, report["lookup_only"]):
            self.assertEqual(len(view["candidate"]["witness"]["T"]), 2)
        self.assertNotEqual(report["candidate"]["witness"]["P"], report["lookup_only"]["candidate"]["witness"]["P"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_two_identical_rows_and_an_empty_probe(self):
        before, after = pair()
        bound = TableRowBounds(10**18, {"P": 0}, integer_ranges={("T", "v"): (7, 7)})
        for left, right, side in ((before, after, "after"), (after, before, "before")):
            result = search(left, right, bound)
            self.assertEqual(result["status"], "CANDIDATE")
            self.assertEqual(result["row_bound"], 10**18)
            self.assertEqual(result["attempts"][-1]["row_bound"], 2)
            self.assertEqual(result["candidate"]["witness"], {"T": [{"v": 7}, {"v": 7}], "P": [], "A": []})
            self.assertEqual(result["outcomes"]["consumer"], {"before": "success", "after": "success"})
            self.assertEqual(result["outcomes"]["producer"][side], "error")
            self.assertEqual(result["guards"], [{
                "side": side, "node": "checked", "column": "value", "consumers": ["test"],
                "count_exceeded": True, "has_consumer_input": False,
            }])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_leading_membership_matches_semijoin_but_swapping_tests_changes_demand(self):
        _, checked = pair()
        first = membership(checked, "first")
        conjunct = membership(checked, "conjunct")
        for left, right in ((first, conjunct), (conjunct, first)):
            problem = verify.build_transformation_pair_problem(
                left, right, 2, observation_snapshot=conjunct, structural_only=True,
            )
            self.assertEqual(problem.proof_method, "logical_checked_filter_congruence")
        control = search(conjunct, first)
        self.assertEqual(control["status"], "NO_CANDIDATE")
        self.assertEqual(control["attempts"][-1]["search"], "full")
        result = search(first, membership(checked, "last"))
        self.assertEqual(result["status"], "CANDIDATE")
        self.assertEqual(result["outcomes"], {
            "consumer": {"before": "success", "after": "error"},
            "producer": {"before": "error", "after": "error"},
        })
        self.assertEqual([g["has_consumer_input"] for g in result["guards"]], [False, True])
        self.assertEqual(result["attempts"][0]["status"], "UNSAT")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_cli_retains_digests_and_both_hypotheses(self):
        before, after = pair()
        out = io.StringIO()
        with mock.patch("native_adapter.cli.load_for_verification", side_effect=[(before, "a"), (after, "b")]) as load:
            with redirect_stdout(out):
                status = main(["find-scalar-input", "left", "right", "--observation", "left", "--solver", SOLVER])
        self.assertEqual(status, 0)
        self.assertEqual(load.call_args_list, [mock.call(Path("left")), mock.call(Path("right"))])
        report = json.loads(out.getvalue())
        self.assertEqual(report["native_structure_sha256"], {"before": "a", "after": "b", "observation": "a"})
        self.assertEqual(report["scope"], "logical_scalar_demand")
        self.assertEqual(report["status"], "CANDIDATE")
        self.assertEqual(set(report["outcomes"]), {"producer", "consumer"})
