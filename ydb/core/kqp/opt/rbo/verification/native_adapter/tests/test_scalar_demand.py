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
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, InSubplan, Join, JoinKey, Limit, Plan, Project, Projection,
    ScalarSubplan, Scan, ScanColumn, Snapshot, SubplanOutput, Table, UniqueKey,
)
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


class ScalarDemandTests(unittest.TestCase):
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
        control = search(membership(checked, "conjunct"), first)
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
