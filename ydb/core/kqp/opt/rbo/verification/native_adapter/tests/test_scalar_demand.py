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
    ScalarSubplan, Scan, ScanColumn, Snapshot, SubplanOutput, Table,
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
