import hashlib
import io
import json
import os
import sqlite3
import tempfile
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from native_adapter.cli import main
from native_adapter.group_csv import check_group_files
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE, Column, ExistsSubplan, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Join, JoinKey, Limit, Plan, Project, Projection, ResultObservation, Scan, ScanColumn, Snapshot, Sort, SortOrder,
    Stage, StageEdge, StageGraph, StageOutput, Table, UnionAll, UnionInput, VarianceStateType,
)


def col(name):
    return Expr("column", column=name)


class GroupCsvTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.table = Table("events", (Column("k", "Uint64", True), Column("name", "Utf8", True)), ())
        self.left = Scan("a", "events", (ScanColumn("k", "ak"), ScanColumn("name", "an")), None, None)
        self.right = Scan("b", "events", (ScanColumn("k", "bk"),), None, None)
        self.yes = Expr("literal", result_type="Bool", value=True)
        self.join = Join("j", "a", "b", "inner", (JoinKey("ak", "bk"),), self.yes)
        self.a = self.root / "a"
        self.b = self.root / "b"
        self.a.write_text('k|name\n18446744073709551615|é\n|x\n1|x\n18446744073709551614|y\n')
        self.b.write_text('name|k\né|18446744073709551615\nz|\\N\n')

    def check(self, nodes, keys, maximum=100, bound=100):
        snap = Snapshot((self.table,), Plan(tuple(nodes), nodes[-1].id, tuple(keys), ()))
        group = {"input": nodes[-1].id, "keys": keys}
        slot = {"result_ordinal": 0, "initial_aggregates": [group]}
        return check_group_files([("events", self.a), ("events", self.b)], [slot], [(snap, snap)],
                                 [self.table], TableRowBounds(bound, {}), maximum, "|", 10000)

    def test_self_join_across_shards_nulls_and_wide_integers(self):
        nodes = [self.left, self.right, self.join]
        report = self.check(nodes, ["ak"], maximum=3)
        check, = report["checks"]
        self.assertEqual((check["upper_group_rows"], check["joined_rows_upper"]), (4, 6))
        self.assertFalse(report["satisfied"])
        self.assertEqual(report["tables"][0]["files"][1]["sha256"], hashlib.sha256(self.b.read_bytes()).hexdigest())
        nodes[-1] = replace(self.join, keys=(JoinKey("ak", "bk", True),))
        report = self.check(nodes, ["ak"], maximum=4)
        self.assertTrue(report["satisfied"])
        self.assertEqual(report["checks"][0]["joined_rows_upper"], 10)
        self.assertFalse(self.check(nodes, ["ak"], maximum=4, bound=5)["satisfied"])

    def test_constants_pushed_filters_and_opaque_conditions(self):
        wide = Expr("literal", value=18446744073709551615, result_type="Uint64")
        pushed = Expr("eq", (wide, col("hidden")))
        scan = replace(self.left, predicate=pushed, predicate_columns=(ScanColumn("k", "hidden"),))
        choices = Expr("in", (col("an"), Expr("literal", result_type="Utf8", value="é")))
        filt = Filter("f", "a", Expr("and", (choices, Expr("or", (self.yes, self.yes)))))
        project = Project("p", "f", (Projection("alias", col("an")), Projection("other", wide)), True)
        result = self.check([scan, filt, project], ["alias", "other"], maximum=1)
        check, = result["checks"]
        self.assertEqual((check["joined_rows_upper"], check["upper_group_rows"], check["omitted_conjuncts"]), (2, 2, 1))
        self.assertEqual(len(check["retained_keys"]), 1)
        self.assertFalse(result["satisfied"])

    def test_cross_join_retains_rows_without_columns_and_ambiguous_text_nulls(self):
        a = replace(self.left, columns=())
        b = replace(self.right, columns=())
        j = replace(self.join, keys=(), kind="cross")
        check, = self.check([a, b, j], [], maximum=35)["checks"]
        self.assertEqual((check["upper_group_rows"], check["satisfied"]), (36, False))
        self.a.write_text('k|name\n2|\n3|\\N\n4|\\N\n')
        self.b.write_text('k|name\n')
        self.assertEqual(self.check([self.left], ["an"])["checks"][0]["upper_group_rows"], 3)

    def test_outer_join_and_invalid_source_fail_closed(self):
        with self.assertRaisesRegex(ValueError, "unsupported aggregate-input"):
            self.check([self.left, self.right, replace(self.join, kind="left")], ["ak"])
        self.a.write_text("k|name\n18446744073709551616|x\n")
        with self.assertRaisesRegex(ValueError, "outside Uint64"):
            self.check([self.left], ["ak"])
        self.a.write_text("name\nx\n")
        with self.assertRaisesRegex(ValueError, "missing required"):
            self.check([self.left], ["ak"])

    def test_shared_select_is_counted_once_per_parameter_vector(self):
        scans = [replace(self.left, predicate=Expr("eq", (col("ak"), Expr("literal", result_type="Uint64", value=n))))
                 for n in (1, 1, 2)]
        snapshots = [Snapshot((self.table,), Plan((scan,), "a", ("ak",), ())) for scan in scans]
        slots = [{"result_ordinal": i, "initial_aggregates": [{"input": "a", "keys": ["ak"]}]} for i in range(3)]
        db = sqlite3.connect(":memory:")
        statements = []
        db.set_trace_callback(statements.append)
        with patch("native_adapter.group_csv.sqlite3.connect", return_value=db):
            report = check_group_files([("events", self.a)], slots, [(s, s) for s in snapshots], [self.table],
                                       TableRowBounds(100, {}), 1, "|", 10000)
        self.assertEqual([c["upper_group_rows"] for c in report["checks"]], [1, 1, 0])
        self.assertEqual(sum(stmt.startswith("SELECT coalesce(max(n)") for stmt in statements), 2)


class LogicalAggregateInputsTest(unittest.TestCase):
    def test_rounding_sample_keeps_needed_join_multiplicity_and_requested_caps(self):
        from rbo_verifier.average_probe import _sample_bound

        target = {"input": "f", "argument": "v", "keys": []}
        sample = _sample_bound(self.before, 10, target)
        self.assertEqual((sample.default, dict(sample.caps)), (3, {"items": 1}))
        self.assertEqual(_sample_bound(self.before, 2, target).caps, {})
        self.assertEqual(_sample_bound(self.before, 10, dict(target, argument="ik")).caps, {})
        self.assertEqual(_sample_bound(self.before, 10, dict(target, keys=["k"])).caps, {})
        limited = TableRowBounds(10, {"sales": 2})
        self.assertEqual(_sample_bound(self.before, limited, target).caps, {"sales": 2})
        missing = TableRowBounds(10, {"items": 0})
        self.assertEqual(_sample_bound(self.before, missing, target).caps, {"items": 0})

    def setUp(self):
        tables = (Table("sales", (Column("k", "Int64", True), Column("v", "Int64", True)), ()),
                  Table("items", (Column("k", "Int64", True),), ()))
        self.scans = (Scan("s", "sales", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None),
                      Scan("i", "items", (ScanColumn("k", "ik"),), None, None))
        self.join = Join("j", "s", "i", "inner", (JoinKey("k", "ik"),), Expr("literal", result_type="Bool", nullable=False, value=True))
        cross = replace(self.join, kind="cross", keys=())
        match = Filter("f", "j", Expr("eq", (col("k"), col("ik"))))
        self.group = Aggregate("g", "j", ("k",), (
            AggregateTrait("v", "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE),
            AggregateTrait("v", "stddev_samp", "dev", "Double", True, False, False, VarianceStateType("Int64", True)),
        ), "undefined", False)
        self.sort = Sort("o", "g", (SortOrder("k", True, True),), Expr("literal", result_type="Uint64", nullable=False, value=5), "undefined")

        def plan(*nodes):
            return Snapshot(tables, Plan((*self.scans, *nodes), nodes[-1].id, ("k", "mean", "dev"), ()),
                            semantic_mode=BINARY64_SEMANTIC_MODE)

        self.before = plan(cross, match, replace(self.group, input="f"), self.sort)
        self.after = plan(self.join, self.group, self.sort)
        self.plans = {"before": self.before, "after": self.after, "anchor": self.after}
        self.args = ["before", "after", "--observation", "anchor"]

    def check(self, command, *args, status="VERIFIED_BOUNDED_CONDITIONAL"):
        def load(path, **kwargs):
            return self.plans[path.name], hashlib.sha256(path.name.encode()).hexdigest()

        with patch("native_adapter.cli.load_for_verification", side_effect=load), redirect_stdout(io.StringIO()) as out:
            code = main([command, *args])
        report = json.loads(out.getvalue())
        self.assertEqual((code, report["status"]), (2 if status == "UNKNOWN" else 0, status), report)
        if code:
            self.assertIn("reason", report)
            self.assertNotIn("proof_method", report)
        return report

    def _double_sum_plans(self, function="sum"):
        table = Table("sales", (Column("k", "Int64", True), Column("v", "Double", True)), ())
        scan = self.scans[0]
        trait = AggregateTrait("v", "sum", "total", "Double", True, True, False)
        group = replace(self.group, input=scan.id, aggregates=(trait,))
        unique = replace(group, id="unique", keys=("k", "v"), aggregates=())
        outer = replace(group, input=unique.id, aggregates=(replace(trait, function=function, distinct=False),))

        def plan(*nodes):
            return Snapshot((table,), Plan((scan, *nodes), group.id, ("k", "total"), ()),
                            semantic_mode=BINARY64_SEMANTIC_MODE)

        self.plans = {"before": plan(group), "after": plan(unique, outer), "anchor": plan(group)}

    def _separate_sums(self):
        """One shared visit becomes two independent visits, losing a correlation."""
        self._double_sum_plans()
        plan = self.plans["before"]
        scan, group = plan.plan.nodes
        first = replace(group.aggregates[0], distinct=False)
        total, other = traits = (first, replace(first, output="other"))
        output = ("k", total.output, other.output)
        before = replace(plan, plan=Plan((scan, replace(group, aggregates=traits)), group.id, output, ()))
        null = Expr("null", result_type="Double", nullable=True)
        nodes = [scan]
        arms = []
        for trait in traits:
            partial = replace(group, id=trait.output, aggregates=(trait,), phase="intermediate")
            columns = (Projection("k", col("k")), *(Projection(t.output, col(t.output) if t == trait else null)
                                                     for t in traits))
            pad = Project("pad_" + trait.output, partial.id, columns, False)
            nodes.extend((partial, pad))
            arms.append(UnionInput(pad.id, output))
        union = UnionAll("u", tuple(arms), output, False)
        final = replace(group, input=union.id, phase="final", aggregates=tuple(replace(t, input=t.output) for t in traits))
        project = Project("p", final.id, tuple(Projection(k, col(k)) for k in output), False)
        after = replace(plan, plan=Plan((*nodes, union, final, project), project.id, output, ()))
        self.plans = {"before": before, "after": after, "anchor": before}

    def _routed_moments(self):
        before = replace(self.before, unordered_result=True,
                         plan=replace(self.before.plan, nodes=self.before.plan.nodes[:-1], root=self.group.id))
        partial = replace(self.group, id="partial", phase="intermediate",
                          aggregates=tuple(replace(t, output=t.output + "1") for t in self.group.aggregates))
        final = replace(self.group, input=partial.id, phase="final",
                        aggregates=tuple(replace(t, input=t.output + "1") for t in self.group.aggregates))
        scans = tuple(Stage(n.id, (n.id,), (), (StageOutput(0, n.id),), "column") for n in self.scans)
        joined = Stage("joined", ("j", partial.id), ("s", "i"), (StageOutput(0, partial.id),), None)
        root = Stage("root", ("g",), (partial.id,), (StageOutput(0, "g"),), None)
        edges = (StageEdge("a", "s", "joined", 0, 0, 0, "map"),
                 StageEdge("b", "i", "joined", 0, 0, 1, "broadcast"),
                 StageEdge("c", "joined", "root", 0, 0, 0, "union_all", parallel=False))
        after = replace(before, plan=replace(before.plan, nodes=(*self.scans, self.join, partial, final)),
                        stage_graph=StageGraph("root", (*scans, joined, root), edges))
        self.plans = {"before": before, "after": after}
        return before, after

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_endpoint_rounding_example_keeps_the_complete_checked_premise(self):
        self._routed_moments()
        args = ["before", "after", "--solver", os.environ["RBO_Z3"]]
        result = self.check("verify-endpoint", *args, "--rows", "2", status="UNKNOWN")
        self.assertNotIn("witness", result)
        premise = result["conditional_proof"]
        self.assertEqual(premise["status"], "VERIFIED_BOUNDED_CONDITIONAL")
        example = result["rounding_example"]
        self.assertIn(example["group"], premise["results"][0]["initial_moment_inputs"])
        self.assertEqual(dict(example["counts"]), {2: 2, 1 << 53: 2})
        with patch("rbo_verifier.average_probe.prepare_endpoint") as search:
            for proof in result["restricted_proofs"].values():
                self.check("verify-endpoint", *args, *proof["replay_bounds"], status="VERIFIED_BOUNDED")
            self.check("verify-endpoint", *args, "--rows", "2", "--table-rows=items=1", status="VERIFIED_BOUNDED")
            self.check("verify-endpoint", *args, "--rows", "2", "--table-rows=items=0", "--explicit-rows",
                       status="VERIFIED_BOUNDED")
            search.assert_not_called()

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_changed_endpoint_or_failed_search_keeps_the_general_row_check(self):
        from rbo_verifier import average_probe, verify

        before, after = self._routed_moments()
        changed = replace(self.join, keys=(JoinKey("v", "ik"),))
        nodes = tuple(changed if n.id == changed.id else n for n in after.plan.nodes)
        other = replace(after, plan=replace(after.plan, nodes=nodes))
        self.assertEqual(average_probe.prepare_endpoint(before, other, 2, 5000), (None, None))
        for staged in (after, other):
            self.plans["after"] = staged
            with patch("rbo_verifier.average_probe.check", return_value=None) as search, \
                    patch("rbo_verifier.driver.solve", return_value=verify.Result("UNKNOWN", 2, reason="row check")) as solve:
                report = self.check("verify-endpoint", "before", "after", "--rows", "2",
                                    "--solver", os.environ["RBO_Z3"], status="UNKNOWN")
                self.assertEqual(search.called, staged is after)
                solve.assert_called_once()
                self.assertEqual(report["reason"], "row check")
                self.assertNotIn("rounding_example", report)

    def test_double_schedules_name_the_assumption_and_separate_the_key_projection(self):
        self._double_sum_plans()
        report = self.check("verify-reduction-schedules", *self.args, "--rows", "2")
        self.assertEqual(report["schedule_condition"], "joint_double_reduction_schedules_v1")
        self.assertIn("DISTINCT representatives", report["assumption"])
        self.assertEqual(report["schedule_independent_projection"]["columns"], ["k"])
        self._double_sum_plans("max")
        failed = self.check("verify-reduction-schedules", *self.args, "--rows", "2", status="UNKNOWN")
        self.assertNotIn("schedule_independent_projection", failed)

    def test_private_expansion_has_an_unconditional_visit_correspondence(self):
        self._double_sum_plans()
        report = self.check("verify", *self.args, "--rows", str(10**18), "--solver", "unused", status="VERIFIED_BOUNDED")
        self.assertEqual(report["proof_method"], "logical_distinct_reduction")
        self.assertEqual(report["proof_obligation"], "outcome_language_equality")
        self.assertNotIn("restricted_proofs", report)
        self.assertNotIn("conditional_proof", report)

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_unresolved_double_row_check_separates_key_and_conditional_proof(self):
        self._separate_sums()
        args = [*self.args, "--rows", "2", "--solver", os.environ["RBO_Z3"]]
        report = self.check("verify", *args, status="UNKNOWN")
        self.assertEqual(report["schedule_independent_projection"]["positions"], [0])
        self.assertNotIn("schedule_condition", report)
        standalone = self.check("verify-reduction-schedules", *self.args, "--rows", "2")
        proof = report["conditional_proof"]
        self.assertEqual(proof["schedule_condition"], "joint_double_reduction_schedules_v1")
        self.assertEqual(proof["matched_reductions"], standalone["matched_reductions"])
        self.assertEqual(proof, {k: standalone[k] for k in proof})
        proof = report["restricted_proofs"]["key_rows"]
        self.assertEqual(proof["replay_bounds"], ["--rows=2", "--max-key-rows=sales:k=1"])
        self.check("verify", *self.args, *proof["replay_bounds"], "--solver", "unused", status="VERIFIED_BOUNDED")
        explicit = self.check("verify", *args, "--explicit-rows", status="UNKNOWN")
        self.assertNotIn("schedule_independent_projection", explicit)
        self.assertNotIn("restricted_proofs", explicit)
        self.assertNotIn("conditional_proof", explicit)

    def test_optional_schedule_timeout_keeps_the_projection_and_reason(self):
        from rbo_verifier.explanations import explain_reductions
        from rbo_verifier.deadline import ConstructionTimeout

        report = {"status": "UNKNOWN", "reason": "unresolved"}
        with patch("rbo_verifier.conditional_proofs._matched_reductions", side_effect=ConstructionTimeout) as check:
            explain_reductions(report, (self.before, self.after), self.before, 2)
            standalone = self.check("verify-reduction-schedules", *self.args, "--rows", "2", status="UNKNOWN")
        self.assertEqual(check.call_count, 2)
        projection = report.pop("schedule_independent_projection")
        self.assertEqual(projection["columns"], ["k"])
        self.assertEqual(standalone["schedule_independent_projection"], projection)
        self.assertNotIn("matched_reductions", standalone)
        self.assertEqual(report, {"status": "UNKNOWN", "reason": "unresolved"})

    def test_schedules_and_projections_require_the_same_sorted_page(self):
        def page(snapshot, start, count, ascending=True):
            sort = replace(self.sort, order=(SortOrder("k", ascending, True),))
            limit = Limit("page", sort.id, replace(sort.limit, value=count), replace(sort.limit, value=start), "undefined")
            return replace(snapshot, plan=replace(snapshot.plan, nodes=(*snapshot.plan.nodes[:-1], sort, limit), root=limit.id))

        before = page(self.before, 1, 3)
        self.plans.update(before=before, after=page(self.after, 1, 3), anchor=before)
        args = [*self.args, "--rows", "10", "--integer-range", "sales.v=0..100"]
        report = self.check("verify-reduction-schedules", *args)
        self.assertEqual(report["schedule_independent_projection"]["columns"], ["k", "mean"])
        self.assertEqual(report["observation_kind"], "sequence")
        self.assertEqual(report["matched_reductions"], [{"before": "g", "after": "g", "uses": 1}])
        for start, count, ascending in ((2, 2, True), (1, 2, True), (1, 3, False)):
            with self.subTest(start=start, count=count, ascending=ascending):
                self.plans["after"] = page(self.after, start, count, ascending)
                failed = self.check("verify-reduction-schedules", *args, status="UNKNOWN")
                self.assertNotIn("matched_reductions", failed)
                self.assertNotIn("schedule_independent_projection", failed)

    def test_double_limit_recheck_preserves_existing_restrictions_and_original_verdict(self):
        self._separate_sums()
        args = [*self.args, "--rows", str(10**18), "--max-key-rows", "sales:k=5",
                "--integer-range", "sales.k=-3..7", "--solver", "unused"]
        report = self.check("verify", *args, status="UNKNOWN")
        self.assertEqual(report["key_row_bounds"][0]["max"], 5)
        self.assertIn("construction_limit", report)
        proof = report["restricted_proofs"]["key_rows"]
        self.assertEqual(proof["replay_bounds"], [f"--rows={10**18}", "--integer-range=sales.k=-3..7",
                                                  "--max-key-rows=sales:k=1"])
        result = self.check("verify", *self.args, *proof["replay_bounds"], "--solver", "unused",
                            status="VERIFIED_BOUNDED")
        self.assertEqual(result["proof_method"], proof["proof_method"])
        self.assertEqual(result["native_structure_sha256"], report["native_structure_sha256"])

    def test_physical_proof_requires_distinct_evidence_for_every_slot(self):
        first = {"result_ordinal": 0, "proved": True, "initial_average_inputs": []}
        last = {**first, "result_ordinal": 1}
        args = ["verify-avg-inputs", "--capture", "attempt.json"]
        pairs = ((self.after, self.after),) * 2
        with patch("native_adapter.endpoints.load_capture", return_value=(pairs, {})), \
                patch("rbo_verifier.bundle.verify_inputs") as check:
            for slots in ([], [first], [first, first], [last, first], [first, last, last],
                          [first, {**last, "proved": "no"}], [first, {**last, "result_ordinal": True}],
                          [first, {"result_ordinal": 1, "proved": True}],
                          [first, {**last, "initial_average_inputs": None}]):
                with self.subTest(slots=slots):
                    check.return_value = slots
                    result = self.check(*args, status="UNKNOWN")
                    self.assertIn("slot", result["reason"])
            check.return_value = [first, last]
            self.check(*args, status="VERIFIED_BOUNDED")
            check.return_value = [first, {**last, "initial_average_inputs": [{"node": "g"}]}]
            self.check(*args, status="VERIFIED_BOUNDED_CONDITIONAL")

    def test_physical_condition_reports_a_failed_slot_or_unstable_csv_group(self):
        slots = [{"result_ordinal": 0, "proved": True, "initial_average_inputs": []},
                 {"result_ordinal": 1, "proved": False, "initial_average_inputs": [
                     {"node": "g", "input": "j", "keys": ["k"], "argument": "v", "type": "Int64"}]}]
        pairs = ((self.after, self.after),) * len(slots)
        with patch("native_adapter.endpoints.load_capture", return_value=(pairs, {})), \
                patch("rbo_verifier.bundle.verify_inputs", return_value=slots), \
                tempfile.TemporaryDirectory() as work:
            args = ["verify-avg-inputs", "--capture", "attempt.json", "--rows", "100"]
            missing = self.check(*args, status="UNKNOWN")
            self.assertIn("ordinals 1", missing["reason"])
            slots[1]["proved"] = True
            sales, items = Path(work) / "sales.csv", Path(work) / "items.csv"
            sales.write_text("k,v\n1,1\n1,5\n1,9007199254740992\n")
            items.write_text("k\n1\n")
            unstable = self.check(*args, "--source-utf8-csv", "sales", str(sales),
                                  "--source-utf8-csv", "items", str(items), status="UNKNOWN")
            self.assertIn("reduction stability for avg at g", unstable["reason"])
            self.assertFalse(unstable["source_csv_check"]["satisfied"])

    def test_source_data_only_discharges_the_premises_it_checks(self):
        with tempfile.TemporaryDirectory() as work:
            sales, items = Path(work) / "sales.csv", Path(work) / "items.csv"
            sales.write_text("k,v\n1,2\n1,4\n")
            items.write_text("k\n1\n")
            args = ["verify-group-bound", *self.args, "--rows", "20",
                    "--source-utf8-csv", "sales", str(sales), "--source-utf8-csv", "items", str(items)]
            with patch("native_adapter.endpoints._measure") as measure:
                self.check(*args, "--max-group-rows", "3", status="UNKNOWN")
                measure.assert_not_called()
            args += ["--max-group-rows", "2"]
            proven = self.check(*args, status="VERIFIED_BOUNDED_FOR_SOURCE_CSV")
            self.assertEqual(proven["scope"], "logical_pair_with_csv_source_tables")
            # The group check establishes multiplicity. It says nothing
            # about an additional value restriction on sales.v.
            limited = self.check(*args, "--integer-range", "sales.v=5..9")
            self.assertTrue(limited["source_csv_check"]["satisfied"])
            self.assertEqual(limited["scope"], "logical_pair_with_before_group_limit")
            items.write_text("k\n1\n1\n")
            failed = self.check(*args, status="UNKNOWN")
            self.assertIn("group size", failed["reason"])
            self.assertNotIn("proof_obligation", failed)

    def test_group_condition_refers_to_joined_before_rows_even_with_separate_anchor(self):
        report = self.check("verify-group-bound", *self.args, "--max-group-rows", "2", "--rows", str(10**18))
        self.assertEqual(report["before_aggregates"], [{"input": "f", "node": "g", "keys": ["k"]}])
        self.assertEqual(report["max_before_group_rows"], 2)
        self.assertEqual(report["input_semantic_mode"], BINARY64_SEMANTIC_MODE)
        self.assertEqual(report["proof_obligation"], "outcome_language_equality")
        self.assertNotIn("semantic_mode", report)
        self.assertEqual(report["observation_kind"], "sequence")
        self.assertEqual(set(report["native_structure_sha256"]), {"before", "after", "observation"})
        self.check("verify-group-bound", *self.args, "--max-group-rows", "3", status="UNKNOWN")
        self.check("verify-avg-inputs", *self.args, status="UNKNOWN")
        moments = self.check("verify-moment-inputs", *self.args)
        self.assertEqual([(i["input"], i["function"]) for i in moments["before_moment_inputs"]],
                         [("f", "avg"), ("f", "stddev_samp")])

    def test_three_contributors_need_two_distinct_values_from_the_correct_side(self):
        def verify(rows, limit, *extra, high=100, proved=True):
            return self.check("verify-group-bound", *self.args, "--rows", str(rows),
                              "--max-group-rows", str(limit), f"--integer-range=sales.v=1..{high}", *extra,
                              status="VERIFIED_BOUNDED_CONDITIONAL" if proved else "UNKNOWN")

        # A join can duplicate sales. Restricting the other input alone
        # still permits three different sale quantities, e.g. 1, 2, 4.
        verify(2, 3)
        verify(2, 4, proved=False)
        verify(3, 3, "--table-rows=items=2", proved=False)
        verify(10**18, 3, "--max-key-rows=sales:k=2")
        verify(10**18, 3, "--max-key-rows=items:k=2", proved=False)
        verify(2, 3, high=1 << 52)
        verify(2, 3, high=(1 << 52) + 1, proved=False)

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_small_quantities_can_change_deviation_while_the_mean_stays_exact(self):
        import math
        from collections import Counter, defaultdict

        for rows, args, expected in ((2, (), {7: 2, 9: 2}), (10**18, ("--max-key-rows=items:k=1",), {1: 1, 2: 1, 4: 1})):
            report = self.check("verify", *self.args, "--rows", str(rows), "--integer-range=sales.v=1..100",
                                "--solver", os.environ["RBO_Z3"], *args, status="UNKNOWN")
            self.assertNotIn("witness", report)
            self.assertIn("sample standard deviation", report["reason"])
            sample = report["rounding_example"]
            self.assertEqual(sample["group"]["function"], "stddev_samp")
            self.assertEqual(dict(sample["counts"]), expected)
            groups = defaultdict(Counter)
            for sale in sample["witness"]["sales"]:
                for item in sample["witness"]["items"]:
                    if sale["k"] is not None and sale["k"] == item["k"] and sale["v"] is not None:
                        self.assertTrue(1 <= sale["v"] <= 100)
                        groups[sale["k"]][sale["v"]] += 1
            self.assertIn(expected, groups.values())
            results = set()
            for order in sample["reductions"]:
                values = order["values"]
                self.assertEqual(Counter(values), expected)
                mean, moment = float(values[0]), 0.0
                for count, value in enumerate(values[1:], 2):
                    delta = value - mean
                    mean += delta / count
                    moment += delta * delta * (count - 1) / count
                deviation = math.sqrt(moment / (len(values) - 1))
                self.assertEqual((deviation, deviation.hex()), (order["result"], order["result_hex"]))
                results.add(deviation)
            self.assertEqual(len(results), 2)
            limits = report["restricted_proofs"]["key_rows"]["replay_bounds"]
            self.check("verify", *self.args, *limits, "--solver", os.environ["RBO_Z3"], status="VERIFIED_BOUNDED")

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_rounding_example_replays_with_duplicate_join_inputs(self):
        from collections import Counter, defaultdict

        for bound in (2, 10**18):
            report = self.check("verify", *self.args, "--rows", str(bound), "--solver", os.environ["RBO_Z3"],
                                status="UNKNOWN")
            self.assertEqual(report["row_bound"], bound)
            self.assertEqual(report["observation_kind"], "sequence")
            self.assertNotIn("witness", report)
            self.assertIn("integral AVG", report["reason"])
            example = report["rounding_example"]
            self.assertEqual(example["sample_bounds"]["row_bound"], min(bound, 3))
            self.assertEqual((example["side"], example["group"]["node"]), ("before", "g"))
            tables = example["witness"]
            groups = defaultdict(Counter)
            for sale in tables["sales"]:
                for item in tables["items"]:
                    if sale["k"] is not None and sale["k"] == item["k"] and sale["v"] is not None:
                        groups[sale["k"]][sale["v"]] += 1
            counts = dict(example["counts"])
            self.assertIn(counts, groups.values())
            if bound == 2:
                self.assertEqual(counts, {2: 2, 1 << 53: 2})
            values = sorted(x for x, copies in counts.items() for _ in range(copies))
            means = []
            for order in (values, reversed(values)):
                total = 0.0
                for number in order:
                    total += number
                means.append((total / len(values)).hex())
            self.assertNotEqual(*means)
            self.assertEqual([r["mean_hex"] for r in example["reductions"]], means)

            proof = report["restricted_proofs"]["key_rows"]
            limits = [f"--rows={bound}", "--max-key-rows=items:k=1"]
            if bound > 2:
                limits.append("--max-key-rows=sales:k=2")
            self.assertEqual(proof["replay_bounds"], limits)
            replay = self.check("verify", *self.args, *limits, "--solver", os.environ["RBO_Z3"],
                                status="VERIFIED_BOUNDED")
            self.assertEqual(replay["proof_method"], proof["proof_method"])
            self.assertEqual(replay["native_structure_sha256"], report["native_structure_sha256"])

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_rounding_limits_cannot_replace_the_original_verdict(self):
        from rbo_verifier.deadline import ConstructionTimeout

        args = (*self.args, "--rows", str(10**18), "--max-key-rows=items:k=1",
                "--max-key-rows=sales:k=3", "--solver", os.environ["RBO_Z3"])
        report = self.check("verify", *args, status="UNKNOWN")
        self.assertEqual(report["key_row_bounds"][-1]["max"], 3)
        replay = report["restricted_proofs"]["key_rows"]["replay_bounds"]
        self.assertEqual(replay, [f"--rows={10**18}", "--max-key-rows=items:k=1", "--max-key-rows=sales:k=2"])
        with patch("rbo_verifier.average_limits.prove_restricted_pair", side_effect=ConstructionTimeout):
            fallback = self.check("verify", *args, status="UNKNOWN")
        self.assertIn("rounding_example", fallback)
        self.assertNotIn("restricted_proofs", fallback)

    def test_limit_recheck_survives_an_impossible_or_failed_sample(self):
        args = (*self.args, "--rows", str(10**18), "--max-key-rows=items:k=1", "--solver", "unused")
        # These values exclude all example histograms. They do not prove
        # stability of the sample deviation with an arbitrary group size.
        with patch("rbo_verifier.average_probe.check", side_effect=AssertionError("impossible sample")):
            bounded = self.check("verify", *args, "--integer-range=sales.v=2..3", status="UNKNOWN")
        with patch("rbo_verifier.average_probe.check", return_value=None) as search:
            missed = self.check("verify", *args, status="UNKNOWN")
        search.assert_called_once()
        for result in (bounded, missed):
            self.assertIn("construction_limit", result)
            self.assertNotIn("rounding_example", result)
            proof = result["restricted_proofs"]["key_rows"]
            self.assertEqual(proof["replay_bounds"][-1], "--max-key-rows=sales:k=2")
            self.assertEqual(proof.get("integer_ranges"), result.get("integer_ranges"))
            self.check("verify", *self.args, *proof["replay_bounds"], "--solver", "unused",
                       status="VERIFIED_BOUNDED")

    def test_search_can_use_a_later_unrestricted_argument(self):
        from rbo_verifier.average_probe import _example_target

        inputs = [dict(input="f", keys=["k"], argument=name, type="Int64", function="avg")
                  for name in ("k", "v")]
        nodes = self.before.plan.node_map()
        # Five equal grouping keys can affect AVG, but AVG(DISTINCT key)
        # has only one leaf even with that many copies.
        self.assertIsNone(_example_target(self.before, nodes, [dict(inputs[0], distinct=True)], 10))
        bound = TableRowBounds(10, {}, integer_ranges={("sales", "k"): (1, 100)})
        self.assertEqual(_example_target(self.before, nodes, inputs, bound), inputs[1])
        bounded = replace(bound, integer_ranges={**bound.integer_ranges, ("sales", "v"): (2, 1 << 53)})
        self.assertEqual(_example_target(self.before, nodes, inputs, bounded), inputs[1])
        inputs[1]["distinct"] = True  # The DISTINCT sample also needs 1.
        self.assertIsNone(_example_target(self.before, nodes, inputs, bounded))

    def test_average_limits_recheck_the_whole_pair_under_the_callers_bounds(self):
        from rbo_verifier.average_limits import restricted_proof
        from rbo_verifier.bounds import KeyRowBound

        def average_only(plan):
            nodes = tuple(replace(n, aggregates=n.aggregates[:1]) if isinstance(n, Aggregate) else n
                          for n in plan.plan.nodes)
            return replace(plan, plan=replace(plan.plan, nodes=nodes, output=("k", "mean")))

        before, after = map(average_only, (self.before, self.after))
        limits = TableRowBounds(10**18, {}, key_row_bounds=(KeyRowBound("items", ("k",), 1),))

        def prove(candidate, domain):
            return restricted_proof(before, candidate, after, domain, 5000, "unused", ())

        result = prove(after, limits)["integer_ranges"]
        self.assertEqual(result["replay_bounds"], [
            f"--rows={10**18}", f"--table-rows=sales={(1 << 38) + 1}",
            "--integer-range=sales.v=-32768..32768", "--max-key-rows=items:k=1",
        ])
        # A supplied smaller table cap permits a wider interval. Keep the
        # caller's lower endpoint and all unrelated input restrictions.
        bounded = replace(limits, caps={"sales": 10**6}, integer_ranges={("sales", "v"): (0, 10**12)})
        maximum = (1 << 53) // (10**6 - 1)
        self.assertEqual(prove(after, bounded)["integer_ranges"]["replay_bounds"], [
            f"--rows={10**18}", "--table-rows=sales=1000000",
            f"--integer-range=sales.v=0..{maximum}", "--max-key-rows=items:k=1",
        ])
        self.assertEqual(bounded.integer_ranges["sales", "v"], (0, 10**12))
        # A changed predicate has the same sources, ranges and join keys.
        bad = replace(self.join, predicate=replace(self.join.predicate, value=False))
        nodes = tuple(bad if n.id == bad.id else n for n in after.plan.nodes)
        self.assertIsNone(prove(replace(after, plan=replace(after.plan, nodes=nodes)), limits))

    def test_rounding_search_scales_with_the_requested_solver_budget(self):
        from rbo_verifier.verify import Result

        for timeout in (6000, 45000):
            with self.subTest(timeout=timeout), patch("rbo_verifier.average_probe.check", return_value=None) as search, \
                    patch("rbo_verifier.driver.solve", return_value=Result("UNKNOWN", 2, reason="general solver")) as solve:
                report = self.check("verify", *self.args, "--rows", "2", "--timeout-ms", str(timeout),
                                    "--solver", "unused", status="UNKNOWN")
                search.assert_called_once()
                self.assertEqual(search.call_args.args[-1], timeout // 3)
                self.assertEqual(report["reason"], "general solver")
                self.assertLessEqual(solve.call_args.args[-1], timeout)

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_rounding_search_respects_caps_and_runs_after_structural_proofs(self):
        from rbo_verifier.verify import Result

        with patch("rbo_verifier.average_probe.prepare", side_effect=AssertionError("unnecessary probe")):
            self.check("verify", *self.args, "--rows", "2", "--table-rows", "sales=1",
                       "--solver", os.environ["RBO_Z3"], status="VERIFIED_BOUNDED")
        with patch("rbo_verifier.driver.solve", return_value=Result("UNKNOWN", 2, reason="general solver")) as solve:
            report = self.check("verify", *self.args, "--rows", "2", "--integer-range", "sales.v=1..4",
                                "--solver", os.environ["RBO_Z3"], status="UNKNOWN")
        solve.assert_called_once()
        self.assertNotIn("rounding_example", report)
        self.assertEqual(report["reason"], "general solver")

    def test_rounding_search_cannot_supersede_a_different_join_or_emitted_formula(self):
        from rbo_verifier.average_probe import prepare

        changed = replace(self.join, keys=(JoinKey("v", "ik"),))
        after = replace(self.after, plan=replace(self.after.plan, nodes=(*self.scans, changed, self.group, self.sort)))
        self.assertIsNone(prepare(self.before, after, self.before, 2, 1000))
        with tempfile.TemporaryDirectory() as work, patch("rbo_verifier.average_probe.prepare") as search:
            path = Path(work) / "formula.smt2"
            self.check("verify", *self.args, "--rows", "2", "--emit-smt", str(path), status="FORMULA_EMITTED")
            search.assert_not_called()
            self.assertIn("(check-sat)", path.read_text())

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_rounding_search_defers_to_a_proof_chain_and_survives_a_failed_link(self):
        args = [*self.args, "--via", "anchor", "--rows", "10", "--solver", os.environ["RBO_Z3"]]
        with patch("rbo_verifier.cli._chain_proof", return_value=(0, {"status": "VERIFIED_BOUNDED"})) as chain, \
                patch("rbo_verifier.average_probe.check", side_effect=AssertionError("solver ran before chain")):
            self.check("verify", *args, status="VERIFIED_BOUNDED")
        chain.assert_called_once()
        report = self.check("verify", *args, status="UNKNOWN")
        self.assertEqual(report["chain_stopped"]["link"], 1)
        self.assertEqual(report["rounding_example"]["side"], "before")
        self.assertNotIn("proof_chain", report)

    def _key_average(self, inline, *, match="k", average="k", counted="star", join_kind="left_semi"):
        # Five sales can have the same key. An inner join can incorrectly
        # multiply each sale by the number of matching items.
        nodes = list(self.scans)
        if inline:
            nodes.append(replace(self.join, kind=join_kind, keys=(JoinKey(match, "ik"),)))
            calls = ()
        else:
            nodes.append(Filter("exists", "s", col("found")))
            calls = (ExistsSubplan("found", "i", Expr("eq", (col("k"), col("ik"))), ("k",), ("exists",)),)
        columns = [Projection("k", col("k")), Projection("v", col("v"))]
        if counted == "star":
            columns.append(Projection("star", Expr("void", result_type="Void", nullable=False)))
        nodes.append(Project("columns", nodes[-1].id, tuple(columns), False))
        mean = replace(self.group.aggregates[0], input=average)
        count = AggregateTrait(counted, "count", "n", "Uint64", False, False, False)
        nodes.append(replace(self.group, input="columns", aggregates=(mean, count)))
        nodes.append(self.sort)
        return replace(self.before, plan=Plan(tuple(nodes), self.sort.id, ("k", "mean", "n"), calls))

    def test_visible_key_average_compares_bags_and_aggregate_arguments(self):
        before, after = self._key_average(False), self._key_average(True)
        args = [*self.args, "--rows", str(10**18)]
        # Start from the semijoin. Its prefix needs the explicit input bag
        # comparison, since it is outside the inner-join algebra for moments.
        self.plans.update(before=after, after=before, anchor=before)
        report = self.check("verify-avg-inputs", *args)
        self.assertEqual(report["proof_method"], "logical_group_input_congruence")
        self.check("verify-reduction-schedules", *args)
        self.assertEqual(report["before_average_inputs"], [
            {"node": "g", "input": "columns", "keys": ["k"], "argument": "k", "type": "Int64"}])
        for change in ({"match": "v"}, {"average": "v"}, {"counted": "v"}, {"join_kind": "inner"}):
            with self.subTest(change=change):
                self.plans["before"] = self._key_average(True, **change)
                self.check("verify-avg-inputs", *args, status="UNKNOWN")
                self.check("verify-reduction-schedules", *args, status="UNKNOWN")

    def decimal_plans(self, precision=34):
        sales, items = self.before.tables
        amount = Column("v", f"Decimal({precision},2)", True)
        sales = replace(sales, columns=(sales.columns[0], amount, replace(amount, name="w")))
        scan = replace(self.scans[0], columns=(*self.scans[0].columns, ScanColumn("w", "w")))
        total = AggregateTrait("v", "sum", "total", "Decimal(35,2)", True, False, False)
        group = replace(self.group, aggregates=(total,))

        def plan(*nodes):
            return Snapshot((sales, items), Plan((scan, *nodes), nodes[-1].id, ("k", "total"), ()))

        return plan, group

    def test_decimal_join_needs_a_schedule_premise_and_the_same_argument(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        plan, group = self.decimal_plans()
        cross = replace(self.join, kind="cross", keys=())
        match = Filter("f", "j", Expr("eq", (col("k"), col("ik"))))
        left = plan(self.scans[1], cross, match, replace(group, input="f"), self.sort)
        right = plan(self.scans[1], self.join, group, self.sort)
        self.plans.update(before=left, after=right, anchor=left)
        self.assertIsNone(build_transformation_pair_problem(
            left, right, 12, observation_snapshot=left, structural_only=True))
        report = self.check("verify-reduction-schedules", *self.args, "--rows", "12")
        self.assertNotIn("input_semantic_mode", report)
        self.assertEqual(report["matched_reductions"], [{"before": "g", "after": "g", "uses": 1}])
        self.assertEqual(report["observation_kind"], "sequence")
        self.assertEqual(report["schedule_independent_projection"]["columns"], ["k"])
        other = replace(group, aggregates=(replace(group.aggregates[0], input="w"),))
        self.plans["after"] = plan(self.scans[1], self.join, other, self.sort)
        self.check("verify-reduction-schedules", *self.args, "--rows", "12", status="UNKNOWN")

    def test_decimal_scan_matches_ordered_visits_without_a_premise(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        plan, group = self.decimal_plans()
        has_key = Expr("exists", (col("k"),))
        has_value = Expr("exists", (col("v"),))
        both = Filter("both", "s", Expr("and", (has_key, has_value)))
        left = plan(both, replace(group, input="both"))
        projected = Project("p", "s", (Projection("k", col("k")), Projection("v", col("v"))), True)

        def proof(project):
            right = plan(project, Filter("f", "p", has_key), Filter("g2", "f", has_value),
                         replace(group, input="g2"))
            return build_transformation_pair_problem(
                left, right, 12, observation_snapshot=left, structural_only=True)

        self.assertEqual(proof(projected).proof_method, "logical_scan_reduction")
        self.assertIsNone(proof(replace(projected, ordered=False)))
        self.assertIsNone(proof(replace(projected, columns=(projected.columns[0], Projection("v", col("w"))))))

    def test_decimal_mean_preserves_order_on_one_scan_and_requires_a_representable_count(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        plan, total = self.decimal_plans(35)
        mean = replace(total.aggregates[0], function="avg", state=AverageStateType("Decimal(35,2)", "Uint64", True))
        group = replace(total, aggregates=(mean,))
        has_key = Expr("exists", (col("k"),))
        has_value = Expr("exists", (col("v"),))
        together = Filter("both", "s", Expr("and", (has_key, has_value)))
        left = plan(together, replace(group, input="both"))

        def split(trait):
            return plan(Filter("f", "s", has_key), Filter("g2", "f", has_value),
                        replace(group, input="g2", aggregates=(trait,)))

        def proof(a, b, bound):
            return build_transformation_pair_problem(a, b, bound, observation_snapshot=a, structural_only=True)

        right = split(mean)
        for a, b in ((left, right), (right, left)):
            self.assertEqual(proof(a, b, (1 << 64) - 1).proof_method, "logical_scan_reduction")
            self.assertIsNone(proof(a, b, 1 << 64))
        self.assertIsNone(proof(left, split(replace(mean, input="w")), 12))
        self.assertIsNone(proof(left, split(total.aggregates[0]), 12))

    def test_decimal_projection_requires_every_key_and_blocks_count_wrap(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        plan, group = self.decimal_plans(35)
        mean = replace(group.aggregates[0], function="avg", state=AverageStateType("Decimal(35,2)", "Uint64", True))
        group = replace(group, aggregates=(mean,))
        cross = replace(self.join, kind="cross", keys=())
        match = Filter("f", "j", Expr("eq", (col("k"), col("ik"))))
        left = plan(self.scans[1], cross, match, replace(group, input="f"), self.sort)
        right = plan(self.scans[1], self.join, group, self.sort)
        self.plans.update(before=left, after=right, anchor=left)
        report = self.check("verify-reduction-schedules", *self.args, "--rows", str((1 << 32) - 1))
        self.assertEqual(report["schedule_independent_projection"]["positions"], [0])
        report = self.check("verify-reduction-schedules", *self.args, "--rows", str(1 << 32), status="UNKNOWN")
        self.assertNotIn("schedule_independent_projection", report)

        def proof(a, b):
            return build_transformation_pair_problem(a, b, 12, observation_snapshot=a, structural_only=True)

        self.assertIsNone(proof(left, right))
        left, right = (replace(s, plan=replace(s.plan, output=("k",))) for s in (left, right))
        self.assertEqual(proof(left, right).proof_method, "logical_reduction_projection")
        changed = replace(self.join, keys=(), kind="cross")
        other = replace(right, plan=replace(right.plan, nodes=(*right.plan.nodes[:2], changed, group, self.sort)))
        self.assertIsNone(proof(left, other))

    def test_decimal_schedules_require_stable_inner_sums(self):
        for precision, status in ((7, "VERIFIED_BOUNDED_CONDITIONAL"), (34, "UNKNOWN")):
            plan, group = self.decimal_plans(precision)
            inner = replace(group, input="s")
            outer = replace(group, id="outer", input="u",
                            aggregates=(replace(group.aggregates[0], input="subtotal"),))

            def nested(shared):
                second = () if shared else (replace(inner, id="copy"),)
                inputs = tuple(UnionInput(name, ("k", "total")) for name in ("g", "g" if shared else "copy"))
                return plan(inner, *second, UnionAll("u", inputs, ("k", "subtotal"), False), outer)

            shared, split = nested(True), nested(False)
            self.plans.update(before=shared, after=split, anchor=shared)
            report = self.check("verify-reduction-schedules", *self.args, "--rows", str(10**18), status=status)
            if status != "UNKNOWN":
                self.assertEqual(report["matched_reductions"], [{"before": "outer", "after": "outer", "uses": 1}])

    def test_schedule_equality_stays_conditional_and_allows_duplicate_traits(self):
        mean, dev = self.group.aggregates
        duplicate = replace(self.group, aggregates=(dev, mean, replace(mean, output="other")))
        project = Project("p", "g", (Projection("k", col("k")), Projection("mean", col("other")),
                                     Projection("dev", col("dev"))), False)
        nodes = (*self.scans, self.join, duplicate, project, replace(self.sort, input="p"))
        self.plans["after"] = replace(self.after, plan=replace(self.after.plan, nodes=nodes))
        for bound in (1, 2, 10**18):
            report = self.check("verify-reduction-schedules", *self.args, "--rows", str(bound))
            self.assertEqual(report["matched_reductions"], [{"before": "g", "after": "g", "uses": 1}])
            self.assertEqual(report["schedule_condition"], "joint_reduction_schedules_v1")
            self.assertEqual(report["input_semantic_mode"], BINARY64_SEMANTIC_MODE)
            self.assertEqual(report["proof_method"], "joint_reduction_congruence")
            self.assertEqual(report["observation_kind"], "sequence")
            self.assertEqual(report["row_bound"], bound)
            self.assertNotIn("input_conditions", report)
        # Same typed lanes and tuples but different consumer mapping.
        bad = replace(project, columns=(project.columns[0], Projection("mean", col("dev")), Projection("dev", col("mean"))))
        self.plans["after"] = replace(self.after, plan=replace(self.after.plan, nodes=(*nodes[:-2], bad, nodes[-1])))
        self.check("verify-reduction-schedules", *self.args, status="UNKNOWN")

    def test_schedule_independent_keys_survive_a_wrapped_denominator(self):
        # All rows can have the same key. At 2**32 rows on each side,
        # the count can reach 2**64 but neither reduction controls k.
        for rows in (2, (1 << 32) - 1, 1 << 32, 10**18):
            report = self.check("verify-reduction-schedules", *self.args, "--rows", str(rows))
            self.assertEqual(report["schedule_independent_projection"], {
                "positions": [0], "columns": ["k"], "observation_kind": "sequence",
                "proof_method": "logical_reduction_projection"})

    def test_rounding_projection_keeps_only_the_certified_means(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        bounded = TableRowBounds(2, {}, {("sales", "v"): (0, 100)})
        report = self.check("verify-reduction-schedules", *self.args, "--rows", "2",
                            "--integer-range", "sales.v=0..100")
        # Four copies fit comfortably in a binary64 sum, but sample
        # deviation can still depend on the reduction order.
        self.assertEqual(report["schedule_independent_projection"]["columns"], ["k", "mean"])
        self.assertIsNone(build_transformation_pair_problem(
            self.before, self.after, bounded, observation_snapshot=self.before, structural_only=True))
        left, right = [replace(s, plan=replace(s.plan, output=("k", "mean"))) for s in (self.before, self.after)]
        for n in (bounded, 2):
            proof = build_transformation_pair_problem(left, right, n, observation_snapshot=left, structural_only=True)
            if n == bounded:
                self.assertEqual(proof.proof_method, "logical_reduction_projection")
            else:
                self.assertIsNone(proof)

    @staticmethod
    def _presence_plan(side, name, *, having=False, negate=False, argument="v", computed=False):
        *prefix, group, sort = side.plan.nodes
        group = replace(group, aggregates=tuple(replace(t, input=argument) for t in group.aggregates))
        copy = Project("copy", "g", (Projection("alias", col(name)), Projection("k", col("k"))), False)
        value = col("alias")
        if computed:
            value = Expr("is_nan_double", (value,), result_type="Bool", nullable=True)
        present = Expr("exists", (value,))
        if negate:
            present = Expr("not", (present,))
        if having:
            use = Filter("use", copy.id, present)
            output = ("k",)
        else:
            use = Project("use", copy.id, (Projection("k", col("k")), Projection("has", present)), False)
            output = ("k", "has")
        nodes = (*prefix, group, copy, use, replace(sort, input=use.id))
        return replace(side, plan=replace(side.plan, nodes=nodes, output=output))

    def test_presence_follows_raw_copies_through_having_but_not_computed_values(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        for having in (False, True):
            before = self._presence_plan(self.before, "mean", having=having)

            def proof(bound, **kwargs):
                after = self._presence_plan(self.after, "dev", having=having, **kwargs)
                return build_transformation_pair_problem(
                    before, after, bound, observation_snapshot=before, structural_only=True)

            self.assertEqual(proof(2**32 - 1).proof_method, "logical_reduction_projection")
            self.assertIsNone(proof(2**32))
            self.assertIsNone(proof(7, negate=True))
            self.assertIsNone(proof(7, argument="ik"))
            self.assertIsNone(proof(7, computed=True))

    def test_minimum_tracks_deviation_presence_beyond_count_wrap(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        for having in (False, True):
            for name in ("dev", "mean"):
                left = self._presence_plan(self.before, name, having=having)
                right = self._presence_plan(self.after, name, having=having)
                *prefix, group, copy, use, sort = right.plan.nodes
                minimum = AggregateTrait("v", "min", name, "Int64", True, False, False)
                nodes = (*prefix, replace(group, aggregates=(minimum,)), copy, use, sort)
                right = replace(right, plan=replace(right.plan, nodes=nodes))
                for a, b in ((left, right), (right, left)):
                    for rows in (1, 2, 2**32 - 1, 2**32, 10**18):
                        with self.subTest(having=having, name=name, rows=rows, forward=a is left):
                            p = build_transformation_pair_problem(
                                a, b, rows, observation_snapshot=left, structural_only=True)
                            if name == "mean" and rows >= 2**32:
                                self.assertIsNone(p)
                            else:
                                self.assertEqual(p.proof_method, "logical_reduction_projection")

    def test_large_group_projection_does_not_expose_a_hidden_value_or_its_null_flag(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        def proof(a, b):
            return build_transformation_pair_problem(
                a, b, 10**18, observation_snapshot=a, structural_only=True)

        left, right = [replace(s, plan=replace(s.plan, output=("k",))) for s in (self.before, self.after)]
        self.assertEqual(proof(left, right).proof_method, "logical_reduction_projection")
        for name in ("mean", "dev"):
            observed = [replace(s, plan=replace(s.plan, output=("k", name))) for s in (left, right)]
            self.assertIsNone(proof(*observed))
            for having in (False, True):
                a = self._presence_plan(self.before, name, having=having)
                for change in ({"negate": True}, {"argument": "ik"}, {"computed": True}):
                    b = self._presence_plan(self.after, name, having=having, **change)
                    self.assertIsNone(proof(a, b))

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_presence_agrees_with_explicit_smt_including_a_singleton(self):
        from rbo_verifier.verify import build_transformation_pair_problem, solve

        for having in (False, True):
            before = self._presence_plan(self.before, "mean", having=having)
            after = self._presence_plan(self.after, "dev", having=having)
            # With two unrestricted rows on both sides, the join can give
            # four wide values and the explicit AVG model excludes rounding.
            for bound in (1, TableRowBounds(2, {"items": 1}),
                          TableRowBounds(2, {}, {("sales", "v"): (0, 100)})):
                problem = build_transformation_pair_problem(
                    before, after, bound, observation_snapshot=before, explicit_rows=True)
                self.assertEqual(solve(problem, os.environ["RBO_Z3"], bound, 5000).status, "VERIFIED_BOUNDED")

    def test_schedule_independent_projection_keeps_joint_counts_and_follows_aliases(self):
        count = AggregateTrait("v", "count", "n", "Uint64", False, False, False, None)
        p = Project("p", "g", (Projection("alias", col("mean")), Projection("k", col("k")),
                               Projection("n", col("n"))), False)
        nan = Expr("is_nan_double", (col("alias"),), result_type="Bool", nullable=True)
        q = Project("q", "p", (Projection("nan", nan),
                               Projection("k", col("k")), Projection("n", col("n"))), False)

        def result(s, trait):
            *prefix, g, sort = s.plan.nodes
            group = replace(g, aggregates=(*g.aggregates, trait))
            nodes = (*prefix, group, p, q, replace(sort, input="q"))
            return replace(s, plan=replace(s.plan, nodes=nodes, output=("n", "nan", "k")))

        left, right = result(self.before, count), result(self.after, count)
        self.plans.update(before=left, after=right, anchor=left)
        report = self.check("verify-reduction-schedules", *self.args, "--rows", "7")
        projection = report["schedule_independent_projection"]
        self.assertEqual((projection["positions"], projection["columns"]), ([0, 2], ["n", "k"]))
        # k cannot be NULL after this join. v can, so COUNT(k) would differ.
        self.plans["after"] = result(self.after, replace(count, input="k"))
        changed = self.check("verify-reduction-schedules", *self.args, "--rows", "7", status="UNKNOWN")
        self.assertNotIn("schedule_independent_projection", changed)

    def test_union_projection_checks_each_port_and_preserves_filters(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        def form(side, *, change_count=False, hidden_filter=False, output=("key", "n", "m")):
            count = AggregateTrait("v", "count", "n", "Uint64", False, False, False)
            mean, dev = self.group.aggregates
            group = replace(side.plan.node_map()["g"], aggregates=(mean, count))
            second = replace(group, id="other", aggregates=(replace(count, input="k") if change_count else count, dev))
            project = Project("p", second.id, (
                Projection("copies", col("n")), Projection("value", col("dev")), Projection("id", col("k"))), False)
            ports = (UnionInput(group.id, ("k", "n", "mean")), UnionInput(project.id, ("id", "copies", "value")))
            union = UnionAll("both", ports, ("key", "n", "m"), False)
            nodes = [*side.plan.nodes[:-2], group, second, project, union]
            if hidden_filter:
                nodes.append(Filter("having", union.id, Expr("is_nan_double", (col("m"),), result_type="Bool", nullable=True)))
            nodes.append(replace(self.sort, input=nodes[-1].id, order=(SortOrder("key", True, True),)))
            return replace(side, plan=Plan(tuple(nodes), self.sort.id, output, ()))

        a, b = form(self.before), form(self.after)
        self.plans.update(before=a, after=b, anchor=a)
        report = self.check("verify-reduction-schedules", *self.args, "--rows", "7")
        self.assertEqual(report["schedule_independent_projection"]["columns"], ["key", "n"])

        def proof(a, b):
            return build_transformation_pair_problem(a, b, 7, observation_snapshot=a, structural_only=True)

        self.assertIsNone(proof(a, b))
        outputs = ("key", "n")
        left, right = (form(side, output=outputs) for side in (self.before, self.after))
        self.assertEqual(proof(left, right).proof_method, "logical_reduction_projection")
        self.assertIsNone(proof(left, form(self.after, change_count=True, output=outputs)))
        self.assertIsNone(proof(*(form(side, hidden_filter=True, output=outputs)
                                  for side in (self.before, self.after))))

    def test_schedule_independent_projection_cannot_discard_having_or_order(self):
        from rbo_verifier.ir import BINARY64_ORDER_COMPARISON
        having = Filter("h", "g", Expr("is_nan_double", (col("dev"),), result_type="Bool", nullable=True))
        by_mean = replace(self.sort, order=(SortOrder("mean", True, True, BINARY64_ORDER_COMPARISON),))
        for tail in ((having, replace(self.sort, input="h")), (by_mean,)):
            with self.subTest(tail=tail):
                a, b = [replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes[:-1], *tail)))
                        for s in (self.before, self.after)]
                self.plans.update(before=a, after=b, anchor=a)
                report = self.check("verify-reduction-schedules", *self.args, "--rows", "7")
                self.assertNotIn("schedule_independent_projection", report)

    def test_schedule_match_on_a_union_ordered_by_a_rounded_mean(self):
        from rbo_verifier.conditional_proofs import logical_reduction_projection
        from rbo_verifier.explanations import explain_reductions
        from rbo_verifier.ir import BINARY64_ORDER_COMPARISON

        def form(side, order):
            names = ("k", "mean")
            group = replace(side.plan.node_map()["g"], aggregates=self.group.aggregates[:1])
            other = replace(group, id="other")
            union = UnionAll("both", (UnionInput(group.id, names), UnionInput(other.id, names)), names, False)
            sort = replace(self.sort, input=union.id, order=order)
            return replace(side, plan=Plan((*side.plan.nodes[:-2], group, other, union, sort), sort.id, names, ()))

        key = SortOrder("k", True, True)
        mean = SortOrder("mean", True, True, BINARY64_ORDER_COMPARISON)
        for order in ((mean, key), (key, mean)):
            with self.subTest(order=order):
                a, b = form(self.before, order), form(self.after, order)
                self.plans.update(before=a, after=b, anchor=a)
                standalone = self.check("verify-reduction-schedules", *self.args, "--rows", "7")
                report = {"status": "UNKNOWN"}
                explain_reductions(report, (a, b), a, 7)
                self.assertEqual(report["status"], "UNKNOWN")
                proof = report["conditional_proof"]
                self.assertEqual(proof, {k: standalone[k] for k in proof})
                # Without matching means, only a leading k fixes the k sequence.
                visible = logical_reduction_projection(a, b, a, 7)
                if order[0] == key:
                    self.assertEqual(visible["columns"], ["k"])
                else:
                    self.assertIsNone(visible)
                for result in (standalone, report):
                    self.assertEqual(result.get("schedule_independent_projection"), visible)

    def test_rounding_in_a_tie_breaker_preserves_only_the_leading_keys(self):
        from rbo_verifier.conditional_proofs import logical_reduction_projection
        from rbo_verifier.ir import BINARY64_ORDER_COMPARISON
        from rbo_verifier.verify import build_transformation_pair_problem

        key = SortOrder("k", True, True)
        mean = SortOrder("mean", True, True, BINARY64_ORDER_COMPARISON)
        count = AggregateTrait("v", "count", "n", "Uint64", False, False, False)

        def form(side, order, output=("n", "k", "mean"), limit=1):
            *prefix, group, sort = side.plan.nodes
            # Two groups can tie on k but have different means and counts.
            group = replace(group, keys=("k", "v"), aggregates=(*group.aggregates, count))
            sort = replace(sort, order=order, limit=replace(sort.limit, value=limit))
            return replace(side, plan=replace(side.plan, nodes=(*prefix, group, sort), output=output))

        def proof(a, b):
            return build_transformation_pair_problem(a, b, 7, observation_snapshot=a, structural_only=True)

        for a, b in ((self.before, self.after), (self.after, self.before)):
            left = form(a, (key, mean))
            right = form(b, (key, replace(mean, ascending=False)))
            projection = logical_reduction_projection(left, right, left, 7)
            self.assertEqual(projection["positions"], [1])
            self.assertEqual(projection["observation_kind"], "sequence")
            self.assertIsNone(proof(left, right))
            # Replay on the original sort with the suffix hidden from output.
            projected = [replace(s, plan=replace(s.plan, output=("k",))) for s in (left, right)]
            self.assertEqual(proof(*projected).proof_method, "logical_reduction_projection")
            for other in (form(b, (mean, key)), form(b, (replace(key, ascending=False), mean)),
                          form(b, (replace(key, nulls_first=False), mean)), form(b, (key, mean), limit=2)):
                self.assertIsNone(logical_reduction_projection(left, other, left, 7))

    def test_leading_keys_preserve_the_slice_and_cannot_skip_a_hidden_key(self):
        from rbo_verifier.conditional_proofs import logical_reduction_projection
        from rbo_verifier.ir import BINARY64_ORDER_COMPARISON, Limit

        key = SortOrder("k", True, True)
        value = SortOrder("v", False, False)
        mean = SortOrder("mean", True, True, BINARY64_ORDER_COMPARISON)

        def form(side, order, skip=1, having=False):
            *prefix, group, sort = side.plan.nodes
            nodes = [*prefix, replace(group, keys=("k", "v"))]
            if having:
                nodes.append(Filter("h", "g", Expr("is_nan_double", (col("mean"),), result_type="Bool", nullable=True)))
            nodes.append(replace(sort, input=nodes[-1].id, order=order, limit=None))
            nodes.append(Limit("take", sort.id, sort.limit, replace(sort.limit, value=skip), "undefined"))
            return replace(side, plan=Plan(tuple(nodes), "take", ("v", "mean", "k"), ()))

        left = form(self.before, (key, value, mean))
        right = form(self.after, (key, value, mean))
        self.assertEqual(logical_reduction_projection(left, right, left, 7)["positions"], [0, 2])
        changed = form(self.after, (key, mean, value))
        self.assertEqual(logical_reduction_projection(left, changed, left, 7)["positions"], [2])
        for options in (dict(skip=0), dict(having=True)):
            other = form(self.after, (key, value, mean), **options)
            self.assertIsNone(logical_reduction_projection(left, other, left, 7))

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_reversing_a_hidden_tie_breaker_matches_explicit_smt_on_the_leading_key(self):
        from rbo_verifier.ir import BINARY64_ORDER_COMPARISON
        from rbo_verifier.verify import build_transformation_pair_problem, solve

        def form(side, ascending):
            *prefix, group, sort = side.plan.nodes
            group = replace(group, keys=("k", "v"), aggregates=group.aggregates[:1])
            order = (*sort.order, SortOrder("mean", ascending, True, BINARY64_ORDER_COMPARISON))
            sort = replace(sort, order=order, limit=replace(sort.limit, value=1))
            return replace(side, plan=replace(side.plan, nodes=(*prefix, group, sort), output=("k",)))

        left, right = form(self.before, True), form(self.after, False)
        bound = TableRowBounds(2, {"items": 1})
        proof = build_transformation_pair_problem(left, right, bound, observation_snapshot=left, structural_only=True)
        self.assertEqual(proof.proof_method, "logical_reduction_projection")
        problem = build_transformation_pair_problem(left, right, bound, 5000, observation_snapshot=left, explicit_rows=True)
        self.assertEqual(solve(problem, os.environ["RBO_Z3"], bound, 5000).status, "VERIFIED_BOUNDED")

    def test_only_a_complete_projection_can_settle_the_original_pair(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        def compare(a, b):
            return build_transformation_pair_problem(a, b, 7, observation_snapshot=a, structural_only=True)

        self.assertIsNone(compare(self.before, self.after))
        a, b = [replace(s, plan=replace(s.plan, output=("k",))) for s in (self.before, self.after)]
        for left, right in ((a, b), (b, a)):
            proof = compare(left, right)
            self.assertEqual(proof.proof_method, "logical_reduction_projection")
            self.assertFalse(proof.soundness_exclusions)
        changed = replace(self.join, keys=(JoinKey("v", "ik"),))
        different = replace(b, plan=replace(b.plan, nodes=(*self.scans, changed, self.group, self.sort)))
        self.assertIsNone(compare(a, different))

    def test_pruning_a_hidden_reduction_must_preserve_eager_errors(self):
        from rbo_verifier.verify import build_transformation_pair_problem

        def compare(a, b):
            return build_transformation_pair_problem(a, b, 7, observation_snapshot=a, structural_only=True)

        a = replace(self.before, plan=replace(self.before.plan, output=("k",)))
        nodes = (*self.scans, self.join, replace(self.group, aggregates=()), self.sort)
        b = replace(self.after, plan=replace(self.after.plan, output=("k",), nodes=nodes))
        # A nullable mean can fail the unwrap even when only k is returned.
        p = Project("p", "g", (Projection("k", col("k")),
                               Projection("forced", col("mean"), error_on_null=True, require_total=True)), False)
        nodes = (*a.plan.nodes[:-1], p, replace(self.sort, input="p"))
        guarded = replace(a, plan=replace(a.plan, nodes=nodes))
        for left, right in ((a, b), (b, a)):
            self.assertEqual(compare(left, right).proof_method, "logical_reduction_projection")
        for left, right in ((guarded, b), (b, guarded)):
            self.assertIsNone(compare(left, right))

    def test_schedule_equality_requires_joint_tuples_not_equal_marginals(self):
        from math import sqrt

        # On sales x sales, both columns have the very same histogram.
        # The pairs (x.v, x.v) and (x.v, y.v) need not have the same bag.
        # Two copies of STDDEV(x.v) always agree within one group. For
        # sales = {7, 9}, one shared visitation separates the two lanes
        # of STDDEV(x.v), STDDEV(y.v) without even merging partial states.
        def deviation(values):
            mean, m2 = float(values[0]), 0.0
            for count, value in enumerate(values[1:], 1):
                delta = value - mean
                mean += delta / (count + 1)
                m2 += delta * delta * count / (count + 1)
            return sqrt(m2 / (len(values) - 1)).hex()

        first, second = zip((7, 7), (7, 9), (9, 9), (9, 7))
        self.assertCountEqual(first, second)
        self.assertEqual((deviation(first), deviation(second)), ("0x1.279a74590331cp+0", "0x1.279a74590331dp+0"))
        x = self.scans[0]
        y = replace(x, id="i", columns=(ScanColumn("v", "w"),))
        cross = replace(self.join, kind="cross", keys=())
        dev = self.group.aggregates[1]

        def grouped(field):
            g = replace(self.group, keys=(), aggregates=(dev, replace(dev, input=field, output="other")))
            return replace(self.before, plan=Plan((x, y, cross, g), g.id, ("dev", "other"), ()))

        same = grouped("v")
        self.plans.update(before=same, after=same, anchor=same)
        self.check("verify-reduction-schedules", *self.args)
        self.plans["after"] = grouped("w")
        self.check("verify-reduction-schedules", *self.args, status="UNKNOWN")

    def test_schedule_equality_preserves_sharing_between_consumers(self):
        def union(shared):
            g = self.group
            nodes = [*self.scans, self.join, g]
            if not shared:
                nodes.append(replace(g, id="other"))
            names = ("k", "mean", "dev")
            inputs = (UnionInput(g.id, names), UnionInput(nodes[-1].id, names))
            nodes.append(UnionAll("u", inputs, names, False))
            return replace(self.after, plan=Plan(tuple(nodes), "u", names, ()))

        shared, split = union(True), union(False)
        for a, b in ((shared, split), (split, shared)):
            self.plans.update(before=a, after=a, anchor=a)
            report = self.check("verify-reduction-schedules", *self.args)
            self.assertEqual([s["uses"] for s in report["matched_reductions"]], [2] if a is shared else [1, 1])
            self.plans["after"] = b
            self.check("verify-reduction-schedules", *self.args, status="UNKNOWN")

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires RBO_Z3")
    def test_repeated_key_example_honors_real_exists_and_sample_bounds(self):
        from rbo_verifier.average_probe import prepare
        before, after = self._key_average(False), self._key_average(True)
        self.plans.update(before=before, after=after, anchor=before)
        args = [*self.args, "--rows", "10", "--solver", os.environ["RBO_Z3"]]
        report = self.check("verify", *args, status="UNKNOWN")
        self.assertNotIn("witness", report)
        self.assertEqual(report["schedule_independent_projection"]["positions"], [0, 2])
        example = report["rounding_example"]
        rows = example["witness"]
        x = (1 << 54) // 5 + 3
        self.assertEqual(example["counts"], [[x, 5]])
        self.assertEqual([r["k"] for r in rows["sales"]], [x] * 5)
        self.assertIn(x, [r["k"] for r in rows["items"]])
        self.assertEqual(example["sample_bounds"]["row_bound"], 5)
        self.assertIsNone(prepare(before, after, before, TableRowBounds(10, {"sales": 4}), 3000))
        self.assertIsNone(prepare(before, self._key_average(True, join_kind="inner"), before, 10, 3000))
        limited = self.check("verify", *args, "--integer-range", "sales.k=1..4", status="VERIFIED_BOUNDED")
        self.assertNotIn("rounding_example", limited)

    def test_mismatched_join_order_and_limit_are_not_covered(self):
        for changed in (replace(self.join, keys=(JoinKey("v", "ik"),)),
                        replace(self.sort, limit=replace(self.sort.limit, value=1)),
                        replace(self.sort, order=(SortOrder("k", False, True),))):
            with self.subTest(changed=changed):
                plan = self.after.plan
                self.plans["after"] = replace(self.after, plan=replace(
                    plan, nodes=tuple(changed if n.id == changed.id else n for n in plan.nodes)))
                self.check("verify-moment-inputs", *self.args, status="UNKNOWN")
                report = self.check("verify-reduction-schedules", *self.args, status="UNKNOWN")
                self.assertNotIn("schedule_independent_projection", report)
                self.check("verify-group-bound", *self.args, "--max-group-rows", "2", status="UNKNOWN")

    def test_ordered_anchor_requires_sequence_and_compatible_schema(self):
        for name in ("before", "after"):
            s = self.plans[name]
            self.plans[name] = replace(s, plan=replace(s.plan, nodes=s.plan.nodes[:-1], root="g"))
        self.check("verify-moment-inputs", *self.args, status="UNKNOWN")
        output = (Column("k", "Int64", True), Column("mean", "Double", True), Column("dev", "Double", True))
        anchor = ResultObservation(self.before.tables, output, True, {}, BINARY64_SEMANTIC_MODE)
        self.plans["anchor"] = anchor
        self.check("verify-moment-inputs", *self.args, status="UNKNOWN")
        self.check("verify-reduction-schedules", *self.args, status="UNKNOWN")
        self.plans["anchor"] = replace(anchor, ordered=False)
        self.assertEqual(self.check("verify-moment-inputs", *self.args)["observation_kind"], "bag")
        self.assertEqual(self.check("verify-reduction-schedules", *self.args)["observation_kind"], "bag")
        self.plans["anchor"] = replace(anchor, ordered=False, output=output[:-1])
        self.assertIn("incompatible", self.check("verify-moment-inputs", *self.args, status="UNKNOWN")["reason"])

    def test_single_row_group_needs_no_histogram_condition(self):
        report = self.check("verify-moment-inputs", *self.args, "--rows", "1", status="VERIFIED_BOUNDED")
        self.assertEqual(report["before_moment_inputs"], [])

    def test_pair_rejects_routed_graphs(self):
        for role in ("before", "after", "anchor"):
            with self.subTest(role=role):
                routed = replace(self.plans[role], stage_graph=StageGraph("r", (), ()))
                with patch.dict(self.plans, {role: routed}):
                    result = self.check("verify-moment-inputs", *self.args, status="UNKNOWN")
                    self.assertIn("logical", result["reason"])
                    self.check("verify-reduction-schedules", *self.args, status="UNKNOWN")

    def test_pair_requires_anchor_and_cannot_mix_capture(self):
        for args in (["before", "after"], ["--capture", "unused", *self.args], []):
            self.check("verify-moment-inputs", *args, status="UNKNOWN")

    def test_csv_fanout_and_numerical_instability(self):
        with tempfile.TemporaryDirectory() as folder:
            sales, items = Path(folder) / "sales.csv", Path(folder) / "items.csv"
            sales.write_text("k,v\n1,4\n1,5\n")
            items.write_text("k\n1\n1\n")
            args = [*self.args, "--source-utf8-csv", "sales", str(sales), "--source-utf8-csv", "items", str(items)]
            groups = self.check("verify-group-bound", *args, "--max-group-rows", "2", status="UNKNOWN")
            self.assertEqual(groups["source_csv_check"]["checks"][0]["upper_group_rows"], 4)
            moments = self.check("verify-moment-inputs", *args, status="UNKNOWN")
            self.assertIn("stddev_samp", moments["reason"])
            avg, dev = moments["source_csv_check"]["checks"]
            self.assertTrue(avg["satisfied"])
            profile = dev["first_unproved_group"]["profile"]
            self.assertNotEqual(profile["min_stddev_hex"], profile["max_stddev_hex"])
            sales.write_text("k,v\n1,0\n1,1\n")
            stable = self.check("verify-moment-inputs", *args, status="VERIFIED_BOUNDED_FOR_SOURCE_CSV")
            self.assertEqual(stable["source_csv_check"]["checks"][1]["joined_rows_checked"], 4)
            self.check("verify-group-bound", *args, "--max-group-rows", "2", status="UNKNOWN")
            size = self.check("verify-moment-inputs", *args, "--rows", "1", status="UNKNOWN")
            self.assertIn("row count", size["reason"])
            items.write_text("k\n1\n")
            for cmd in (["verify-moment-inputs"], ["verify-group-bound", "--max-group-rows", "2"]):
                report = self.check(*cmd, *args, status="VERIFIED_BOUNDED_FOR_SOURCE_CSV")
                self.assertEqual(report["scope"], "logical_pair_with_csv_source_tables")
                self.check(*cmd, *args, "--max-key-rows", "items:k=1")
