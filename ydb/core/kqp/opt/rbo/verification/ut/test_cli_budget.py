import io
import json
import signal
import tempfile
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli, driver
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.deadline import (
    ConstructionTimeout, DeadlineUnavailable, construction_deadline,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.methods import Method
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.witness_policy import ModelSemantics
from .test_join import SOLVER


@unittest.skipUnless(SOLVER, "requires Z3")
class LogicalJoinSearchTest(unittest.TestCase):
    @staticmethod
    def plan(*, changed=False, needs_pair=False):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
            Aggregate, AggregateTrait, Column, Expr, Filter, Join, Plan, Scan, ScanColumn, Snapshot, Table,
        )

        def scan(name, table):
            return Scan(name, table, (ScanColumn("k", name),), None, None)

        tables = tuple(Table(t, (Column("k", "Int32", False),), ()) for t in ("A", "B"))
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        a = Join("pairs", "l", "r", "cross", (), truth)
        lt = Expr("lt", (Expr("column", column="l"), Expr("column", column="r")))
        nodes = [scan("l", "A"), scan("r", "A"), a, Filter("f", a.id, lt), scan("b", "B")]
        if needs_pair:
            count = AggregateTrait("b", "count", "n", "Uint64", False, False, False)
            group = Aggregate("counts", "b", (), (count,), "undefined", False)
            one = Expr("literal", result_type="Uint64", nullable=False, value=1)
            nodes.extend((group, Filter("many", group.id, Expr("gt", (Expr("column", column="n"), one)))))
        nodes.append(Join("product", "f", nodes[-1].id, "cross", (), truth))
        gate = Expr("literal", result_type="Bool", nullable=False, value=not changed)
        nodes.append(Filter("out", "product", gate))
        return Snapshot(tables, Plan(tuple(nodes), "out", ("l",), ()))

    def check(self, *args, bound=2, changed=True, needs_pair=False, pair=None):
        if pair is None:
            left = self.plan(needs_pair=needs_pair)
            right = self.plan(changed=changed, needs_pair=needs_pair)
        else:
            left, right = pair
        plans = {"a": left, "b": right, "original": left}
        options = ["a", "b", "--observation", "original", "--diagnostic-transformation-pair",
                   "--solver", str(SOLVER), "--rows", str(bound), *args]
        return cli.run(options, native_loader=lambda path: (plans[path.name], path.name))[1]

    def test_repeated_reads_keep_both_rows_and_preserve_the_original_domain(self):
        for bound in (2, 10**18):
            result = self.check("--integer-range", "A.k=8..9", "--table-rows", "B=2", bound=bound)
            self.assertEqual(result["status"], "COUNTEREXAMPLE")
            self.assertEqual(result["observation_kind"], "bag")
            self.assertEqual((result["row_bound"], result["witness_row_bound"]), (bound, 2))
            self.assertEqual(result["table_row_bounds"], {"B": 2})
            self.assertEqual(result["witness_table_row_bounds"], {"A": 2, "B": 1})
            self.assertEqual(sorted(r["k"] for r in result["witness"]["A"]), [8, 9])

    def test_agreement_on_the_smaller_domain_does_not_transfer(self):
        with mock.patch.object(driver, "_sample_problem", wraps=driver._sample_problem) as probe:
            result = self.check(needs_pair=True)
            probe.assert_called_once()
        self.assertEqual(result["status"], "COUNTEREXAMPLE")
        self.assertEqual(len(result["witness"]["B"]), 2)
        self.assertNotIn("witness_row_bound", result)

    def test_proof_priority_and_explicit_rows(self):
        with mock.patch.object(driver, "_sample_problem") as probe:
            self.assertEqual(self.check(changed=False)["status"], "VERIFIED_BOUNDED")
            full = self.check("--explicit-rows")
            self.assertEqual(full["status"], "COUNTEREXAMPLE")
            self.assertNotIn("witness_table_row_bounds", full)
            probe.assert_not_called()

    def test_interrupted_sample_falls_back_to_the_requested_domain(self):
        with mock.patch.object(driver, "_sample_problem", side_effect=ConstructionTimeout):
            result = self.check()
        self.assertEqual(result["status"], "COUNTEREXAMPLE")
        self.assertNotIn("witness_table_row_bounds", result)

    @staticmethod
    def _count_plan(*, threshold=9, changed=False, comparison="gt"):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
            Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Plan, Scan, ScanColumn,
            Snapshot, Sort, SortOrder, Table, UniqueKey,
        )

        key = Column("k", "Int32", False)
        serial = Column("id", "Uint64", False)
        tables = (Table("D", (key,), (UniqueKey(("k",), False),)),
                  Table("F", (key, serial), (UniqueKey(("k", "id"), False),)))
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        d = Scan("d", "D", (ScanColumn("k", "d"),), None, None)
        f = Scan("f", "F", (ScanColumn("k", "f"),), None, None)
        join = Join("join", "d", "f", "inner", (JoinKey("d", "f", False),), truth)
        count = AggregateTrait("f", "count", "n", "Uint64", False, False, False)
        group = Aggregate("counts", "join", ("d",), (count,), "undefined", False)
        args = (Expr("column", column="n"), Expr("literal", result_type="Uint64", nullable=False, value=threshold))
        predicate = Expr(comparison, args[::-1] if comparison in ("lt", "lte") else args)
        if changed:
            predicate = Expr("literal", result_type="Bool", nullable=False, value=False)
        gate = Filter("gate", group.id, predicate)
        top = Sort("sorted", gate.id, (SortOrder("n", True, True),), None, "undefined")
        return Snapshot(tables, Plan((d, f, join, group, gate, top), top.id, ("d", "n"), ()))

    def test_count_sample_repeats_join_keys_but_preserves_hidden_storage_keys(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt_process

        pair = self._count_plan(), self._count_plan(changed=True)
        with mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls:
            result = self.check(bound=10**18, pair=pair)
        self.assertIn("joined_group", [call.args[4].name for call in calls.call_args_list])
        self.assertEqual(result["status"], "COUNTEREXAMPLE")
        self.assertEqual(result["witness_table_row_bounds"], {"D": 1, "F": 10})
        rows = result["witness"]["F"]
        self.assertEqual(len(rows), 10)
        self.assertEqual(len({r["id"] for r in rows}), 10)
        self.assertEqual({r["k"] for r in rows}, {result["witness"]["D"][0]["k"]})

    def test_count_sample_can_match_two_missing_lookup_values(self):
        from dataclasses import replace

        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column, JoinKey, Scan, ScanColumn, Table

        base = self._count_plan()
        dimension, facts = base.tables
        nullable = Column("month", "Int32", True)
        tables = (replace(dimension, columns=(*dimension.columns, nullable)), facts, Table("T", (nullable,), ()))
        d, f, common, group, gate, top = base.plan.nodes
        d = replace(d, columns=(*d.columns, ScanColumn("month", "x")))
        t = Scan("t", "T", (ScanColumn("month", "y"),), None, None)

        def make(null_safe):
            attach = replace(common, id="attach", left=common.id, right=t.id, keys=(JoinKey("x", "y", null_safe),))
            nodes = (d, f, common, t, attach, replace(group, input=attach.id), gate, top)
            return replace(base, tables=tables, plan=replace(base.plan, nodes=nodes))

        result = self.check(bound=10**18, pair=(make(False), make(True)))
        self.assertEqual(result["status"], "COUNTEREXAMPLE")
        self.assertEqual(result["witness_table_row_bounds"], {"D": 1, "T": 1, "F": 10})
        for name in ("D", "T"):
            self.assertIsNone(result["witness"][name][0]["month"])

    def test_count_sample_respects_threshold_direction_and_existing_caps(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.row_samples import join_sample

        for comparison in ("eq", "gt", "gte", "lt", "lte"):
            item = self._count_plan(comparison=comparison)
            bound = TableRowBounds(20, {"D": 1}, {("F", "k"): (2, 4)})
            sample = join_sample((item, item), bound)
            self.assertEqual(sample.caps, {"D": 1, "F": 10 if comparison in ("gt", "lt") else 9})
            self.assertEqual(sample.integer_ranges, bound.integer_ranges)
            self.assertIsNone(join_sample((item, item), TableRowBounds(20, {"D": 1, "F": 8})))
        huge = self._count_plan(threshold=100_000)
        self.assertIsNone(join_sample((huge, huge), 10**18))

    @staticmethod
    def _group_comparison(null_safe):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
            Aggregate, AggregateTrait, AverageStateType, Column, Expr, Filter, Join, JoinKey,
            Plan, Scan, ScanColumn, Snapshot, Table, UniqueKey,
        )

        key = Column("id", "Int32", False)
        unique = (UniqueKey(("id",), False),)
        amount = "Decimal(35,2)"
        tables = (
            Table("teams", (key, Column("team", "Int32", True)), unique),
            Table("days", (key,), unique),
            Table("sales", (key, Column("buyer", "Int32", False), Column("day", "Int32", False),
                            Column("amount", "Decimal(7,2)", True)), unique),
        )
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        nodes = []
        for side in ("x", "y"):
            buyers = (ScanColumn("id", side + "id"), ScanColumn("team", side + "team"))
            fields = tuple(ScanColumn(c, side + c) for c in ("buyer", "day", "amount"))
            teams = Scan(side + "buyers", "teams", buyers, None, None)
            days = Scan(side + "days", "days", (ScanColumn("id", side + "date"),), None, None)
            sales = Scan(side + "sales", "sales", fields, None, None)
            link = Join(side + "link", sales.id, teams.id, "inner", (JoinKey(side + "buyer", side + "id"),), truth)
            rows = Join(side + "rows", link.id, days.id, "inner", (JoinKey(side + "day", side + "date"),), truth)
            total = AggregateTrait(side + "amount", "sum", side + "total", amount, True, False, False)
            by_day = Aggregate(side + "daily", rows.id, (side + "team", side + "date"), (total,), "undefined", False)
            nodes.extend((teams, days, sales, link, rows, by_day))
        mean = AggregateTrait("ytotal", "avg", "mean", amount, True, False, False,
                              AverageStateType(amount, "Uint64", True))
        nodes.append(Aggregate("means", "ydaily", ("yteam",), (mean,), "undefined", False))
        nodes.append(Join("attach", "xdaily", "means", "inner", (JoinKey("xteam", "yteam", null_safe),), truth))
        greater = Expr("gt", (Expr("column", column="xtotal"), Expr("column", column="mean")))
        nodes.append(Filter("above", "attach", greater))
        return Snapshot(tables, Plan(tuple(nodes), "above", ("xteam", "xtotal"), ()))

    def test_repeated_group_lookup_exposes_lost_null_team_above_the_mean(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt_process

        pair = self._group_comparison(True), self._group_comparison(False)
        with mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls:
            result = self.check(bound=10**18, pair=pair)
        self.assertIn("joined_group", [call.args[4].name for call in calls.call_args_list])
        self.assertEqual(result["status"], "COUNTEREXAMPLE")
        self.assertEqual(result["witness_table_row_bounds"], {"teams": 1, "days": 2, "sales": 2})
        self.assertEqual(result["witness_row_bound"], 2)
        self.assertIsNone(result["witness"]["teams"][0]["team"])
        self.assertEqual({row["amount"] for row in result["witness"]["sales"]}, {100, 300})
        self.assertEqual(len(result["witness"]["days"]), 2)

    def test_dropping_the_group_key_needs_two_different_teams(self):
        from dataclasses import replace
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt_process

        before = self._group_comparison(True)
        nodes = tuple(replace(n, kind="cross", keys=()) if n.id == "attach" else n for n in before.plan.nodes)
        after = replace(before, plan=replace(before.plan, nodes=nodes))
        pair = before, after
        with mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls:
            result = self.check(bound=2, pair=pair)
        self.assertIn("joined_group", [call.args[4].name for call in calls.call_args_list])
        self.assertEqual(result["status"], "COUNTEREXAMPLE")
        witness = result["witness"]
        self.assertEqual({row["amount"] for row in witness["sales"]}, {100, 300})
        self.assertEqual({row["id"] for row in witness["teams"]}, {1, 2})
        self.assertEqual(len({row["team"] for row in witness["teams"]}), 2)

        # The suggested integers cannot satisfy this domain. A failed
        # search must leave the complete comparison available.
        limited = self.check("--integer-range", "teams.id=8..9", bound=2, pair=pair)
        self.assertEqual(limited["status"], "COUNTEREXAMPLE")
        self.assertEqual({row["id"] for row in limited["witness"]["teams"]}, {8, 9})

    def test_incompatible_filters_on_lookup_aliases_keep_room_for_both_rows(self):
        from dataclasses import replace
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Expr
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.row_samples import join_sample

        base = self._group_comparison(True)

        def restrict(node):
            if node.id not in {"xbuyers", "ybuyers"}:
                return node
            column = Expr("column", column=node.id[0] + "id")
            value = Expr("literal", result_type="Int32", nullable=False, value=1 if node.id == "xbuyers" else 2)
            return replace(node, predicate=Expr("eq", (column, value)))

        filtered = replace(base, plan=replace(base.plan, nodes=tuple(map(restrict, base.plan.nodes))))
        self.assertIsNotNone(join_sample((base, base), 2))
        self.assertIsNone(join_sample((base, filtered), 2))

    @staticmethod
    def _union_plan(changed=False, arms="ABC"):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
            Column, Expr, Filter, Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table, UnionAll, UnionInput,
        )

        tables = tuple(Table(t, (Column("k", "Int32", False),), ()) for t in (*arms, "dim", "ret"))
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        nodes = []

        def scan(name, table):
            nodes.append(Scan(name, table, (ScanColumn("k", name),), None, None))
            return name

        for side in ("l", "r"):
            inputs = []
            for arm in arms:
                root = side + arm
                fact = scan(root + "k", arm)
                dim = scan(root + "d", "dim")
                ret = scan(root + "r", "ret")
                nodes.append(Join(root + "j", fact, dim, "cross", (), truth))
                nodes.append(Join(root, root + "j", ret, "left", (JoinKey(fact, ret, False),), truth))
                inputs.append(UnionInput(root, (fact, dim, ret)))
            nodes.append(UnionAll(side, tuple(inputs), (side + "k", side + "d", side + "r"), False))
        nodes.append(Join("pairs", "l", "r", "cross", (), truth))
        condition = Expr("lt", (Expr("column", column="ld"), Expr("column", column="rd")))
        gate = Expr("literal", result_type="Bool", nullable=False, value=False) if changed else condition
        nodes.append(Filter("out", "pairs", gate))
        return Snapshot(tables, Plan(tuple(nodes), "out", ("ld", "rd"), ()))

    def test_join_of_unions_can_leave_unused_sales_and_returns_empty(self):
        pair = self._union_plan(), self._union_plan(True)
        result = self.check("--integer-range", "dim.k=7..8", pair=pair, bound=10**18)
        self.assertEqual(result["status"], "COUNTEREXAMPLE")
        self.assertEqual(result["witness_table_row_bounds"], {"A": 1, "B": 1, "C": 0, "dim": 2, "ret": 0})
        self.assertEqual(sorted(row["k"] for row in result["witness"]["dim"]), [7, 8])
        self.assertEqual(result["witness"]["C"], [])
        self.assertEqual(result["witness"]["ret"], [])

    def test_union_sample_preserves_tighter_caps_and_bounds_alternatives(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.row_samples import join_sample

        base = self._union_plan()
        bound = TableRowBounds(2, {"A": 0, "dim": 1}, {("B", "k"): (1, 2)})
        sample = join_sample((base, base), bound)
        self.assertEqual(sample.caps, {"A": 0, "B": 1, "C": 0, "dim": 1, "ret": 0})
        self.assertEqual(sample.integer_ranges, bound.integer_ranges)
        many = self._union_plan(arms="ABCDE")
        self.assertIsNone(join_sample((many, many), 2))


class LoweredPlanDiagnosticsTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_routed_order_witness_reaches_the_offset_without_lifting_agreement(self):
        from .test_sort import logical_ordered_limit, order_item, staged_top_sort_merge

        def compare(offset, *extra):
            before = logical_ordered_limit([order_item("a.k1", True, True)], 1, offset)
            after = staged_top_sort_merge([order_item("a.k1", False, False)], partial_limit=offset + 1,
                                          final_offset=offset)
            hashes = {"native_capture_sha256": "fixed", "native_structure_sha256": [{"before": "a", "after": "b"}]}
            loader = mock.Mock(return_value=(((before, after),), hashes))
            args = ["--capture", "report", "--solver", str(SOLVER), "--rows", str(10**18), *extra]
            return cli.run(args, native_loader=object(), native_capture_loader=loader)[1]

        hit = compare(2)
        self.assertEqual((hit["status"], hit["observation_kind"]), ("COUNTEREXAMPLE", "sequence"))
        self.assertEqual((hit["row_bound"], hit["witness_row_bound"]), (10**18, 3))
        self.assertEqual(len(hit["witness"]["A"]), 3)
        # A two-row table cannot reach the first output. Its own complete
        # comparison can prove equality. A sample cannot prove it at 10**18.
        self.assertEqual(compare(2, "--table-rows", "A=2")["status"], "VERIFIED_BOUNDED")
        for result in (compare(32), compare(2, "--explicit-rows")):
            self.assertEqual(result["status"], "UNSUPPORTED")
            self.assertNotIn("witness", result)

    def test_endpoint_cannot_use_an_independently_anchored_logical_proof(self):
        from .test_row_lifting import plan

        before, after = plan(("filter",)), plan(("filter",))
        hashes = {"native_capture_sha256": "report", "native_structure_sha256": [{"before": "a", "after": "b"}]}
        other = driver.build_transformation_pair_problem(before, after, 2, observation_snapshot=before)
        self.assertTrue(other.unconditional_certificate)
        with mock.patch.object(driver, "build_problem", return_value=other), mock.patch.object(driver, "solve") as solve:
            code, verdict = cli.run(["--capture", "report", "--solver", "unused"],
                                    native_capture_loader=lambda _: (((before, after),), hashes))
        self.assertEqual((code, verdict["status"]), (2, "UNSUPPORTED"))
        self.assertIn("different observation", verdict["reason"])
        self.assertNotIn("proof_origin", verdict)
        solve.assert_not_called()

    @staticmethod
    def _changed_capture(_):
        from .test_row_lifting import plan, staged_distinct

        pair = plan(("filter", "distinct", 2)), staged_distinct(threshold=12)
        hashes = {"native_capture_sha256": "report", "native_structure_sha256": [{"before": "a", "after": "b"}]}
        return (pair,), hashes

    def test_solver_failure_retains_the_request_without_claiming_a_proof(self):
        with tempfile.TemporaryDirectory() as work:
            for restrictions in ([], ["--table-rows", "items=3"]):
                with self.subTest(restrictions=restrictions):
                    args = ["--capture", "report", "--solver", str(Path(work) / "missing"), *restrictions]
                    code, verdict = cli.run(args, native_capture_loader=self._changed_capture)
                    self.assertEqual((code, verdict["status"]), (2, "SOLVER_ERROR"))
                    self.assertEqual(verdict["native_capture_sha256"], "report")
                    self.assertEqual(verdict["row_bound"], 2)
                    if restrictions:
                        self.assertEqual(verdict["table_row_bounds"], {"items": 2})
                    self.assertNotIn("proof_method", verdict)
                    self.assertNotIn("solver_row_bound", verdict)

    def test_unwritable_formula_is_a_cli_error_before_solving(self):
        with tempfile.TemporaryDirectory() as work, mock.patch.object(driver, "solve") as solve:
            path = Path(work) / "missing" / "query.smt2"
            args = ["--capture", "report", "--emit-smt", str(path), "--solver", "unused"]
            code, verdict = cli.run(args, native_capture_loader=self._changed_capture)
            self.assertEqual((code, verdict["status"]), (2, "INVALID_ARGUMENT"))
            self.assertEqual(verdict["row_bound"], 2)
            self.assertEqual(verdict["native_capture_sha256"], "report")
            self.assertIn("--emit-smt", verdict["reason"])
            self.assertIn(str(path), verdict["reason"])
            self.assertNotIn("proof_method", verdict)
            self.assertFalse(path.exists())
            solve.assert_not_called()

    def test_invalid_archive_hashes_cannot_establish_a_common_anchor(self):
        args = ["before", "after", "--observation", "anchor", "--diagnostic-transformation-pair",
                "--solver", "unused"]
        for role in ("before", "after", "anchor"):
            for digest in (None, "", 7):
                def load(path):
                    return object(), digest if path.name == role else path.name

                with self.subTest(role=role, digest=digest), mock.patch.object(
                        driver, "build_transformation_pair_problem") as build:
                    code, verdict = cli.run(args, native_loader=load)
                    self.assertEqual((code, verdict["status"]), (2, "UNSUPPORTED"))
                    self.assertIn("native archive hash", verdict["reason"])
                    self.assertNotIn("native_structure_sha256", verdict)
                    build.assert_not_called()

    def test_capture_metadata_cannot_change_a_verdict(self):
        args = ["--capture", "report", "--solver", "unused", "--rows", "7"]
        identity = {"native_capture_sha256": "report", "native_structure_sha256": [{"before": "a", "after": "b"}]}
        for extra in ({"row_bound": 10**18}, {"status": "VERIFIED_BOUNDED"}, {"proof_method": "smt"},
                      {"witness": {}}, {"native_structure_sha256": []}, {"native_structure_sha256": [{"after": "b"}]}):
            with self.subTest(extra=extra), mock.patch.object(driver, "build_problem") as build:
                loader = mock.Mock(return_value=(((object(), object()),), identity | extra))
                code, verdict = cli.run(args, native_capture_loader=loader)
                self.assertEqual((code, verdict["status"]), (2, "UNSUPPORTED"))
                self.assertIn("capture", verdict["reason"])
                self.assertEqual(verdict["row_bound"], 7)
                self.assertTrue(extra.keys().isdisjoint(verdict.keys() - {"status", "row_bound"}))
                build.assert_not_called()

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_witness_requires_the_same_admitted_capture_at_both_bounds(self):
        loader = mock.Mock(side_effect=[ConstructionTimeout("expired while reading"), self._changed_capture(None)])
        code, report = cli.run(["--capture", "report", "--solver", str(SOLVER), "--row-bounds", "2", "20"],
                               native_capture_loader=loader)
        small, large = report["results"]
        self.assertEqual((code, small["status"], large["status"]), (2, "COUNTEREXAMPLE", "UNKNOWN"))
        self.assertEqual(small["witness"]["items"][0]["x"], 11)
        self.assertEqual(large["phase"], "construction")
        self.assertNotIn("witness", large)
        self.assertNotIn("native_capture_sha256", large)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_explicit_capture_rechecks_every_bound_and_result(self):
        from .test_row_lifting import plan, staged_distinct

        before = plan(("filter", "distinct", 2))
        for slots in (1, 2):
            pair = before, staged_distinct()
            hashes = {"native_capture_sha256": "fixed", "native_structure_sha256": [{"before": "a", "after": "b"}] * slots}
            loader = mock.Mock(return_value=((pair,) * slots, hashes))
            output = io.StringIO()
            args = ["--capture", "report", "--solver", str(SOLVER), "--explicit-rows", "--explain-proof",
                    "--row-bounds", "1", "2", str(10**18)]
            with redirect_stdout(output):
                code = cli.main(args, native_loader=object(), native_capture_loader=loader)
            self.assertEqual(code, 2)
            loader.assert_called_once_with(Path("report"))
            one, two, large = json.loads(output.getvalue())["results"]
            for row in (one, two, large):
                self.assertTrue(row["explicit_rows"])
                self.assertNotIn("solver_row_bound", row)
                self.assertNotIn("implied_by_row_bound", row)
            self.assertEqual(large["status"], "UNSUPPORTED")
            self.assertIn("candidate rows", large["reason"])
            for row in (one, two):
                self.assertEqual((row["status"], row.get("proof_method")), ("VERIFIED_BOUNDED", "smt"))
                self.assertEqual(row["proof_origin"], "symbolic_rows")
                self.assertEqual(len(row["proof_evidence"]["inputs"]), slots)
                self.assertEqual(row["proof_evidence"]["bounds"]["row_bound"], row["row_bound"])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_the_largest_structural_check_is_run_and_reported_as_direct(self):
        from .test_physical_congruence import aggregate_pair

        for slots in (1, 2):
            hashes = {"native_capture_sha256": "fixed", "native_structure_sha256": [{"before": "a", "after": "b"}] * slots}
            loader = mock.Mock(return_value=((aggregate_pair(),) * slots, hashes))
            args = ["--capture", "report", "--solver", str(SOLVER), "--explain-proof",
                    "--row-bounds", "2", str(10**18)]
            code, verdict = cli.run(args, native_loader=object(), native_capture_loader=loader)
            self.assertEqual(code, 0)
            small, large = verdict["results"]
            self.assertEqual(large["proof_origin"], "structural")
            self.assertEqual(small["proof_origin"], "inherited")
            self.assertEqual(small["inherited_origin"], "structural")
            self.assertEqual(small["proof_evidence"], large["proof_evidence"])
            record = large["proof_evidence"]
            self.assertEqual(record["bounds"], {"row_bound": 10**18, "task_bound": 2})
            self.assertEqual(record["residual_obligations"], [])
            self.assertEqual(len(record["inputs"]), slots)
            tree = record["derivation"]
            if slots == 2:
                self.assertEqual(tree["rule"], "buffered_results")
                self.assertEqual([s["facts"]["ordinal"] for s in tree["children"]], [0, 1])
                tree = tree["children"][0]["children"][0]
            placement, checked = tree["children"]
            self.assertEqual(placement["children"][0]["rule"], "combine_partial_and_final_aggregate")
            self.assertEqual(checked["facts"]["observation"], "bag")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_rounding_example_for_saved_pair_respects_bound_and_formula_request(self):
        from .test_logical_congruence import split_distinct_pair

        # Two rounded integer results can depend on the same scan.
        # A single such result now has a visit correspondence.
        before, after = split_distinct_pair(False, distinct="avg", average=True)
        with tempfile.TemporaryDirectory() as work:
            observation = Path(work) / "observation.json"
            observation.write_text("{}")
            formula = Path(work) / "proof.smt2"

            def check(rows, *extra):
                args = ["before", "after", "--diagnostic-transformation-pair", "--solver", str(SOLVER),
                        "--diagnostic-observation-snapshot", str(observation), "--rows", str(rows), *extra]
                stream = io.StringIO()
                with (mock.patch.object(driver, "load_snapshot", side_effect=[before, after]),
                      mock.patch.object(driver, "parse_snapshot_bytes", return_value=before),
                      redirect_stdout(stream), redirect_stderr(stream)):
                    code = cli.main(args)
                return code, json.loads(stream.getvalue())

            code, verdict = check(10**18)
            self.assertEqual((code, verdict["status"], verdict["row_bound"]), (2, "UNKNOWN", 10**18))
            self.assertIn("observation_snapshot_sha256", verdict)
            self.assertEqual(verdict["rounding_example"]["sample_bounds"]["row_bound"], 3)
            self.assertNotIn("proof_method", verdict)
            code, verdict = check(2)
            self.assertEqual((code, verdict["status"]), (0, "VERIFIED_BOUNDED"))
            self.assertEqual(verdict["proof_obligation"], "outcome_language_equality")
            self.assertEqual(verdict["input_semantic_mode"], before.semantic_mode)
            self.assertNotIn("semantic_mode", verdict)
            code, verdict = check(2, "--emit-smt", str(formula))
            self.assertEqual(verdict["proof_obligation"], "outcome_language_equality")
            self.assertIn("outcome language equality", formula.read_text())
            formula = Path(work) / "rows.smt2"
            code, verdict = check(10**18, "--emit-smt", str(formula))
            self.assertEqual((code, verdict["status"]), (2, "UNSUPPORTED"))
            self.assertNotIn("rounding_example", verdict)
            self.assertFalse(formula.exists())
            code, verdict = check(10**18, "--explicit-rows")
            self.assertEqual((code, verdict["status"]), (2, "UNSUPPORTED"))
            self.assertNotIn("rounding_example", verdict)
            code, verdict = check(2, "--explicit-rows", "--emit-smt", str(formula))
            self.assertEqual((code, verdict["status"], verdict["proof_method"]), (0, "VERIFIED_BOUNDED", "smt"))
            self.assertNotIn("proof_obligation", verdict)
            self.assertEqual(verdict["semantic_mode"], before.semantic_mode)
            self.assertIn("declare-fun", formula.read_text())


@unittest.skipUnless(hasattr(signal, "setitimer"), "requires POSIX timers")
class ConstructionDeadlineTest(unittest.TestCase):
    def test_native_chain_precedes_general_smt_and_falls_back_to_the_endpoints_once(self):
        from .test_subplans import _scan_scalar_snapshot
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import Result

        snapshots = {name: parse_snapshot(_scan_scalar_snapshot()) for name in "abc"}
        names = {id(snapshot): name for name, snapshot in snapshots.items()}
        args = ["a", "c", "--via", "b", "--observation", "a", "--diagnostic-transformation-pair",
                "--rows", "2", "--solver", "z3", "--timeout-ms", "1234", "--construction-timeout-ms", "1000"]

        def loaded(path):
            return snapshots[str(path)], str(path)

        def build(before, after, *args, **kwargs):
            pair = names[id(before)] + names[id(after)]
            method = Method.BAG if pair == "ab" else None
            return SimpleNamespace(pair=pair, observation_kind="bag", method=method, semantic_mode=None, evidence=None,
                                   proof_method=method.code if method else None, soundness_exclusions=(),
                                   model=ModelSemantics(), solver_row_bound=None, can_check_disjointness=False)

        for last_link, endpoint in (("VERIFIED_BOUNDED", None), ("COUNTEREXAMPLE", "VERIFIED_BOUNDED"),
                                    ("COUNTEREXAMPLE", "UNKNOWN"), ("UNKNOWN", "COUNTEREXAMPLE")):
            calls = []

            def solve(problem, solver, bound, timeout):
                self.assertEqual(signal.getitimer(signal.ITIMER_REAL), (0, 0))
                self.assertEqual((bound, timeout), (2, 1234))
                calls.append(problem.pair)
                status = {"ab": "VERIFIED_BOUNDED", "bc": last_link, "ac": endpoint}[problem.pair]
                if status == "COUNTEREXAMPLE":
                    return Result(status, bound, witness={problem.pair: []})
                return Result(status, bound, reason="timeout" if status == "UNKNOWN" else None)

            with self.subTest(link=last_link, endpoint=endpoint), \
                    mock.patch.object(driver, "build_transformation_pair_problem", side_effect=build), \
                    mock.patch.object(driver, "solve", side_effect=solve), redirect_stdout(io.StringIO()) as out:
                cli.main(args, native_loader=loaded)
                verdict = json.loads(out.getvalue())
                self.assertEqual(calls, ["ab", "bc"] if endpoint is None else ["ab", "bc", "ac"])
                self.assertEqual(verdict["status"], endpoint or "VERIFIED_BOUNDED")
                if endpoint is None:
                    self.assertEqual(verdict["proof_method"], "native_pair_chain")
                elif endpoint == "COUNTEREXAMPLE":
                    self.assertEqual(verdict["witness"], {"ac": []})
                elif endpoint == "UNKNOWN":
                    self.assertEqual(verdict["chain_stopped"]["link"], 2)
                    self.assertNotIn("witness", verdict)
                else:
                    self.assertEqual(verdict["proof_method"], "smt")

    def test_native_chain_composes_only_the_same_domain_observation_and_plan_bytes(self):
        from .test_subplans import _scan_scalar_snapshot

        snapshot = parse_snapshot(_scan_scalar_snapshot())
        args = ["a", "c", "--via", "b", "--observation", "anchor", "--diagnostic-transformation-pair",
                "--rows", "17", "--solver", "z3", "--table-rows", "Scalar=3"]
        common = {"row_bound": 17, "task_bound": 2, "table_row_bounds": {"Scalar": 3},
                  "comparison_scope": "OPTIMIZER_TRANSFORMATION_PAIR"}
        expected = {"before": "a", "after": "c", "observation": "anchor"}
        for mutation in ("none", "counterexample", "observation", "domain", "middle bytes", "anchor bytes", "mode",
                         "first matches", "second matches"):
            def direct(settings, *unused):
                a, b = str(settings.before), str(settings.after)
                digests = {**expected, "before": a, "after": b}
                if (a, b) == ("a", "c"):
                    return 2, {**common, "native_structure_sha256": digests, "status": "UNSUPPORTED", "reason": "too large"}
                link = {**common, "native_structure_sha256": digests, "status": "VERIFIED_BOUNDED", "observation_kind": "sequence"}
                if mutation in {"first matches", "second matches"}:
                    if (a == "a") == (mutation == "first matches"):
                        link.update(cli.outcome_equality_metadata("binary64"))
                    else:
                        link["semantic_mode"] = "binary64"
                if a == "b":
                    if mutation == "counterexample":
                        return 1, {**link, "status": "COUNTEREXAMPLE", "witness": {"Scalar": []}}
                    if mutation == "observation":
                        link["observation_kind"] = "bag"
                    if mutation == "domain":
                        link["table_row_bounds"] = {"Scalar": 1}
                    if mutation == "mode":
                        link["semantic_mode"] = "binary64"
                    if mutation in ("middle bytes", "anchor bytes"):
                        digests["before" if mutation == "middle bytes" else "observation"] = "changed"
                return 0, link

            stream = io.StringIO()
            with self.subTest(mutation=mutation), mock.patch.object(driver, "check", side_effect=direct), redirect_stdout(stream), redirect_stderr(stream):
                code = cli.main(args, native_loader=lambda path: (snapshot, str(path)))
                verdict = json.loads(stream.getvalue())
                self.assertEqual(verdict["native_structure_sha256"], expected)
                if mutation in {"none", "first matches", "second matches"}:
                    self.assertEqual((code, verdict["status"], verdict["proof_method"]), (0, "VERIFIED_BOUNDED", "native_pair_chain"))
                    self.assertEqual(verdict["proof_origin"], "chain")
                    if mutation != "none":
                        self.assertEqual(verdict["input_semantic_mode"], "binary64")
                        self.assertEqual(verdict["proof_obligation"], "outcome_language_equality")
                        self.assertNotIn("semantic_mode", verdict)
                    self.assertEqual(verdict["table_row_bounds"], {"Scalar": 3})
                    self.assertEqual([(s["before"], s["after"]) for s in verdict["proof_chain"]], [("a", "b"), ("b", "c")])
                else:
                    self.assertEqual((code, verdict["status"], verdict["chain_stopped"]["link"]), (2, "UNSUPPORTED", 2))
                    self.assertNotIn("witness", verdict)

    def test_native_chain_rejects_nonadjacent_conflicting_parameter_types(self):
        from .test_parameters import literal, parameter, snapshot

        args = ["a", "c", "--via", "b", "--observation", "b", "--diagnostic-transformation-pair", "--solver", "z3"]

        def loaded(path):
            extra = None if str(path) == "b" else parameter(scalar_type="Int64" if str(path) == "a" else "Bool")
            return parse_snapshot(snapshot(literal(1), extra)), str(path)

        def direct(settings, *unused):
            a, b = str(settings.before), str(settings.after)
            mismatch = a == "a" and b == "c"
            verdict = {"status": "UNSUPPORTED" if mismatch else "VERIFIED_BOUNDED", "row_bound": 2,
                       "task_bound": 2, "native_structure_sha256": {"before": a, "after": b, "observation": "b"},
                       "observation_kind": "bag", "comparison_scope": "OPTIMIZER_TRANSFORMATION_PAIR"}
            return (2 if mismatch else 0), verdict

        stream = io.StringIO()
        with mock.patch.object(driver, "check", side_effect=direct), redirect_stdout(stream), redirect_stderr(stream):
            self.assertEqual(cli.main(args, native_loader=loaded), 2)
        verdict = json.loads(stream.getvalue())
        self.assertIn("inconsistent declaration", verdict["chain_stopped"]["reason"])

    def test_sparse_scalar_probe_only_transfers_a_decoded_counterexample(self):
        from .test_subplans import _scan_scalar_snapshot

        raw = _scan_scalar_snapshot()
        raw["schema"]["tables"] += [
            {**raw["schema"]["tables"][0], "name": name} for name in ("B", "C")
        ]
        snapshot = parse_snapshot(raw)
        digest = {"before": "left", "after": "right", "observation": "anchor"}
        common = {"native_structure_sha256": digest, "task_bound": 2}
        requested = ["before", "after", "--observation", "anchor", "--diagnostic-transformation-pair",
                     "--table-rows", "B=0", "--solver", "z3", "--search-scalar-witness"]

        def loaded(path):
            return snapshot, str(path)

        for outcome in ("COUNTEREXAMPLE", "VERIFIED_BOUNDED", "UNKNOWN"):
            calls = []

            def check(settings, *args):
                calls.append((settings.rows, settings.table_rows))
                if len(settings.table_rows) == 1:
                    return 2, {**common, "row_bound": settings.rows, "status": "UNSUPPORTED", "table_row_bounds": {"B": 0}}
                result = {**common, "row_bound": 2, "status": outcome, "table_row_bounds": {"A": 2, "B": 0, "C": 1}}
                if outcome == "COUNTEREXAMPLE":
                    result["witness"] = {"A": [{"x": 1}, {"x": 2}], "B": [], "C": [{}]}
                return 0, result

            with self.subTest(outcome=outcome), mock.patch.object(driver, "check", side_effect=check), redirect_stdout(io.StringIO()) as out:
                code = cli.main([*requested, "--row-bounds", "0", "2", "1000"], native_loader=loaded)
                zero, two, large = json.loads(out.getvalue())["results"]
                self.assertEqual(calls[-1], (2, ["A=2", "B=0", "C=1"]))
                self.assertEqual(len(calls), 4)
                self.assertEqual((code, zero["status"]), (2, "UNSUPPORTED"))
                for row in (two, large):
                    self.assertEqual(row["table_row_bounds"], {"B": 0})
                    if outcome == "COUNTEREXAMPLE":
                        self.assertEqual((row["status"], row["witness_row_bound"]), (outcome, 2))
                        self.assertEqual(row["witness_table_row_bounds"], {"A": 2, "B": 0, "C": 1})
                    else:
                        self.assertEqual(row["status"], "UNSUPPORTED")
                        self.assertNotIn("witness_table_row_bounds", row)

    def test_timeout_during_loading_building_or_rendering_is_unknown(self):
        def slow(*args, **kwargs):
            time.sleep(0.25)
            return mock.sentinel.unfinished

        for phase in ("load", "build", "render"):
            with self.subTest(phase=phase), tempfile.TemporaryDirectory() as directory:
                artifact = Path(directory) / "formula.smt2"
                artifact.write_text("previous artifact")
                problem = SimpleNamespace(observation_kind=None, evidence=None, formula=mock.Mock(return_value="formula"))
                if phase == "render":
                    problem.formula.side_effect = slow
                output = io.StringIO()
                previous = signal.getsignal(signal.SIGALRM)
                with (
                    mock.patch.object(driver, "load_snapshot", side_effect=slow if phase == "load" else None),
                    mock.patch.object(driver, "build_problem", return_value=problem,
                                      side_effect=slow if phase == "build" else None),
                    mock.patch.object(driver, "solve") as solve,
                    redirect_stdout(output),
                ):
                    code = cli.main(["before", "after", "--solver", "solver", "--emit-smt", str(artifact),
                                     "--construction-timeout-ms", "20"])
                self.assertEqual(code, 2)
                verdict = json.loads(output.getvalue())
                self.assertEqual(verdict["status"], "UNKNOWN")
                self.assertEqual(verdict["phase"], "construction")
                self.assertEqual((verdict["row_bound"], verdict["task_bound"]), (2, 2))
                self.assertEqual(verdict["construction_timeout_ms"], 20)
                solve.assert_not_called()
                self.assertEqual(artifact.read_text(), "previous artifact")
                self.assertEqual(signal.getsignal(signal.SIGALRM), previous)
                self.assertEqual(signal.getitimer(signal.ITIMER_REAL), (0, 0))

    def test_construction_timer_is_removed_before_solving(self):
        previous = signal.getsignal(signal.SIGALRM)

        def solve(*args):
            self.assertEqual(signal.getitimer(signal.ITIMER_REAL), (0, 0))
            self.assertEqual(signal.getsignal(signal.SIGALRM), previous)
            return SimpleNamespace(status="VERIFIED_BOUNDED", to_json=lambda: {"status": "VERIFIED_BOUNDED"})

        with (
            mock.patch.object(driver, "load_snapshot"),
            mock.patch.object(driver, "build_problem", return_value=SimpleNamespace(
                observation_kind=None, method=None, evidence=None, proof_method=None, solver_row_bound=None)),
            mock.patch.object(driver, "solve", side_effect=solve),
            redirect_stdout(io.StringIO()) as output,
        ):
            self.assertEqual(cli.main(["before", "after", "--solver", "solver",
                                       "--construction-timeout-ms", "500"]), 0)
        self.assertEqual(json.loads(output.getvalue())["status"], "VERIFIED_BOUNDED")

    def test_existing_timer_is_not_replaced(self):
        with (
            mock.patch.object(signal, "getitimer", return_value=(1, 0)),
            mock.patch.object(signal, "setitimer") as timer,
            mock.patch.object(signal, "signal") as handler,
            redirect_stderr(io.StringIO()) as output,
        ):
            self.assertEqual(cli.main(["before", "after", "--solver", "solver",
                                       "--construction-timeout-ms", "20"]), 2)
        self.assertEqual(json.loads(output.getvalue())["status"], "INVALID_ARGUMENT")
        timer.assert_not_called()
        handler.assert_not_called()

    def test_unavailable_deadline_cannot_erase_the_callers_handler(self):
        previous = signal.getsignal(signal.SIGALRM)
        for value in (0, -1, True, 10**400):
            with self.subTest(value=value), self.assertRaises(DeadlineUnavailable), construction_deadline(value):
                self.fail("construction started without its requested deadline")
            self.assertEqual(signal.getsignal(signal.SIGALRM), previous)
        with (mock.patch.object(signal, "getsignal", return_value=None), mock.patch.object(signal, "signal") as install,
              self.assertRaises(DeadlineUnavailable), construction_deadline(100)):
            self.fail("a native handler would have been lost")
        install.assert_not_called()

    def test_exception_restores_the_original_signal_handler(self):
        previous = signal.getsignal(signal.SIGALRM)
        with self.assertRaisesRegex(RuntimeError, "construction failed"):
            with construction_deadline(500):
                raise RuntimeError("construction failed")
        self.assertEqual(signal.getsignal(signal.SIGALRM), previous)
        self.assertEqual(signal.getitimer(signal.ITIMER_REAL), (0, 0))

    def test_bundle_timeout_preserves_comparison_scope(self):
        with (
            mock.patch.object(driver, "load_bundle"),
            mock.patch.object(driver, "build_bundle_problem", side_effect=ConstructionTimeout("expired")),
            mock.patch.object(driver, "solve") as solve,
            redirect_stdout(io.StringIO()) as output,
        ):
            self.assertEqual(cli.main(["--bundle", "bundle", "--solver", "solver",
                                       "--construction-timeout-ms", "20"]), 2)
        verdict = json.loads(output.getvalue())
        self.assertEqual(verdict["status"], "UNKNOWN")
        self.assertEqual(verdict["comparison_scope"], "BUFFERED_RESULT_BUNDLE")
        solve.assert_not_called()

    def test_invalid_budget_is_rejected(self):
        for value in ("0", "-1"):
            with redirect_stderr(io.StringIO()) as output:
                self.assertEqual(cli.main(["before", "after", "--solver", "solver",
                                           "--construction-timeout-ms", value]), 2)
            self.assertEqual(json.loads(output.getvalue())["status"], "INVALID_ARGUMENT")


if __name__ == "__main__":
    unittest.main()
