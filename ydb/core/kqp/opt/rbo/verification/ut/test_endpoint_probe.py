"""An endpoint diagnostic must prove the whole query under its stated restrictions."""

from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
import io
import json
import math
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import (
    average_probe, bundle, cli, conditional_proofs, endpoint_probe, moment_examples, restricted_proof, verify,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.aggregate_inputs import moment_requirements
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound, TableRowBounds, resolve_table_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Table, UniqueKey,
)
from .test_checked_concat import _logical_snapshot, _native_concat, _staged_top_snapshot
from .test_verify import SOLVER, aggregate_stage_snapshot

BOUND = 10**18


def average(staged, *, grouped=False, duplicate=False, kind="Int16"):
    plan = aggregate_stage_snapshot("avg", grouped, staged, nullable_input=True, duplicate_input=duplicate)
    table, = plan.tables
    key, value = table.columns
    table = replace(table, columns=(key, replace(value, type=kind)))
    nodes = []
    for node in plan.plan.nodes:
        if isinstance(node, Aggregate):
            trait, = node.aggregates
            trait = replace(trait, state=replace(trait.state, source_type=kind))
            node = replace(node, aggregates=(trait,))
        nodes.append(node)
    return replace(plan, tables=(table,), semantic_mode=BINARY64_SEMANTIC_MODE,
                   plan=replace(plan.plan, nodes=tuple(nodes)))


def counted_mean(staged, *, count="a.x"):
    snapshot = average(staged, grouped=True, kind="Int64")
    nodes = []
    for node in snapshot.plan.nodes:
        if isinstance(node, Aggregate):
            if node.phase == "final":
                trait = AggregateTrait("partial_n", "sum", "n", "Uint64", False, False, False)
            else:
                name = "partial_n" if node.phase == "intermediate" else "n"
                trait = AggregateTrait(count, "count", name, "Uint64", False, False, False)
            node = replace(node, aggregates=(*node.aggregates, trait))
        nodes.append(node)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes), output=(*snapshot.plan.output, "n")))


class EndpointProbeTest(unittest.TestCase):
    def test_avg_only_endpoint_keeps_its_public_premise_when_sampling(self):
        left, right = counted_mean(False), counted_mean(True)
        probe, report = average_probe.prepare_endpoint(left, right, BOUND, 5000)
        self.assertEqual(report, endpoint_probe.explain(((left, right),), BOUND))
        slot, = report["conditional_proof"]["results"]
        premise, = slot["initial_average_inputs"]
        self.assertNotIn("function", premise)
        self.assertEqual(probe.group, dict(premise, function="avg"))
        self.assertEqual(average_probe.prepare_endpoint(left, right, 2, 5000), (None, None))

    def test_projected_counts_use_the_original_bound_and_routing(self):
        left, right = counted_mean(False), counted_mean(True)
        pair = left, right
        report = endpoint_probe.explain((pair,), BOUND)
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertIn("conditional_proof", report)
        self.assertEqual(report["schedule_independent_projection"], {
            "positions": [0, 2], "columns": ["a.k", "n"], "observation_kind": "bag",
            "proof_method": "physical_reduction_projection",
        })
        self.assertNotIn("schedule_independent_projection", endpoint_probe.explain((pair, pair), BOUND))
        edge, = right.stage_graph.edges
        local = replace(edge, kind="map", keys=(), hash_function=None, use_spilling=None)
        misrouted = replace(right, stage_graph=replace(right.stage_graph, edges=(local,)))
        for changed in (misrouted, counted_mean(True, count="a.k")):
            self.assertIsNone(conditional_proofs.endpoint_reduction_projection(((left, changed),), BOUND))

    @unittest.skipUnless(SOLVER, "needs Z3")
    def test_projected_counts_against_explicit_task_rows(self):
        def select(snapshot):
            return replace(snapshot, plan=replace(snapshot.plan, output=("a.k", "n")))

        # Leave AVG live and compare the selected outputs without any stage fold.
        left = select(counted_mean(False))
        for column, expected in (("a.x", "VERIFIED_BOUNDED"), ("a.k", "COUNTEREXAMPLE")):
            right = select(counted_mean(True, count=column))
            problem = verify.build_problem(left, right, 2, 10000)
            self.assertEqual(verify.solve(problem, SOLVER, 2, 10000).status, expected)

    def test_decimal_projection_requires_a_visible_result(self):
        for grouped in (False, True):
            pair = tuple(aggregate_stage_snapshot("sum", grouped, side, input_type="Decimal(35,0)",
                                                  nullable_input=True) for side in (False, True))
            report = endpoint_probe.explain((pair,), BOUND)
            self.assertEqual(report["status"], "UNKNOWN")
            if grouped:
                self.assertEqual(report["schedule_independent_projection"]["positions"], [0])
            else:
                self.assertNotIn("schedule_independent_projection", report)

    def test_replay_arguments_round_trip_all_limits_and_ambiguous_names(self):
        path = "/Root/a b"
        name = f"cluster:1:a;path:9:{path};path_id:3:1:2;sys_view:0:;version:1:1;"
        table = Table(name, (Column("x", "Int64", False), Column("y", "Int64", False),
                             Column("t", "Utf8", True), Column("v", "Decimal(8,2)", True)), ())
        bound = resolve_table_bounds(10, [f"{path}=7"], (table,), [f"{path}.x=-1..2"], [f"{path}:x=y"],
                                     [f"{path}.t=9"], [f"{path}:x,t=2"], [f"{path}.v=25"], [f"{path}.t"])
        other = replace(table, name=name.replace("cluster:1:a", "cluster:1:b"))
        for catalog, expected in (((table,), path), ((table, other), name)):
            args = restricted_proof.with_replay_bounds({}, bound, catalog)["replay_bounds"]
            self.assertIn(f"--table-rows={expected}=7", args)
            self.assertIn(f"--not-null={expected}.t", args)
            opts = cli.parser(native=True).parse_args(["before", "after", *args])
            actual = resolve_table_bounds(opts.rows, opts.table_rows, catalog, opts.integer_range, opts.determines,
                                          opts.max_text_bytes, opts.max_key_rows, opts.max_decimal_abs_sum, opts.not_null)
            self.assertEqual(actual, bound)

        # A quoted column named "x,y" must never turn into the two-column key (x, y).
        table = replace(table, columns=(*table.columns, Column("x,y", "Int64", True)))
        ambiguous = TableRowBounds(2, {}, key_row_bounds=(KeyRowBound(name, ("x,y",), 1),))
        proof = {"status": "VERIFIED_BOUNDED"}
        self.assertEqual(restricted_proof.with_replay_bounds(proof, ambiguous, (table,)), proof)

    def test_initial_example_is_a_group_in_both_orders_and_never_a_plan_witness(self):
        for fn in ("avg", "stddev_samp"):
            with self.subTest(fn=fn):
                pair = tuple(
                    average(side, grouped=True, kind="Int64") if fn == "avg"
                    else aggregate_stage_snapshot(fn, True, side, nullable_input=True)
                    for side in (False, True)
                )
                report = endpoint_probe.explain((pair,), BOUND)
                self.assertEqual(report["status"], "UNKNOWN")
                self.assertEqual(report["schedule_independent_projection"]["columns"], ["a.k"])
                self.assertNotIn("witness", report)
                example = report["initial_rounding_example"]
                self.assertEqual(example["scope"], "initial_group_arithmetic")
                self.assertEqual(example["function"], fn)
                self.assertEqual(example["keys"], ["k"])
                self.assertEqual(len({r["k"] for r in example["rows"]}), 1)
                values = [r["x"] for r in example["rows"]]
                first, second = example["reductions"]
                self.assertNotEqual(first["result_hex"], second["result_hex"])
                for result in (first, second):
                    self.assertCountEqual(result["values"], values)
                    x, y, z = map(float, result["values"])
                    if fn == "avg":
                        expected = ((x + y) + z) / 3
                    else:
                        mean = x + (y - x) / 2
                        expected = math.sqrt(((y - x)**2 / 2 + (z - mean)**2 * 2 / 3) / 2)
                    self.assertEqual((result["result"], result["result_hex"]), (expected, expected.hex()))

    def test_example_obeys_distinct_keys_filters_and_input_limits(self):
        before = average(False, kind="Int64")
        scan, group = before.plan.nodes
        trait, = group.aggregates
        group = replace(group, aggregates=(replace(trait, distinct=True),))
        table, = before.tables
        table = replace(table, unique_keys=(UniqueKey(("x",), False), UniqueKey(("k",), False)))
        before = replace(before, tables=(table,), plan=replace(before.plan, nodes=(scan, group)))

        def example(plan, bound=TableRowBounds(BOUND, {})):
            terms = moment_requirements(plan, include_deviation=True)
            return moment_examples.initial_rounding_example(plan, terms, bound)

        hit = example(before)
        self.assertTrue(hit["distinct"])
        for key in ("x", "k"):
            self.assertEqual(len({r[key] for r in hit["rows"]}), 3)
        self.assertIsNone(example(before, TableRowBounds(BOUND, {"A": 2})))
        self.assertIsNone(example(before, TableRowBounds(BOUND, {}, {("A", "k"): (3, 10)})))
        filtered = replace(scan, predicate=Expr("literal", result_type="Bool", value=False, nullable=False))
        self.assertIsNone(example(replace(before, plan=replace(before.plan, nodes=(filtered, group)))))
        keyed = replace(group, keys=("a.k",))
        self.assertIsNone(example(replace(before, plan=replace(before.plan, nodes=(scan, keyed)))))

    def test_strict_bound_and_conditional_mean_are_separate(self):
        pair = average(False), average(True)
        limits = TableRowBounds(BOUND, {}, integer_ranges={("A", "k"): (1, 7)})
        report = endpoint_probe.explain((pair,), limits)
        self.assertEqual((report["status"], report["row_bound"]), ("UNKNOWN", BOUND))
        self.assertNotIn("proof_method", report)
        self.assertNotIn("witness", report)
        self.assertNotIn("compact_rounding_example", report)
        proof = report["restricted_proofs"]["uniform_rows"]
        cap = (1 << 38) + 1
        self.assertEqual(proof["row_bound"], cap)
        self.assertEqual(proof["integer_ranges"], report["integer_ranges"])
        self.assertEqual(proof["proof_obligation"], "outcome_language_equality")
        for size, expected in ((cap, True), (cap + 1, False)):
            slot, = bundle.verify_endpoint_congruence((pair,), replace(limits, default=size))
            self.assertEqual(slot["proved"], expected)
        condition = report["conditional_proof"]
        self.assertEqual(condition["proof_obligation"], "outcome_language_equality")
        self.assertEqual(condition["row_bound"], BOUND)
        self.assertEqual(condition["integer_ranges"], report["integer_ranges"])
        self.assertEqual(condition["command"], "verify-avg-inputs")
        self.assertEqual(condition["results"][0]["initial_average_inputs"][0]["type"], "Int16")

    def test_group_key_limit_keeps_the_requested_table_bound(self):
        pair = average(False, grouped=True), average(True, grouped=True)
        cap = (1 << 38) + 1
        report = endpoint_probe.explain((pair,), BOUND)
        proof = report["restricted_proofs"]["key_rows"]
        self.assertEqual(proof["row_bound"], BOUND)
        self.assertEqual(proof["key_row_bounds"], [{"table": "A", "columns": ["k"], "max": cap}])
        self.assertEqual(proof["replay_bounds"], [f"--rows={BOUND}", f"--max-key-rows=A:k={cap}"])
        example = report["compact_rounding_example"]
        self.assertEqual(example["rows"], cap + 1)
        self.assertEqual(example["counts"], [[-32768, cap - 1], [-32767, 2]])
        self.assertEqual(example["keys"], ["k"])
        self.assertNotIn("witness", report)
        for size, expected in ((cap, True), (cap + 1, False)):
            bound = TableRowBounds(BOUND, {}, key_row_bounds=(KeyRowBound("A", ("k",), size),))
            slot, = bundle.verify_endpoint_congruence((pair,), bound)
            self.assertEqual(slot["proved"], expected)

    def test_mean_proposals_preserve_limits_on_values_and_keys(self):
        pair = average(False, grouped=True, kind="Int64"), average(True, grouped=True, kind="Int64")
        key = KeyRowBound("A", ("k", "x"), 10**17)
        bound = TableRowBounds(BOUND, {}, {("A", "x"): (-128, 127)}, key_row_bounds=(key,))
        report = endpoint_probe.explain((pair,), bound)
        self.assertNotIn("compact_rounding_example", report)
        proof = report["restricted_proofs"]["key_rows"]
        self.assertEqual(proof["integer_ranges"], report["integer_ranges"])
        self.assertEqual(proof["key_row_bounds"], [
            {"table": "A", "columns": ["k"], "max": (1 << 46) + 1},
            {"table": "A", "columns": ["k", "x"], "max": 10**17},
        ])

    def test_key_cap_covers_every_moment_and_includes_the_null_group(self):
        def combined(staged):
            dev = aggregate_stage_snapshot("stddev_samp", True, staged, nullable_input=True, nullable_key=True)
            avg = aggregate_stage_snapshot("avg", True, staged, nullable_input=True, nullable_key=True)
            traits = avg.plan.node_map()
            nodes = []
            for node in dev.plan.nodes:
                if isinstance(node, Aggregate):
                    mean, = traits[node.id].aggregates
                    mean = replace(mean, input="mean_state" if node.phase == "final" else mean.input,
                                   output="mean_state" if node.phase == "intermediate" else "mean")
                    node = replace(node, aggregates=(*node.aggregates, mean))
                nodes.append(node)
            return replace(dev, plan=replace(dev.plan, nodes=tuple(nodes), output=(*dev.plan.output, "mean")))

        pair = combined(False), combined(True)
        limits = TableRowBounds(BOUND, {}, integer_ranges={("A", "x"): (0, 100)})
        report = endpoint_probe.explain((pair,), limits)
        self.assertEqual(report["status"], "UNKNOWN")
        proof = report["restricted_proofs"]["key_rows"]
        self.assertEqual(proof["row_bound"], BOUND)
        self.assertEqual(proof["key_row_bounds"], [{"table": "A", "columns": ["k"], "max": 2}])
        self.assertEqual(proof["integer_ranges"], report["integer_ranges"])
        self.assertEqual(report["restricted_proofs"]["uniform_rows"]["row_bound"], 2)
        for size in (2, 3):
            restricted = replace(limits, key_row_bounds=(KeyRowBound("A", ("k",), size),))
            slot, = bundle.verify_endpoint_congruence((pair,), restricted)
            self.assertEqual(slot["proved"], size == 2)

    def test_one_unproved_slot_rejects_all_suggestions(self):
        left, right = average(False), average(True)
        changed = average(True, duplicate=True)
        for pairs in (((left, changed),), ((left, right), (left, changed)), ((left, changed), (left, right))):
            self.assertIsNone(endpoint_probe.explain(pairs, BOUND))

    def test_one_average_range_covers_both_slots_at_the_exact_threshold(self):
        pair = tuple(average(side, kind="Int64") for side in (False, True))
        rows = 10**6
        limit = (1 << 53) // (rows - 1)
        report = endpoint_probe.explain((pair, pair), rows)
        self.assertEqual(report["status"], "UNKNOWN")
        proof = report["restricted_proofs"]["integer_ranges"]
        self.assertEqual(proof["replay_bounds"], [f"--rows={rows}", f"--integer-range=A.x={-limit}..{limit}"])
        for width, expected in ((limit, True), (limit + 1, False)):
            domain = TableRowBounds(rows, {}, {("A", "x"): (-width, width)})
            checked = bundle.verify_endpoint_congruence((pair, pair), domain)
            self.assertEqual([s["proved"] for s in checked], [expected, expected])
            if expected:
                self.assertEqual(proof["results"], checked)

    def test_deviation_condition_covers_every_slot(self):
        deviation = tuple(aggregate_stage_snapshot("stddev_samp", False, side, nullable_input=True)
                          for side in (False, True))
        mean = tuple(average(side, kind="Int64") for side in (False, True))
        report = endpoint_probe.explain((mean, deviation), BOUND)
        self.assertNotIn("restricted_proofs", report)
        condition = report["conditional_proof"]
        self.assertEqual(condition["command"], "verify-moment-inputs")
        self.assertEqual([(s["result_ordinal"], s["initial_moment_inputs"][0]["function"])
                          for s in condition["results"]], [(0, "avg"), (1, "stddev_samp")])

    def test_concat_condition_cannot_hide_a_changed_delimiter(self):
        left = _native_concat(_logical_snapshot(), "é").snapshot
        right = _native_concat(_staged_top_snapshot(), "é").snapshot
        other = _native_concat(_staged_top_snapshot(), "; ").snapshot
        report = endpoint_probe.explain(((left, right),), BOUND)
        self.assertEqual(report["conditional_proof"]["command"], "verify-concat-inputs")
        self.assertIsNone(endpoint_probe.explain(((left, other),), BOUND))

    def test_decimal_accumulator_limit_rechecks_the_pair_only_in_proof_mode(self):
        for function in ("sum", "avg"):
            with self.subTest(function=function):
                self._check_decimal_accumulator_limit(function)

    def _check_decimal_accumulator_limit(self, function):
        pair = tuple(aggregate_stage_snapshot(function, False, staged, input_type="Decimal(34,0)")
                     for staged in (False, True))

        def check(rows, *flags):
            with redirect_stdout(io.StringIO()) as out, redirect_stderr(out):
                code = cli.main(["before", "after", "--rows", str(rows), "--solver", "unused", *flags],
                                native_loader=lambda path: (pair[path.name == "after"], path.name))
            return code, json.loads(out.getvalue())

        code, report = check(12)
        self.assertEqual((code, report["status"], report["row_bound"]), (2, "UNKNOWN", 12))
        proof = report["restricted_proofs"]["uniform_rows"]
        self.assertEqual((proof["status"], proof["row_bound"]), ("VERIFIED_BOUNDED", 11))
        self.assertEqual(check(10)[0], 0)
        self.assertEqual(check(11)[0], 0)
        code, explicit = check(12, "--explicit-rows")
        self.assertEqual((code, explicit["status"]), (2, "UNSUPPORTED"))
        self.assertEqual(explicit["reason"], report["construction_limit"])
        self.assertNotIn("restricted_proofs", explicit)

    def test_native_cli_rechecks_each_bound_and_keeps_archive_identity(self):
        pair = average(False), average(True)

        def load(path):
            return (pair,), {"native_capture_sha256": "a" * 64, "native_structure_sha256": [{"before": "a", "after": "b"}]}

        args = ["--solver", "unused", "--row-bounds", str(BOUND), "1000000"]
        for inputs in (["--capture", "attempt.json"], ["before", "after"]):
            with redirect_stdout(io.StringIO()) as out, redirect_stderr(out):
                status = cli.main([*inputs, *args], native_capture_loader=load,
                                  native_loader=lambda path: (pair[path.name == "after"], path.name))
            large, small = json.loads(out.getvalue())["results"]
            self.assertEqual((status, large["status"], small["status"]), (2, "UNKNOWN", "VERIFIED_BOUNDED"))
            self.assertIn("construction_limit", large)
            self.assertIn("conditional_proof", large)
            self.assertNotIn("conditional_proof", small)
            self.assertNotIn("implied_by_row_bound", small)
            key = "native_capture_sha256" if inputs[0] == "--capture" else "native_structure_sha256"
            self.assertEqual(large[key], small[key])
