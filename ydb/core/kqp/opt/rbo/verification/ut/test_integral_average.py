"""Integer AVG preserves required carriers, empty groups and source ranges."""

import copy
import os
import subprocess
import unittest
from dataclasses import replace
from itertools import combinations, product

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, floating_replay, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Aggregate, AggregateTrait, AverageStateType, Expr, Filter, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.integral_average import group_profile
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import equivalent, proven_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.types import INTEGER_TYPES, integer_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_samples import lookup_samples
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, replay_transformation_input, solve,
)

SOLVER = yatest_common.binary_path("contrib/tools/z3/z3") if yatest_common is not None else os.environ.get("RBO_Z3")


def snapshot(source_type, nullable, grouped=False, split=False, binary64=False):
    state = {"kind": "integral_double_v1", "source_type": source_type, "sum_type": "Double",
             "count_type": "Uint64", "nullable": nullable, "exact_when_count_at_most": 2}

    def node(name, input_name, column, phase, output):
        return {"id": name, "op": "aggregate", "input": input_name, "keys": ["k"] if grouped else [],
                "phase": phase, "distinct_all": False,
                "aggregates": [{"input": column, "function": "avg", "output": output, "type": "Double",
                                "nullable": nullable or (not grouped and phase != "intermediate"),
                                "distinct": False, "unwrap": False, "state": state}]}
    nodes = [{"id": "scan", "op": "scan", "table": "T", "pushed_limit": None,
              "columns": [{"source": name, "output": name} for name in ("k", "v")]}]
    if split:
        nodes.append(node("partial", "scan", "v", "intermediate", "state"))
        nodes.append(node("result", "partial", "state", "final", "avg"))
    else:
        nodes.append(node("result", "scan", "v", "undefined", "avg"))
    result = {"format": "ydb-rbo-semantic-snapshot", "version": 1,
              "schema": {"tables": [{"name": "T", "columns": [
                  {"name": "k", "type": "Int32", "nullable": False},
                  {"name": "v", "type": source_type, "nullable": nullable}], "unique_keys": []}]},
              "plan": {"nodes": nodes, "root": "result", "output": (["k"] if grouped else []) + ["avg"], "subplans": []},
              "stage_graph": None}
    if binary64:
        result["semantic_mode"] = floating.SEMANTIC_MODE
    return result


class IntegralAverageTest(unittest.TestCase):
    def test_integer_mean_can_differ_from_its_own_group_key(self):
        x = floating_replay.REPEATED_MEAN_INPUT
        self.assertEqual(3 * x, (1 << 53) + 1)
        self.assertEqual(float(x) + x, 2 * x)
        self.assertEqual((float(x) + x) + x, 1 << 53)
        self.assertEqual(((float(x) + x) + x) / 3, x - 0.5)
        for kind in ("Int64", "Uint64"):
            base = parse_snapshot(snapshot(kind, True, grouped=True, binary64=True))
            scan, group = base.plan.nodes
            group = replace(group, keys=("v",))
            distinct = replace(group, aggregates=(replace(group.aggregates[0], distinct=True),))
            a, b = (replace(base, plan=replace(base.plan, nodes=(scan, agg), output=("v", "avg")))
                    for agg in (group, distinct))
            example = next(lookup_samples((a, b), 3))
            self.assertEqual([r["v"] for r in example.tables["T"]], [x, x, x])
            self.assertIsNone(build_transformation_pair_problem(
                a, b, 3, observation_snapshot=a, structural_only=True))
            if SOLVER:
                replayed = replay_transformation_input(a, b, 3, SOLVER, example.tables, observation_snapshot=a)
                self.assertEqual(replayed.status, "COUNTEREXAMPLE", replayed.reason)
                small = {"T": [dict(row, v=1) for row in example.tables["T"]]}
                check = replay_transformation_input(a, b, 3, SOLVER, small, observation_snapshot=a)
                self.assertNotEqual(check.status, "COUNTEREXAMPLE")

    def test_distinct_on_an_integer_pair(self):
        for kind, binary64 in product(("Int16", "Int64", "Uint64"), (False, True)):
            base = parse_snapshot(snapshot(kind, True, grouped=True, binary64=binary64))
            scan, group = base.plan.nodes
            distinct = replace(group, aggregates=(replace(group.aggregates[0], distinct=True),))
            other = replace(base, plan=replace(base.plan, nodes=(scan, distinct)))
            capped = resolve_table_bounds(10**18, [], base.tables, key_row_bounds=["T:k=2"])
            for bound in (2, capped, 3):
                with self.subTest(kind=kind, binary64=binary64, bound=bound):
                    for a, b in ((base, other), (other, base)):
                        proof = build_transformation_pair_problem(
                            a, b, bound, observation_snapshot=a, structural_only=True)
                        self.assertEqual(proof is not None and proof.unconditional_certificate,
                                         binary64 and bound != 3)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_integer_distinct_loss_needs_three_contributions(self):
        from .test_logical_congruence import split_distinct_pair
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.solver import replay_input

        original, split = split_distinct_pair(False, distinct="avg")
        scan, group = original.plan.nodes
        mean, companion = group.aggregates
        changed = replace(group, aggregates=(replace(mean, distinct=False), companion))
        faulty = replace(original, plan=replace(original.plan, nodes=(scan, changed)))

        def problem(rows):
            return build_transformation_pair_problem(
                faulty, split, rows, observation_snapshot=original, explicit_rows=True)

        # With one or two contributions removing DISTINCT preserves
        # the mean, even when both arguments are the same integer.
        self.assertIsNone(build_transformation_pair_problem(
            faulty, split, 10**18, observation_snapshot=original, structural_only=True))
        verdict = solve(problem(3), SOLVER, 3, 10000)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE", verdict.reason)
        self.assertEqual(sorted(row["x"] for row in verdict.witness["t"]), [1, 1, 4])
        self.assertEqual(verdict.witness_method, "binary64_ground_replay")
        check = replay_input(problem(3), SOLVER, verdict.witness, timeout_ms=10000)
        self.assertEqual(check.status, "COUNTEREXAMPLE", check.reason)

        # A fixed database outside the compact model cannot borrow
        # the small trial or bypass its own proper-subtotal check.
        rounded = [{"x": n, "k": None, "v": None} for n in (1, 1, 1 << 53)]
        blocked = replay_input(problem(3), SOLVER, {"t": rounded}, timeout_ms=10000)
        self.assertEqual(blocked.status, "UNKNOWN")
        self.assertIsNone(blocked.witness)

        # Neither side now has a DISTINCT flag. The deduplication
        # feeding a partial AVG must also trigger a three-row sample.
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli
        plans = {"before": faulty, "after": split, "anchor": original}
        args = ["before", "after", "--observation", "anchor", "--diagnostic-transformation-pair",
                "--rows", str(10**18), "--timeout-ms", "12000", "--solver", str(SOLVER)]
        _, report = cli.run(args, native_loader=lambda path: (plans[path.name], path.name))
        self.assertEqual(report["status"], "COUNTEREXAMPLE", report)
        self.assertEqual(report["witness_row_bound"], 3)
        self.assertEqual(report["row_bound"], 10**18)
        _, limited = cli.run([*args, "--table-rows", "t=2"], native_loader=lambda path: (plans[path.name], path.name))
        self.assertNotEqual(limited["status"], "COUNTEREXAMPLE")
        self.assertNotIn("witness", limited)

    def test_equal_average_inputs_can_round_differently_at_five_rows(self):
        x = (1 << 54) // 5 + 3
        for value in (x, -x, x - 1, 0):
            profile = group_profile("Int64", [(value, 4), (None, 1), (value, 1)], compare_reductions=True)
            a = float(value)
            sums = [((a + a) + (a + a)) + a, ((a + a) + a) + (a + a)]
            actual = profile["reductions"]["examples"]
            self.assertEqual([e["rounded_sum"] for e in actual], sums)
            self.assertEqual([e["mean_hex"] for e in actual], [(s / 5).hex() for s in sums])
            self.assertEqual(profile["admitted"], abs(value) != x)
            self.assertEqual(profile["reductions"]["different_means"], abs(value) == x)
        self.assertTrue(group_profile("Int64", [(x, 4)])["admitted"])

    def test_group_profile_uses_converted_values_zeros_and_nonnull_counts(self):
        scale = 2**54
        for rows, expected in (
                ([(None, 2**70), (0, 2**64 - 1)], True),
                ([(None, 2**70), (0, 2**64)], False),
                ([(0, 10**18), (1, 1), (scale, 1)], True),
                ([(0, 10**18), (1, 1), (3, 1), (scale, 1)], True),
                ([(0, 10**18), (1, 1), (2, 1), (scale, 1)], False),
                ([(scale + 1, 10**8), (scale - 1, 10**8)], True),
                ([(1, 1), (scale, 1), (-scale, 1)], False)):
            with self.subTest(rows=rows):
                self.assertEqual(group_profile("Int64", rows)["admitted"], expected)
        self.assertEqual(group_profile("Int64", [(1, 1), (3, 1), (scale, 1)])["method"], "stable_subbag_sums")
        edge = group_profile("Int16", [(-32768, 2**38), (-32767, 2)], compare_reductions=True)
        self.assertFalse(edge["admitted"])
        self.assertEqual({e["mean_hex"] for e in edge["reductions"]["examples"]},
                         {"-0x1.ffffffffffffep+14", "-0x1.0000000000000p+15"})
        for rows in (([2**63, 1],), ([-2**63 - 1, 0],), ([None, -1],), ([True, 1],), ([1, 1.5],)):
            with self.assertRaises(ValueError):
                group_profile("Int64", rows)

    def test_average_input_premise_requires_matching_group_argument_and_bag(self):
        base = snapshot("Int64", True, grouped=True, binary64=True)
        base["schema"]["tables"][0]["columns"].append({"name": "other", "type": "Int64", "nullable": True})
        base["plan"]["nodes"][0]["columns"].append({"source": "other", "output": "other"})
        changed_arg, changed_bag = (copy.deepcopy(base) for _ in range(2))
        changed_arg["plan"]["nodes"][-1]["aggregates"][0]["input"] = "other"
        changed_bag["plan"]["nodes"].insert(1, {"id": "keep", "op": "filter", "input": "scan",
                                                "predicate": {"kind": "literal", "type": "Bool", "value": False}})
        changed_bag["plan"]["nodes"][-1]["input"] = "keep"
        left = ValidatedPlan(parse_snapshot(base))
        for raw, condition, expected in ((base, False, None), (base, True, "bag"),
                                         (changed_arg, True, None), (changed_bag, True, None)):
            right = ValidatedPlan(parse_snapshot(raw))
            self.assertEqual(proven_observation(left.snapshot, right.snapshot, before_evaluation=True,
                                                schemas=(left.schemas, right.schemas), row_bound=10**18,
                                                preserve_scan_order=False, exact_avg_inputs=condition), expected)

    def test_final_division_can_mask_different_partial_sums(self):
        bag = [(-8, 1), (5, 1), (2**53, 1)]
        for zeros, fixed, subsets in ((0, True, True), (1, False, False), (3, True, False),
                                      (999998, True, False), (10**18 - 3, False, False)):
            rows = bag + [(0, zeros), (None, 42)]
            with self.subTest(zeros=zeros):
                self.assertEqual(group_profile("Int64", rows)["admitted"], fixed)
                self.assertEqual(group_profile("Int64", rows, subbag_row_limit=10**18)["admitted"], subsets)
                checked = group_profile("Int64", rows, check_subbags=True)
                self.assertEqual((checked["admitted"], checked["subbags_stable"]), (fixed, subsets))
        self.assertTrue(group_profile("Int64", bag + [(0, 1)], subbag_row_limit=3)["admitted"])
        for signs in (1, -1):
            rows = [(signs * val, n) for val, n in bag] + [(0, 999998)]
            fixed = group_profile("Int64", rows, compare_reductions=True)
            extrema = fixed["attainable_extrema"]
            low, high = sorted(signs * (2**53 - offset) for offset in (3, 4))
            self.assertEqual((extrema["min_sum"], extrema["max_sum"]), (low, high))
            self.assertEqual(extrema["min_mean_hex"], extrema["max_mean_hex"])
            self.assertEqual(extrema["max_mean_hex"], (float(high) / 1000001).hex())
        # A later large addend can erase an earlier difference, even when
        # cancelling the two other large values makes it observable in a subset.
        hides_subgroup = [(v, 1) for v in (1, 2**54, -2**54, 2**62)]
        self.assertTrue(group_profile("Int64", hides_subgroup)["admitted"])
        self.assertFalse(group_profile("Int64", hides_subgroup, subbag_row_limit=4)["admitted"])
        # Eleven copies fit the split budget when equal leaves share a state.
        self.assertTrue(group_profile("Int64", [(2**52 + 1, 11)])["admitted"])
        self.assertFalse(group_profile("Int64", [(2**52 + 1, 11)], subbag_row_limit=11)["admitted"])

    def test_sparse_average_needs_all_values_and_their_group_multiplicities(self):
        source = parse_snapshot(snapshot("Int64", False, binary64=True))
        scan, avg = source.plan.nodes
        val = Expr("column", column="v")
        for choices, keys, expected in (((0, 1, 2**54), ("v",), "bag"),
                                        ((0, 1, 3, 2**54), ("v",), "bag"),
                                        ((0, 1, 2, 2**54), ("v",), None),
                                        ((0, 1, 2**54), ("v", "k"), None)):
            predicate = Expr("or", tuple(Expr("eq", (val, Expr("literal", result_type="Int64", nullable=False, value=n)))
                                         for n in choices))
            keep = Filter("selected", scan.id, predicate)
            distinct = Aggregate("distinct_rows", keep.id, keys, (), "undefined", False)
            plan = replace(source, plan=replace(source.plan, nodes=(scan, keep, distinct, replace(avg, input=distinct.id))))
            schema = ValidatedPlan(plan).schemas
            with self.subTest(choices=choices, keys=keys):
                self.assertEqual(proven_observation(plan, plan, before_evaluation=True, schemas=(schema, schema),
                                                    row_bound=10**18, preserve_scan_order=False), expected)

    def test_scaled_integer_arithmetic_preserves_avg_through_the_last_rounding(self):
        scale = 1 << 40
        last = (1 << 30) + 1
        for offset, expected in ((scale, "bag"), (-scale, "bag"), (1, None)):
            raw = snapshot("Int64", False)
            scan, group = raw["plan"]["nodes"]
            val = {"kind": "column", "column": "v"}

            def literal(n):
                return {"kind": "literal", "type": "Int64", "value": n}

            mul = {"kind": "mul", "left": val, "right": literal(scale), "type": "Int64", "nullable": False}
            expr = {"kind": "add", "left": mul, "right": literal(offset), "type": "Int64", "nullable": False}
            raw["plan"]["nodes"].insert(1, {"id": "scaled", "op": "project", "ordered": True, "input": scan["id"],
                                            "columns": [{"output": "x", "expression": expr}]})
            group["input"] = "scaled"
            group["aggregates"][0]["input"] = "x"
            plan = ValidatedPlan(parse_snapshot(raw))
            for n, result in ((last, expected), (last + 1, None)):
                self.assertEqual(proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True, row_bound=n,
                                                    schemas=(plan.schemas, plan.schemas), preserve_scan_order=False), result)

        # k copies of Int16 minimum have an exact sum. At k+2 rows,
        # two final -1 values can be added together or separately.
        k = 1 << 38
        prefix = float(k * -(1 << 15))
        self.assertNotEqual(((prefix - 1) - 1) / (k + 2), (prefix - 2) / (k + 2))

    def test_average_of_stored_byte_size_respects_the_exact_binary64_boundary(self):
        for storage, limit in ((None, 2**21), ("row", 2**29), ("column", 2**22)):
            raw = snapshot("Uint32", False)
            raw["schema"]["tables"][0]["columns"][1]["type"] = "Utf8"
            scan, group = raw["plan"]["nodes"]
            if storage is not None:
                scan["storage"] = storage
            size = {"kind": "text_call", "name": "Size", "args": [{"kind": "column", "column": "v"}],
                    "type": "Uint32", "nullable": False}
            raw["plan"]["nodes"].insert(1, {"id": "size", "op": "project", "ordered": True,
                                            "input": "scan", "columns": [{"output": "length", "expression": size}]})
            group["input"] = "size"
            group["aggregates"][0]["input"] = "length"
            plan = ValidatedPlan(parse_snapshot(raw))
            for bound, expected in ((limit + 1, "bag"), (limit + 2, None)):
                proof = proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True, row_bound=bound,
                                           schemas=(plan.schemas, plan.schemas), preserve_scan_order=False)
                self.assertEqual(proof, expected)

    def test_filtered_storage_domain_bounds_avg_on_both_sides_of_zero(self):
        plan = ValidatedPlan(parse_snapshot(snapshot("Int64", True)))
        for low, high in ((1, 100), (-100, 1), (-100, -1)):
            for n, expected in (((1 << 53) // 100 + 1, "bag"), ((1 << 53) // 100 + 2, None)):
                bound = resolve_table_bounds(n, [], plan.snapshot.tables, [f"T.v={low}..{high}"])
                proof = proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True, row_bound=bound,
                                           schemas=(plan.schemas, plan.schemas), preserve_scan_order=False)
                self.assertEqual(proof, expected)

    def test_partial_sums_respect_value_multiplicity_within_each_group(self):
        for nullable, grouped in product((False, True), repeat=2):
            raw = snapshot("Int64", nullable, grouped)
            for keys, radius, expected in ((["v"], 134217727, "bag"), (["v"], 134217728, None),
                                           (["k"], 134217727, "bag" if grouped else None),
                                           (["k", "v"], 134217727, "bag" if grouped else None)):
                with self.subTest(nullable=nullable, grouped=grouped, keys=keys, radius=radius):
                    raw["schema"]["tables"][0]["unique_keys"] = [{"columns": keys, "nulls_distinct": True}]
                    plan = ValidatedPlan(parse_snapshot(raw))
                    bound = resolve_table_bounds(10**18, [], plan.snapshot.tables, [f"T.v={-radius}..{radius}"])
                    self.assertEqual(proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True,
                                                        row_bound=bound, schemas=(plan.schemas, plan.schemas),
                                                        preserve_scan_order=False), expected)

    def test_average_after_distinct_respects_number_of_secondary_key_values(self):
        for secondary_maximum, expected in ((2, "bag"), (3, None)):
            raw = snapshot("Int64", True)
            raw["plan"]["nodes"].insert(1, {
                "id": "pairs", "op": "aggregate", "input": "scan", "phase": "undefined",
                "keys": ["k", "v"], "distinct_all": False, "aggregates": [],
            })
            raw["plan"]["nodes"][-1]["input"] = "pairs"
            plan = ValidatedPlan(parse_snapshot(raw))
            bound = resolve_table_bounds(10**18, [], plan.snapshot.tables,
                                         ["T.v=-90000000..90000000", f"T.k=1..{secondary_maximum}"])
            self.assertEqual(proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True, row_bound=bound,
                                                schemas=(plan.schemas, plan.schemas), preserve_scan_order=False), expected)

    def test_all_integer_types_and_nullabilities_parse_with_exact_phase_types(self):
        for source_type, nullable, grouped, split in product(INTEGER_TYPES, (False, True), (False, True), (False, True)):
            parse_snapshot(snapshot(source_type, nullable, grouped, split))

    def test_required_empty_intermediate_count_still_finalizes_to_null(self):
        for source_type in INTEGER_TYPES:
            state = AverageStateType("Double", "Uint64", False, "integral_double_v1", source_type, 2)
            partial_trait = AggregateTrait("v", "avg", "state", "Double", False, False, False, state)
            final_trait = AggregateTrait("state", "avg", "result", "Double", True, False, False, state)
            encoder = Encoder(smt.Script())
            partial = aggregate.integral_average_value(partial_trait, "intermediate", (), (), encoder.integral_integer_average)
            self.assertEqual(partial.is_null, smt.FALSE)
            final = aggregate.integral_average_value(final_trait, "final", (partial,), (smt.TRUE,), encoder.integral_integer_average)
            self.assertEqual(final.is_null, smt.TRUE)
            self.assertEqual(final.average_metadata.count, smt.ZERO)

    def test_extrema_use_full_source_range_including_high_uint64(self):
        for source_type in INTEGER_TYPES:
            bounds = integer_bounds(source_type)
            state = AverageStateType("Double", "Uint64", False, "integral_double_v1", source_type, 2)
            trait = AggregateTrait("v", "avg", "state", "Double", False, False, False, state)
            for value in (bounds[0], bounds[1] - 1):
                actual = aggregate.integral_average_value(
                    trait, "intermediate", (Value(source_type, smt.FALSE, smt.int_value(value)),),
                    (smt.TRUE,), Encoder(smt.Script()).integral_integer_average)
                self.assertEqual(actual.average_metadata.minimum, smt.int_value(value))
                self.assertEqual(actual.average_metadata.maximum, smt.int_value(value))

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_logical_and_split_average_agree_for_all_integer_contracts(self):
        for source_type, nullable, grouped in product(INTEGER_TYPES, (False, True), (False, True)):
            with self.subTest(type=source_type, nullable=nullable, grouped=grouped):
                before = parse_snapshot(snapshot(source_type, nullable, grouped))
                after = parse_snapshot(snapshot(source_type, nullable, grouped, True))
                problem = build_logical_kernel_problem_for_tests(before, after, 2, 2000)
                self.assertEqual(solve(problem, SOLVER, 2, 2000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_multirow_integral_avg_exact_sum_and_rounding_boundary(self):
        for source_type, expected in (("Int8", "VERIFIED_BOUNDED"), ("Uint32", "VERIFIED_BOUNDED"), ("Uint64", "UNKNOWN")):
            before = parse_snapshot(snapshot(source_type, True))
            after = parse_snapshot(snapshot(source_type, True, split=True))
            problem = build_logical_kernel_problem_for_tests(before, after, 4, 3000)
            verdict = solve(problem, SOLVER, 4, 3000)
            self.assertEqual(verdict.status, expected)
            if expected == "UNKNOWN":
                self.assertIn("model-domain exclusion is reachable", verdict.reason)
                self.assertIn("integral AVG may round differently", verdict.reason)

    def test_average_requires_headroom_for_every_proper_sum(self):
        state = AverageStateType("Double", "Uint64", False, "integral_double_v1", "Int64", 2)
        trait = AggregateTrait("v", "avg", "result", "Double", True, False, False, state)
        limit = 1 << 53
        for numbers, expected in (
            ((1, -3, 5), True),
            ((limit - 1, 1, 1), True),
            ((1 - limit, -1, -1), True),
            ((limit, -1, -1), True),
            ((limit, 1, -limit), False),
            ((-limit, -1, limit), False),
        ):
            values = tuple(Value("Int64", smt.FALSE, smt.int_value(n)) for n in numbers)
            encoder = Encoder(smt.Script())
            result = aggregate.integral_average_value(
                trait, "undefined", values, (smt.TRUE,) * 3, encoder.integral_integer_average)
            self.assertEqual(result.average_metadata.exact_proper_sums, smt.bool_value(expected), numbers)
        # Equal (count, min, max) does not identify a three-member average.
        encoder = Encoder(smt.Script())

        def mean(middle):
            vals = tuple(Value("Int64", smt.FALSE, smt.int_value(n)) for n in (1, middle, 5))
            return aggregate.integral_average_value(trait, "undefined", vals, (smt.TRUE,) * 3,
                                                    encoder.integral_integer_average).value
        self.assertNotEqual(mean(2), mean(3))

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_proper_sum_certificate_matches_every_subset_after_routing(self):
        # A separate oracle enumerates every nonempty proper subset of
        # four optional members. The row encoder uses only five summaries.
        script = smt.Script(10000)
        encoder = Encoder(script)
        state = AverageStateType("Double", "Uint64", True, "integral_double_v1", "Int64", 2)
        trait = AggregateTrait("v", "avg", "result", "Double", True, False, False, state)
        slots = range(4)
        numbers = tuple(script.fresh_constant("input", smt.INT) for _ in slots)
        for value in numbers:
            script.assert_global(smt.and_(smt.not_(smt.lt(value, smt.int_value(-(1 << 63)))),
                                          smt.lt(value, smt.int_value(1 << 63))))
        values = tuple(Value("Int64", smt.FALSE, x) for x in numbers)
        active = tuple(script.fresh_constant("active", smt.BOOL) for _ in slots)
        routes = tuple(script.fresh_constant("task", smt.BOOL) for _ in slots)

        def reduce(phase, inputs, guards):
            return aggregate.integral_average_value(trait, phase, inputs, guards, encoder.integral_integer_average)

        direct = reduce("undefined", values, active)
        partials = tuple(reduce("intermediate", values, tuple(
            smt.and_(a, r if task else smt.not_(r)) for a, r in zip(active, routes)
        )) for task in (False, True))
        final = reduce("final", partials, tuple(smt.not_(p.is_null) for p in partials))

        bad = []
        for size in range(1, len(slots)):
            for subset in combinations(slots, size):
                subtotal = smt.add(*(numbers[i] for i in subset))
                bad.append(smt.and_(
                    *(active[i] for i in subset),
                    smt.or_(*(active[i] for i in slots if i not in subset)),
                    smt.or_(smt.lt(subtotal, smt.int_value(-(1 << 53))), smt.lt(smt.int_value(1 << 53), subtotal)),
                ))
        expected = smt.not_(smt.or_(*bad))
        script.assert_obligation(smt.or_(*(
            smt.not_(smt.eq(result.average_metadata.exact_proper_sums, expected)) for result in (direct, final)
        )))
        answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                capture_output=True, check=True, timeout=15)
        self.assertEqual(answer.stdout.strip(), "unsat")

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_root_rounding_in_split_average_keeps_the_exact_limit(self):
        half = 1 << 52
        # With one more unit, [half+1, half, 1] permits two distinct means.
        upper = float(half + 1)
        self.assertNotEqual(((upper + half) + 1) / 3, (upper + (half + 1)) / 3)
        for binary64, kind in product((False, True), ("Int64", "Uint64")):
            before, after = (parse_snapshot(snapshot(kind, True, split=split, binary64=binary64))
                             for split in (False, True))
            for high, expected in ((half, "VERIFIED_BOUNDED"), (half + 1, "UNKNOWN")):
                with self.subTest(binary64=binary64, kind=kind, high=high):
                    bound = resolve_table_bounds(3, [], before.tables, [f"T.v=1..{high}"])
                    problem = build_transformation_pair_problem(
                        before, after, bound, 5000, observation_snapshot=before, explicit_rows=True)
                    self.assertIsNone(problem.proof_method)
                    verdict = solve(problem, SOLVER, bound, 5000)
                    self.assertEqual(verdict.status, expected, verdict.to_json())
                    if expected == "UNKNOWN":
                        self.assertIn("integral AVG may round differently", verdict.reason)

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_same_full_width_average_schedule_only(self):
        for binary64 in (False, True):
            before = parse_snapshot(snapshot("Int64", True, binary64=binary64))
            same = build_transformation_pair_problem(before, before, 8, 2000, observation_snapshot=before)
            self.assertEqual(same.proof_method, "logical_bag_congruence")
            self.assertEqual(same.semantic_mode, before.semantic_mode)
            result = solve(same, SOLVER, 8, 2000)
            self.assertEqual(result.status, "VERIFIED_BOUNDED")
            self.assertIsNone(result.semantic_mode)
            self.assertNotIn("semantic_mode", result.to_json())
            self.assertEqual(result.input_semantic_mode, before.semantic_mode)
            if binary64:
                # The same scan can support more than one mean. Matching
                # visits establishes only equality of the possible outcomes.
                self.assertEqual(result.to_json()["proof_obligation"], "outcome_language_equality")
                self.assertEqual(same.formula_metadata()["input_semantic_mode"], before.semantic_mode)
                self.assertIn("outcome language equality", same.formula())
                independent = build_transformation_pair_problem(
                    before, before, 3, 2000, observation_snapshot=before, explicit_rows=True)
                audit = solve(independent, SOLVER, 3, 2000)
                self.assertEqual(audit.status, "UNKNOWN")
                self.assertEqual(audit.semantic_mode, before.semantic_mode)
                self.assertNotIn("proof_obligation", audit.to_json())
            split = parse_snapshot(snapshot("Int64", True, split=True, binary64=binary64))
            reassociated = build_transformation_pair_problem(before, split, 3, 2000, observation_snapshot=before)
            self.assertEqual(solve(reassociated, SOLVER, 3, 2000).status, "UNKNOWN")

    def test_binary64_schedule_certificate_distinguishes_average_arguments(self):
        spec = snapshot("Int32", False, binary64=True)
        before = parse_snapshot(spec)
        spec["plan"]["nodes"][-1]["aggregates"][0]["input"] = "k"
        after = parse_snapshot(spec)
        self.assertFalse(equivalent(before, after, before_evaluation=True))

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_omitted_scalar_row_is_an_abstract_mismatch_candidate(self):
        before = snapshot("Uint64", False)
        changed = copy.deepcopy(before)
        changed["plan"]["nodes"].append({
            "id": "omit", "op": "filter", "input": "result",
            "predicate": {"kind": "literal", "type": "Bool", "value": False}})
        changed["plan"]["root"] = "omit"
        problem = build_logical_kernel_problem_for_tests(parse_snapshot(before), parse_snapshot(changed), 2, 2000)
        verdict = solve(problem, SOLVER, 2, 2000)
        self.assertEqual(verdict.status, "UNKNOWN")
        self.assertIn("abstract integral AVG carrier admits a possible mismatch", verdict.reason)

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_binary64_mode_uses_the_source_integer_conversion(self):
        for source_type, nullable, grouped in product(("Int8", "Uint64"), (False, True), (False, True)):
            with self.subTest(type=source_type, nullable=nullable, grouped=grouped):
                before = parse_snapshot(snapshot(source_type, nullable, grouped, binary64=True))
                after = parse_snapshot(snapshot(source_type, nullable, grouped, split=True, binary64=True))
                problem = build_logical_kernel_problem_for_tests(before, after, 2, 2000)
                self.assertEqual(solve(problem, SOLVER, 2, 2000).status, "VERIFIED_BOUNDED")
                self.assertIn("from_" + source_type, problem.formula())
