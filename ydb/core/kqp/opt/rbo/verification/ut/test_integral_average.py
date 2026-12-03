"""Integer AVG preserves required carriers, empty groups and source ranges."""

import copy
import os
import unittest
from itertools import product

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import AggregateTrait, AverageStateType, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import equivalent, proven_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.types import INTEGER_TYPES, integer_bounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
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
            raw["plan"]["nodes"].insert(1, {"id": "pairs", "op": "aggregate", "input": "scan",
                                             "phase": "undefined", "keys": ["k", "v"],
                                             "distinct_all": False, "aggregates": []})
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

    def test_exact_sum_requires_headroom_for_every_partial_sum(self):
        state = AverageStateType("Double", "Uint64", False, "integral_double_v1", "Int64", 2)
        trait = AggregateTrait("v", "avg", "result", "Double", True, False, False, state)
        for numbers, expected in (((1, -3, 5), True), ((2**53, 1, -(2**53)), False)):
            values = tuple(Value("Int64", smt.FALSE, smt.int_value(n)) for n in numbers)
            encoder = Encoder(smt.Script())
            result = aggregate.integral_average_value(
                trait, "undefined", values, (smt.TRUE,) * 3, encoder.integral_integer_average)
            self.assertEqual(result.average_metadata.exact_sum, smt.bool_value(expected))
        # Equal (count, min, max) does not identify a three-member average.
        encoder = Encoder(smt.Script())

        def mean(middle):
            vals = tuple(Value("Int64", smt.FALSE, smt.int_value(n)) for n in (1, middle, 5))
            return aggregate.integral_average_value(trait, "undefined", vals, (smt.TRUE,) * 3,
                                                    encoder.integral_integer_average).value
        self.assertNotEqual(mean(2), mean(3))

    @unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3")
    def test_same_full_width_average_schedule_only(self):
        for binary64 in (False, True):
            before = parse_snapshot(snapshot("Int64", True, binary64=binary64))
            same = build_transformation_pair_problem(before, before, 8, 2000, observation_snapshot=before)
            self.assertEqual(same.proof_method, "logical_bag_congruence")
            self.assertEqual(same.semantic_mode, before.semantic_mode)
            self.assertEqual(solve(same, SOLVER, 8, 2000).status, "VERIFIED_BOUNDED")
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
