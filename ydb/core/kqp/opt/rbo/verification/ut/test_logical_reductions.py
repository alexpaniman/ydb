"""Explicit models for shared-order SOME and logical AVG(DISTINCT)."""
from itertools import permutations, product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, endpoint_probe, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Plan, Project, Projection, Scan,
    ScanColumn, Snapshot, SnapshotError, Table, UniqueKey, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_logical_kernel_problem_for_tests, query_solver
from .test_key_only_aggregate import _snapshot
from .test_verify import SOLVER


def reduction(name, *, repeated=False, distinct=False, kind="Int64"):
    decimal = name == "avg"
    if decimal:
        kind = "Decimal(7,2)"
    raw = _snapshot(type_name=kind)
    if kind == "Double":
        raw["semantic_mode"] = BINARY64_SEMANTIC_MODE
    lane = dict(input="a.k", output="v", function=name, type=kind,
                nullable=True, distinct=distinct, unwrap=False)
    if decimal:
        lane["state"] = dict(sum_type="Decimal(35,2)", count_type="Uint64", nullable=True)
    lanes = [lane, dict(lane, output="w")] if repeated else [lane]
    raw["plan"]["nodes"][-1].update(keys=[], aggregates=lanes)
    raw["plan"].update(output=[a["output"] for a in lanes])
    return raw


def picked(*, unique=True, nullable=False, pruned=False, swapped=False):
    dtype = "Tuple<Int32?,Int32?>"
    fields = (Column("id", "Int32", nullable), Column("a", "Int32", True), Column("b", "Int32", True))
    table = Table("T", fields, (UniqueKey(("id",), True),) if unique else ())
    scan = Scan("read", "T", tuple(ScanColumn(c.name, c.name) for c in fields), None, None)
    a, b = (Expr("column", column=c) for c in ("a", "b"))
    value = Expr("product", (b, a) if swapped else (a, b), result_type=dtype, nullable=False)
    projects = (Projection("id", Expr("column", column="id")), Projection("packed", value))
    args = Project("args", scan.id, projects if pruned else (*projects, Projection("a", a)), False)
    first = AggregateTrait("packed", "some", "pair", dtype, False, False, False)
    second = AggregateTrait("a", "some", "other", "Int32", True, False, False)
    group = Aggregate("g", args.id, ("id",), (first,) if pruned else (first, second), "undefined", False)
    return Snapshot((table,), Plan((scan, args, group), group.id, ("id", "pair"), ()), unordered_result=True)


class LogicalReductionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_pruning_a_some_lane_checks_the_entire_group_cardinality(self):
        for unique, nullable in ((True, False), (False, False), (True, True)):
            before = picked(unique=unique, nullable=nullable)
            for swapped in (False, True):
                after = picked(unique=unique, nullable=nullable, pruned=True, swapped=swapped)
                proof = verify.build_transformation_pair_problem(
                    before, after, 10**18, observation_snapshot=before, structural_only=True)
                # A NULL-distinct unique index may still have many NULL
                # rows in a single group. Require the singleton argument.
                self.assertEqual(proof is not None, unique and not nullable and not swapped)
                problem = verify.build_transformation_pair_problem(
                    before, after, 2, 5000, observation_snapshot=before, explicit_rows=True)
                self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status,
                                 "COUNTEREXAMPLE" if swapped else "VERIFIED_BOUNDED")

    def test_some_preserves_selected_payload_in_visit_order(self):
        for kind, a, b in (("Bool", smt.FALSE, smt.TRUE), ("Utf8", smt.ZERO, smt.ONE),
                           ("Double", smt.int_value(1 << 63), smt.int_value(0x7FF800000000003F)),
                           ("Decimal(7,2)", smt.int_value(-70), smt.int_value(288))):
            with self.subTest(kind=kind):
                trait = AggregateTrait("x", "some", "y", kind, True, False, False)
                values = (Value(kind, smt.FALSE, a, max_text_bytes=13 if kind == "Utf8" else None),
                          Value(kind, smt.FALSE, b, max_text_bytes=29 if kind == "Utf8" else None))
                for ranks, expected in ((None, a), ((smt.ONE, smt.ZERO), b)):
                    result = aggregate.some(trait, values, (smt.TRUE, smt.TRUE), ranks)
                    self.assertEqual((result.is_null, result.value), (smt.FALSE, expected))
                    if kind == "Utf8":
                        self.assertEqual(result.max_text_bytes, 29)
                self.assertEqual(aggregate.some(trait, values, (smt.FALSE, smt.TRUE), None).value, b)
                self.assertEqual(aggregate.some(trait, values, (smt.FALSE, smt.FALSE), None).is_null, smt.TRUE)
                self.assertEqual(aggregate.some(trait, (), (), None).is_null, smt.TRUE)

    def test_some_double_requires_logical_binary64_and_exact_type(self):
        raw = reduction("some", kind="Double")
        parse_snapshot(raw)
        del raw["semantic_mode"]
        with self.assertRaises(SnapshotError):
            parse_snapshot(raw)
        raw = reduction("some", kind="Utf8")
        raw["plan"]["nodes"][-1]["aggregates"][0]["type"] = "String"
        with self.assertRaises(SnapshotError):
            parse_snapshot(raw)

    def test_partial_or_distinct_some_rejected(self):
        for change in (dict(phase="intermediate"), dict(phase="final")):
            raw = reduction("some")
            raw["plan"]["nodes"][-1].update(change)
            with self.assertRaises(SnapshotError):
                parse_snapshot(raw)
        with self.assertRaises(SnapshotError):
            parse_snapshot(reduction("some", distinct=True))

    def solve(self, left, right, bound):
        p = build_logical_kernel_problem_for_tests(parse_snapshot(left), parse_snapshot(right), bound)
        return query_solver(p, SOLVER, timeout_ms=10000).status

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_some_choices_include_both_extrema_and_ignore_null(self):
        for kind in ("Int64", "Bool", "String", "Utf8", "Date", "Interval", "Decimal(7,2)"):
            for bound, expected in ((0, "unsat"), (1, "unsat"), (2, "sat")):
                for fn in ("min", "max"):
                    with self.subTest(bound=bound, comparison=fn, kind=kind):
                        self.assertEqual(self.solve(reduction("some", kind=kind), reduction(fn, kind=kind), bound), expected)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_two_some_lanes_share_order(self):
        left = reduction("some", repeated=True)
        right = reduction("some")
        right["plan"]["nodes"].append(dict(id="copy", op="project", input="aggregate", ordered=False,
                                           columns=[dict(output=name, expression=dict(kind="column", column="v")) for name in ("v", "w")]))
        right["plan"].update(root="copy", output=["v", "w"])
        self.assertEqual(self.solve(left, right, 2), "unsat")

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_integer_companions_do_not_change_some_choices(self):
        def mixed(companion, *, repeated=False):
            raw = reduction("some", repeated=repeated)
            group = raw["plan"]["nodes"][-1]
            lane = dict(group["aggregates"][0], function=companion, output="m")
            if companion == "count":
                lane.update(type="Uint64", nullable=False)
            group["aggregates"].append(lane)
            raw["plan"]["output"].append("m")
            return raw

        for companion in ("count", "sum", "min", "max"):
            left, right = mixed(companion, repeated=True), mixed(companion)
            right["plan"]["nodes"].append(dict(id="copy", op="project", input="aggregate", ordered=False,
                                               columns=[dict(output=name, expression=dict(kind="column", column=source))
                                                        for name, source in (("v", "v"), ("w", "v"), ("m", "m"))]))
            right["plan"].update(root="copy", output=["v", "w", "m"])
            self.assertEqual(self.solve(left, right, 2), "unsat")
            left["plan"]["nodes"][-1]["aggregates"][1]["function"] = "min"
            self.assertEqual(self.solve(left, right, 2), "sat")
        raw = mixed("count")
        raw["plan"]["nodes"][-1]["aggregates"][-1]["distinct"] = True
        with self.assertRaises(SnapshotError):
            parse_snapshot(raw)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_average_distinct_needs_three_rows_to_change_finite_average(self):
        left, right = reduction("avg"), reduction("avg", distinct=True)
        self.assertEqual(self.solve(left, right, 2), "unsat")
        self.assertEqual(self.solve(left, right, 3), "sat")


def split_some(*, nullable=True, repeat=False, swap=False, parallel=False, kind="Int64"):
    a = reduction("some", repeated=True, kind=kind)
    b = _snapshot(staged=True, type_name=kind)
    for raw in (a, b):
        raw["schema"]["tables"][0]["columns"][0]["nullable"] = nullable
    lanes = a["plan"]["nodes"][-1]["aggregates"]
    if not repeat:
        lanes[1]["input"] = "a.x"
        lanes[1]["type"] = "Int64"
    partial, final = b["plan"]["nodes"][1:]
    partial.update(keys=[], aggregates=[dict(t, output=t["output"] + "1", nullable=nullable and t["input"] == "a.k")
                                        for t in lanes])
    final.update(keys=[], aggregates=[dict(t, input=s["output"] + "1")
                                      for t, s in zip(lanes, lanes[::-1] if swap else lanes)])
    b["plan"]["output"] = a["plan"]["output"]
    b["stage_graph"]["edges"][0] = dict(id="e", producer="source", consumer="root", producer_output=0,
                                        consumer_input=0, occurrence=0, kind="union_all", parallel=parallel)
    return parse_snapshot(a), parse_snapshot(b)


def grouped_some(*, threshold=0, companion="count", shuffle="a.x", argument="a.k", kind="Double"):
    def source(staged):
        raw = _snapshot(staged=staged, type_name=kind)
        if kind == "Double":
            raw["semantic_mode"] = BINARY64_SEMANTIC_MODE
        nodes = raw["plan"]["nodes"]
        raw["plan"]["output"] = ["a.x", "v", "n"]
        predicate = dict(kind="gt", left=dict(kind="column", column="a.x"),
                         right=dict(kind="literal", type="Int64" if staged else "Int32", value=threshold if staged else 0))
        some = dict(input="a.k", output="v", function="some", type=kind, nullable=True, distinct=False, unwrap=False)
        extra = dict(input=argument if staged else "a.k", output="n", function=companion,
                     type="Uint64" if companion == "count" else "Int64", nullable=companion != "count",
                     distinct=False, unwrap=False)
        if staged:
            scan, partial, final = nodes
            scan["predicate"] = predicate
            partial.update(keys=["a.x"], aggregates=[dict(some, output="p"), dict(extra, output="q")])
            final.update(keys=["a.x"], aggregates=[dict(some, input="p"),
                                                   dict(extra, input="q", function="sum" if companion == "count" else companion)])
            raw["stage_graph"]["edges"][0].update(keys=[shuffle], hash_function="HashV2")
        else:
            nodes[-1].update(input="filtered", keys=["a.x"], aggregates=[some, extra])
            nodes.insert(1, dict(id="filtered", op="filter", input="a", predicate=predicate))
        return parse_snapshot(raw)

    return source(False), source(True)


class PhysicalSomeTest(unittest.TestCase):
    def test_grouped_some_requires_a_hash_of_group_keys(self):
        with self.assertRaisesRegex(SnapshotError, "single routed scan"):
            grouped_some(shuffle="p")
        for options in ({}, {"kind": "Int64", "companion": "min"}):
            before, after = grouped_some(**options)
            check = verify.build_problem(before, after, 10**18, 5000, use_physical_congruence=True)
            self.assertEqual(check.proof_method, "physical_plan_congruence")

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_grouped_some_checks_both_filter_membership_and_companions(self):
        for options in ({}, {"argument": "a.x"}, {"threshold": 1}):
            with self.subTest(options=options):
                before, after = grouped_some(**options)
                # Cross-check the positive case against explicit task rows.
                check = verify.build_problem(before, after, 1, 5000, use_physical_congruence=bool(options))
                self.assertIsNone(check.proof_method)
                expected = "COUNTEREXAMPLE" if options else "VERIFIED_BOUNDED"
                self.assertEqual(verify.solve(check, SOLVER, 1, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_shared_order_across_scalar_types_still_needs_two_row_audit(self):
        for kind in ("Utf8", "Bool", "Decimal(7,2)", "Timestamp"):
            with self.subTest(kind=kind):
                a, b = split_some(kind=kind)
                check = verify.build_problem(a, b, 2, 5000, use_physical_congruence=False)
                self.assertEqual(verify.solve(check, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
                with self.assertRaisesRegex(verify.VerificationError, "shared order"):
                    verify.build_problem(a, b, 3, 5000, use_physical_congruence=True)
                a, b = split_some(kind=kind, repeat=True)
                self.assertEqual(verify.build_problem(a, b, 10**18, 5000, use_physical_congruence=True).proof_method,
                                 "physical_plan_congruence")

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_explicit_and_structural_results_agree_on_tiny_inputs(self):
        for size in (0, 1, 2):
            for swap in (False, True):
                a, b = split_some(swap=swap)
                expected = "COUNTEREXAMPLE" if swap and size else "VERIFIED_BOUNDED"
                for fast in (False, True):
                    check = verify.build_problem(a, b, size, 5000, use_physical_congruence=fast)
                    if not swap:
                        self.assertEqual(check.proof_method, "physical_plan_congruence" if fast else None)
                    self.assertEqual(verify.solve(check, SOLVER, size, 5000).status, expected)

    def test_global_some_needs_a_serial_gather_and_a_shared_order(self):
        with self.assertRaises(SnapshotError):
            split_some(parallel=True)
        for shape in ({"nullable": False}, {"repeat": True}):
            a, b = split_some(**shape)
            proof = verify.build_problem(a, b, 10**18, 5000, use_physical_congruence=True)
            self.assertEqual(proof.proof_method, "physical_plan_congruence")
        a, b = split_some()
        with self.assertRaisesRegex(verify.VerificationError, "shared order"):
            verify.build_problem(a, b, 3, 5000, use_physical_congruence=True)
        report = endpoint_probe.explain(((a, b),), 10**18)
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertEqual(report["restricted_proofs"]["some_input_rows"]["table_row_bounds"], {"A": 2})
        self.assertIsNone(endpoint_probe.explain((split_some(swap=True),), 10**18))

    def test_three_rows_can_lose_one_logical_outcome(self):
        # One partial per task. The first task cannot interleave its two
        # rows with the other task's singleton after local reduction.
        def reduce_rows(rows):
            return tuple(next((row[i] for row in rows if row[i] is not None), None) for i in range(2))

        def results(rows):
            return {reduce_rows(order) for order in permutations(rows)}

        def gathered(first, second):
            return set().union(*(results(pair) for pair in product(results(first), results(second))))

        for rows in product(((0, None), (1, 1), (2, 2)), repeat=2):
            self.assertEqual(results(rows), gathered(rows[:1], rows[1:]))
        rows = ((0, None), (1, 1), (2, 2))
        self.assertEqual(results(rows) - gathered(rows[:2], rows[2:]), {(0, 2)})
