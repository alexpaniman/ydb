"""Explicit models for shared-order SOME and logical AVG(DISTINCT)."""
from itertools import permutations, product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import endpoint_probe, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import SnapshotError, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_logical_kernel_problem_for_tests, query_solver
from .test_key_only_aggregate import _snapshot
from .test_verify import SOLVER


def reduction(name, *, repeated=False, distinct=False):
    decimal = name == "avg"
    raw = _snapshot(type_name="Decimal(7,2)" if decimal else "Int64")
    lane = dict(input="a.k", output="v", function=name, type="Decimal(7,2)" if decimal else "Int64",
                nullable=True, distinct=distinct, unwrap=False)
    if decimal:
        lane["state"] = dict(sum_type="Decimal(35,2)", count_type="Uint64", nullable=True)
    lanes = [lane, dict(lane, output="w")] if repeated else [lane]
    raw["plan"]["nodes"][-1].update(keys=[], aggregates=lanes)
    raw["plan"].update(output=[a["output"] for a in lanes])
    return raw


class LogicalReductionTest(unittest.TestCase):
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
        for bound, expected in ((0, "unsat"), (1, "unsat"), (2, "sat")):
            for fn in ("min", "max"):
                with self.subTest(bound=bound, comparison=fn):
                    self.assertEqual(self.solve(reduction("some"), reduction(fn), bound), expected)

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


def split_some(*, nullable=True, repeat=False, swap=False, parallel=False):
    a = reduction("some", repeated=True)
    b = _snapshot(staged=True)
    for raw in (a, b):
        raw["schema"]["tables"][0]["columns"][0]["nullable"] = nullable
    lanes = a["plan"]["nodes"][-1]["aggregates"]
    if not repeat:
        lanes[1]["input"] = "a.x"
    partial, final = b["plan"]["nodes"][1:]
    partial.update(keys=[], aggregates=[dict(t, output=t["output"] + "1", nullable=nullable and t["input"] == "a.k")
                                        for t in lanes])
    final.update(keys=[], aggregates=[dict(t, input=s["output"] + "1")
                                      for t, s in zip(lanes, lanes[::-1] if swap else lanes)])
    b["plan"]["output"] = a["plan"]["output"]
    b["stage_graph"]["edges"][0] = dict(id="e", producer="source", consumer="root", producer_output=0,
                                        consumer_input=0, occurrence=0, kind="union_all", parallel=parallel)
    return parse_snapshot(a), parse_snapshot(b)


class PhysicalSomeTest(unittest.TestCase):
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
