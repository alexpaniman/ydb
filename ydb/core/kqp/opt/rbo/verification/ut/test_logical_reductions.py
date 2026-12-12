"""Small explicit models for logical SOME and AVG(DISTINCT)."""
import unittest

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
    def test_average_distinct_needs_three_rows_to_change_finite_average(self):
        left, right = reduction("avg"), reduction("avg", distinct=True)
        self.assertEqual(self.solve(left, right, 2), "unsat")
        self.assertEqual(self.solve(left, right, 3), "sat")
