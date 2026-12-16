"""Recheck proposed Decimal limits on two grouped arms and an independent subtotal."""

import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal_probe
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Expr, Join, Project, Projection,
)
from .test_shared_subtrees import column, scan, snapshot, table, union


def subtotal_pair(*, repeat=False, mutate=False):
    """Swap the product feeding SUM of (a - b) UNION ALL c."""
    tables = tuple(table(name, ("key", "Int64", True), ("amount", f"Decimal({width},2)", True))
                   for name, width in zip("abc", (6, 7, 8)))
    dtype = "Decimal(35,2)"

    def arm(source):
        name = source.name
        read = scan(source, name, "")
        trait = AggregateTrait("amount", "sum", "s", dtype, True, False, False)
        group = Aggregate(name + "_group", name, ("key",), (trait,), "undefined", False)
        alias = Project(name + "_map", group.id, (Projection(name, column("s")),), False)
        return read, group, alias

    def plan(reverse):
        left, right = ("b_map", "a_map") if reverse else ("a_map", "b_map")
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        cross = Join("pairs", left, right, "cross", (), truth)
        op = "add" if reverse and mutate else "sub"
        net = Expr(op, (column("a"), column("b")), result_type=dtype, nullable=True)
        if repeat:
            net = Expr("add", (net, column("b")), result_type=dtype, nullable=True)
        project = Project("amounts", cross.id, (Projection("net", net),), False)
        merged = union(project.id, "c_map", "net", "c")
        trait = AggregateTrait("out", "sum", "out", dtype, True, False, False)
        total = Aggregate("total", merged.id, (), (trait,), "undefined", False)
        inputs = [node for source in tables for node in arm(source)]
        return snapshot(tables, *inputs, cross, project, merged, total)

    return plan(False), plan(True)


class DecimalProbeTest(unittest.TestCase):
    def test_quadratic_and_linear_contributions_use_the_same_accumulator(self):
        pair = subtotal_pair()
        rows = 10**18
        size = 95_346_267_592_397
        groups = 9_090_910_734
        amount = 49_999_999_950_000_000
        repeated = (10**6 - 1) + (10**7 - 1)
        linear = 10**8 - 1
        for n, bound in ((size, lambda x: repeated * x**2 + linear * x),
                         (groups, lambda x: (repeated * x + linear) * rows),
                         (amount, lambda x: (2 * x + linear) * rows)):
            self.assertLess(bound(n), 10**35)
            self.assertGreaterEqual(bound(n + 1), 10**35)
        for a, b in (pair, pair[::-1]):
            report = decimal_probe.explain(a, b, pair[0], rows, 5000, "unused")
            self.assertEqual(report["status"], "UNKNOWN")
            proofs = report["restricted_proofs"]
            self.assertEqual(proofs["uniform_rows"]["row_bound"], size)
            self.assertEqual(proofs["table_rows"]["table_row_bounds"], {"a": groups})
            self.assertEqual(proofs["integer_ranges"]["replay_bounds"], [
                f"--rows={rows}", f"--integer-range=a.key=0..{groups - 2}", f"--integer-range=b.key=0..{groups - 2}"])
            self.assertEqual(proofs["decimal_abs_sums"]["replay_bounds"], [
                f"--rows={rows}", f"--max-decimal-abs-sum=a.amount={amount}", f"--max-decimal-abs-sum=b.amount={amount}"])
            for proof in proofs.values():
                self.assertEqual(proof["status"], "VERIFIED_BOUNDED")

    def test_preserve_the_callers_existing_restrictions(self):
        a, b = subtotal_pair()
        domain = TableRowBounds(10**18, {"c": 10**16}, integer_ranges={("a", "key"): (20, 10**18)},
                                decimal_abs_sums={("a", "amount"): 10**20})
        report = decimal_probe.explain(a, b, a, domain, 5000, "unused")
        for proof in report["restricted_proofs"].values():
            self.assertEqual(proof["table_row_bounds"]["c"], min(proof["row_bound"], 10**16))
            self.assertIn(f"--integer-range=a.key=20..{proof['integer_ranges'][0]['max']}", proof["replay_bounds"])
            self.assertLessEqual(proof["max_decimal_abs_sum"][0]["max_scaled"], 10**20)

    def test_recheck_the_complete_expression_and_fall_back_on_an_underestimate(self):
        # A second use of b exceeds the one-term estimate. The narrower
        # generic proposal still needs a proof of the complete pair.
        a, b = subtotal_pair(repeat=True)
        proofs = decimal_probe.explain(a, b, a, 10**18, 5000, "unused")["restricted_proofs"]
        self.assertEqual(proofs["uniform_rows"]["row_bound"], 50_000_002_500_000)
        self.assertEqual(proofs["decimal_abs_sums"]["max_decimal_abs_sum"][0]["max_scaled"], (10**17 - 1) // 4)
        a, b = subtotal_pair(mutate=True)
        self.assertIsNone(decimal_probe.explain(a, b, a, 10**18, 5000, "unused"))
