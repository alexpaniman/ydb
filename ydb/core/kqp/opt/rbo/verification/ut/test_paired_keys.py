"""An inner key can follow from a finite stored domain. Test the cutoff."""

from dataclasses import replace
from itertools import product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, Join, JoinKey, Limit, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.paired_keys import redundant_pair_key
from .test_join import SOLVER


TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
TABLE = Table("D", tuple(Column(k, "Int64", True) for k in ("v", "tag", "other")), ())


def col(name):
    return Expr("column", column=name)


def literal(n):
    return Expr("literal", result_type="Int64", nullable=False, value=n)


def paired(skip="", *, shift=3, tag=2, marker="tag", value="v", kind="inner", nulls=False, flip=False):
    nodes = []
    for side in ("a", "b"):
        field, label = side + "v", side + "tag"
        nodes.append(Scan(side, "D", (ScanColumn("v", side),), None, None))
        nodes.append(Scan(side + "s", "D", (ScanColumn("v" if side == "a" else value, field),
                                           ScanColumn("tag" if side == "a" else marker, label)), None, None))
        test = Expr("eq", (col(label), literal(1 if side == "a" else tag)))
        nodes.append(Filter(side + "f", side + "s", test))
        if side == "b":
            translated = Expr("sub", (col(side), literal(shift)), result_type="Int64", nullable=True)
            nodes.append(Project("m", side, (Projection(side, col(side)), Projection("shift", translated)), False))
        source = side if side == "a" else "m"
        x, y = ((side + "f", source), (field, side)) if flip else ((source, side + "f"), (side, field))
        keys = () if side == skip else (JoinKey(*y),)
        nodes.append(Join(side + "j", *x, "inner", keys, TRUE))
    nodes.append(Join("root", "aj", "bj", kind, (JoinKey("a", "shift", nulls),), TRUE))
    return Snapshot((TABLE,), Plan(tuple(nodes), "root", ("a", "b", "av", "bv"), ()), unordered_result=True)


def check(before, after, cap=2):
    return redundant_pair_key(ValidatedPlan(before), ValidatedPlan(after), cap)


class PairedKeysTest(unittest.TestCase):
    def test_exact_key_and_table_cap_in_both_orientations(self):
        for side, flip in product("ab", (False, True)):
            a, b = paired(flip=flip), paired(side, flip=flip)
            self.assertIsNotNone(check(a, b, TableRowBounds(10**18, {"D": 2})))
            self.assertIsNone(check(a, b, 3))
            for x, y in ((a, b), (b, a)):
                query = verify.build_transformation_pair_problem(
                    x, y, 2, observation_snapshot=a, structural_only=True)
                self.assertIsNotNone(query)

    def test_rejects_non_strict_tests_missing_tags_and_other_changes(self):
        for changes in (dict(shift=0), dict(tag=1), dict(marker="other"), dict(value="other"),
                        dict(kind="left"), dict(nulls=True)):
            with self.subTest(**changes):
                self.assertIsNone(check(paired(**changes), paired("a", **changes)))
        a, b = paired(), paired("a")
        self.assertIsNone(check(a, paired("a", shift=4)))
        self.assertIsNone(check(a, replace(b, plan=replace(b.plan, output=("b", "a", "av", "bv")))))

    def test_restricted_read_and_different_translation_base(self):
        def altered(plan, *, limited):
            nodes = plan.plan.node_map()
            if limited:
                take = Limit("take", "a", replace(literal(1), result_type="Uint64"), None, "undefined")
                nodes["aj"] = replace(nodes["aj"], left="take")
                return replace(plan, plan=replace(plan.plan, nodes=(take, *nodes.values())))
            else:
                scan = nodes["b"]
                nodes["b"] = replace(scan, columns=(*scan.columns, ScanColumn("other", "c")))
                base, shifted = nodes["m"].columns
                nodes["m"] = replace(nodes["m"], columns=(replace(base, expression=col("c")), shifted))
            return replace(plan, plan=replace(plan.plan, nodes=tuple(nodes.values())))

        for limited in (True, False):
            a, b = (altered(paired(k), limited=limited) for k in ("", "b"))
            self.assertIsNone(check(a, b))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_explicit_comparison_and_concrete_third_row(self):
        for side in ("a", "b"):
            a, b = paired(), paired(side)
            problem = verify.build_transformation_pair_problem(
                a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
            self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
            rows = [{"v": 1, "tag": 1, "other": None}, {"v": 4, "tag": 2, "other": None},
                    {"v": None, "tag": 1 if side == "a" else 2, "other": None}]
            result = verify.replay_transformation_input(a, b, 3, SOLVER, {"D": rows}, observation_snapshot=a)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
