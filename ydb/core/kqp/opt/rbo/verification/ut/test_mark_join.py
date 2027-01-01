"""Cross-check DQ mark joins with independent SQL three-valued examples."""

from dataclasses import replace
from itertools import product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import floating, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, ExistsSubplan, Expr, InSubplan, JoinKey, Limit, MarkJoin, Plan, Project, Projection, Scan, ScanColumn,
    Snapshot, SnapshotError, SubplanOutput, Table,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Relation, Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.plan_schema import resolve_physical_keys
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.boolean_lookup import domain_mark_probes
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_congruence import subquery_observation

from .test_join import SOLVER, _evaluator


def snapshot(*, equal_nulls=False, fields="xy"):
    names = "gxy"
    tables = tuple(Table(t, tuple(Column(k, "Int64", True) for k in names), ()) for t in "LR")
    scans = tuple(Scan(t, t, tuple(ScanColumn(k, t + k) for k in names), None, None) for t in "LR")
    join = MarkJoin("join", "L", "R", (JoinKey("Lg", "Rg", equal_nulls),),
                    tuple(JoinKey("L" + k, "R" + k) for k in fields), "hit")
    return Snapshot(tables, Plan((*scans, join), "join", ("Lg", "Lx", "Ly", "hit"), ()))


def relation(side, rows):
    columns = tuple(Column(side + name, "Int64", True) for name in "gxy")
    result = []
    for row in rows:
        values = {column.name: Value("Int64", smt.bool_value(number is None), smt.int_value(number or 0))
                  for column, number in zip(columns, row or (None,) * 3)}
        result.append(Row(smt.bool_value(row is not None), values))
    return Relation(columns, tuple(result))


def sql_in(probe, candidates):
    unknown = False
    for candidate in candidates:
        pairs = tuple(zip(probe, candidate))
        if any(a != b for a, b in pairs if a is not None and b is not None):
            continue
        if not any(a is None or b is None for a, b in pairs):
            return True
        unknown = True
    return None if unknown else False


class MarkJoinTest(unittest.TestCase):
    def test_membership_uses_the_common_comparison_slot_and_preserves_nulls(self):
        enc = Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE)
        day = 86_400_000_000
        for lhs, a, rhs, b, same in (
            ("Date", 1, "Timestamp", day, True),
            ("Date", 1, "Timestamp", 1, False),
            ("Datetime64", -1, "Timestamp64", -1_000_000, True),
            ("Interval", 2, "Interval64", 2, True),
            ("Int32", 2**24 + 1, "Float", 0x4b800000, True),
            ("Int32", 2**24 + 1, "Double", 0x4170000000000000, False),
            ("Uint64", 2**53 + 1, "Double", 0x4340000000000000, True),
            ("Float", 1 << 31, "Double", 0, True),
            ("Float", 1, "Double", 0x36a0000000000000, True),
            ("Float", 0x7fc00000, "Double", 0x7ff8000000000001, False),
            ("Double", 0x7ff8000000000001, "Double", 0xfff8000000000002, False),
        ):
            x = Value(lhs, smt.FALSE, smt.int_value(a))
            y = Value(rhs, smt.FALSE, smt.int_value(b))
            for left, right in ((x, y), (y, x)):
                for mark in (False, True):
                    with self.subTest(left=left, right=right, mark=mark):
                        result = enc.membership_equal(left, right, mark=mark)
                        peers = rhs == "Double" and b in {0x7ff8000000000001, 0xfff8000000000002}
                        self.assertEqual(result.is_null, smt.FALSE)
                        self.assertEqual(result.value, smt.bool_value(same or mark and peers))
                        missing = enc.membership_equal(replace(left, is_null=smt.TRUE), right, mark=mark)
                        self.assertEqual(missing.is_null, smt.TRUE)

    def test_a_packed_mark_may_only_convert_the_member_losslessly(self):
        original = snapshot(fields="x")
        for probe, item, valid in (
            ("Float", "Float", True), ("Double", "Float", True), ("Float", "Double", False),
            ("Int32", "Float", False), ("Timestamp", "Date", True), ("Timestamp", "Date32", False),
            ("Date", "Timestamp", False), ("Timestamp64", "Datetime64", True),
        ):
            with self.subTest(probe=probe, item=item):
                tables = tuple(replace(t, columns=tuple(replace(c, type=dtype) if c.name == "x" else c
                                                        for c in t.columns))
                               for t, dtype in zip(original.tables, (probe, item)))
                plan = ValidatedPlan(replace(original, tables=tables, semantic_mode=floating.SEMANTIC_MODE))
                if valid:
                    resolve_physical_keys(plan.snapshot, plan.schemas)
                else:
                    with self.assertRaisesRegex(SnapshotError, "lossy .* mark comparison"):
                        resolve_physical_keys(plan.snapshot, plan.schemas)

    def test_row_equality_and_null_precedence(self):
        _, _, evaluator, node = _evaluator(snapshot())
        pairs = tuple(product((None, 0, 1), repeat=2))
        left = relation("L", [(0, *pair) for pair in pairs] * 2 + [None])
        for a, b in product((None, *pairs), repeat=2):
            candidates = [p for p in (a, b) if p]
            # A different group supplies neither a match nor UNKNOWN.
            right = relation("R", [(0, *p) if p else None for p in (a, b)] + [(1, None, None), (1, 0, 0)])
            result = evaluator._mark_join(node, left, right)
            actual = []
            for row in result.rows:
                if row.present == smt.FALSE:
                    continue
                self.assertEqual(row.present, smt.TRUE)
                mark = row.values["hit"]
                self.assertIn(mark.is_null, (smt.TRUE, smt.FALSE))
                if mark.is_null == smt.FALSE:
                    self.assertIn(mark.value, (smt.TRUE, smt.FALSE))
                actual.append(None if mark.is_null == smt.TRUE else mark.value == smt.TRUE)
            self.assertEqual(actual, [sql_in(p, candidates) for p in pairs] * 2, (a, b))

    def test_exists_only_tests_eligible_rows(self):
        left = relation("L", [(None, 1, None), (0, None, None), (1, 2, 1)])
        for null_safe in (False, True):
            _, _, evaluator, node = _evaluator(snapshot(equal_nulls=null_safe, fields=""))
            for right, expected in (([], [False] * 3), ([(None, None, None), (0, 1, 2)], [null_safe, True, False])):
                result = evaluator._mark_join(node, left, relation("R", right))
                self.assertEqual([r.values["hit"] for r in result.rows],
                                 [Value("Bool", smt.FALSE, smt.bool_value(v)) for v in expected])

    @unittest.skipUnless(SOLVER, "Z3 is required")
    def test_domain_mark_preserves_null_groups_and_nullable_results_before_a_limit(self):
        def col(name):
            return Expr("column", column=name)

        base = snapshot()
        left, right, _ = base.plan.nodes
        output = Project("result", left.id, (Projection("match", col("call")), Projection("probe", col("Lx"))), True)
        cap = Expr("literal", result_type="Uint64", nullable=False, value=2)
        limit = Limit("take", output.id, cap, None, "undefined")
        predicate = Expr("eq", (col("Lg"), col("Rg")), null_safe=True)
        for sub in (ExistsSubplan("call", right.id, predicate, ("Lg",), (output.id,)),
                    InSubplan("call", right.id, SubplanOutput("Lx", "Int64", True), SubplanOutput("Rx", "Int64", True),
                              (output.id,), True, ("Lg", "Lx"), predicate)):
            plan = Plan((left, right, output, limit), limit.id, ("match", "probe"), (sub,))
            before = replace(base, plan=plan)
            validated = ValidatedPlan(before)
            form, = domain_mark_probes(validated)
            mark, = (n for n in form.plan.nodes if isinstance(n, MarkJoin))
            key, = mark.keys
            self.assertEqual(key.left, "Lg")
            self.assertTrue(key.equal_nulls)
            # Ignore a NULL parameter, or leave out the element comparison.
            changes = [replace(mark, keys=(replace(key, equal_nulls=False),))]
            if mark.mark_keys:
                changes.append(replace(mark, mark_keys=()))
            for variant in (mark, *changes):
                with self.subTest(call=type(sub).__name__, variant=variant):
                    nodes = tuple(variant if n == mark else n for n in form.plan.nodes)
                    candidate = replace(form, plan=replace(form.plan, nodes=nodes))
                    proved = subquery_observation(validated, candidate, ValidatedPlan(candidate).schemas, 10**18)
                    self.assertEqual(proved, "bag" if variant == mark else None)
                    direct = verify.build_logical_kernel_problem_for_tests(before, candidate, 2, 5000)
                    self.assertIsNone(direct.proof_method)
                    status = verify.solve(direct, SOLVER, 2, 5000).status
                    self.assertEqual(status, "VERIFIED_BOUNDED" if variant == mark else "COUNTEREXAMPLE")

            # A limit in the domain itself can choose a different subset.
            prefix = replace(limit, id="pick", input=left.id, count=replace(cap, value=1))
            partial = replace(plan, nodes=(left, right, prefix, replace(output, input=prefix.id), limit))
            self.assertFalse(list(domain_mark_probes(ValidatedPlan(replace(base, plan=partial)))))

    def test_requires_fresh_output_and_separate_valid_key_lists(self):
        good = snapshot()
        left, right, node = good.plan.nodes
        for bad in (replace(node, output="Lg"), replace(node, keys=(), mark_keys=()),
                    replace(node, mark_keys=node.mark_keys * 17),
                    replace(node, mark_keys=(JoinKey("Lx", "Ry", True),)),
                    replace(node, keys=(JoinKey("absent", "Rg"),))):
            with self.subTest(bad=bad), self.assertRaises(SnapshotError):
                ValidatedPlan(replace(good, plan=replace(good.plan, nodes=(left, right, bad))))

    @unittest.skipUnless(SOLVER, "Z3 is required")
    def test_group_lookup_and_mark_comparisons_are_not_interchangeable(self):
        before = snapshot(fields="x")
        left, right, node = before.plan.nodes
        for change in (replace(node, keys=node.mark_keys, mark_keys=node.keys),
                       replace(node, mark_keys=()), replace(node, keys=()),
                       replace(node, keys=(JoinKey("Lg", "Rg", True),))):
            with self.subTest(change=change):
                after = replace(before, plan=replace(before.plan, nodes=(left, right, change)))
                problem = verify.build_logical_kernel_problem_for_tests(before, after, 2)
                self.assertEqual(verify.query_solver(problem, SOLVER, timeout_ms=4000).status, "sat")
