"""The same inputs exercise the baseline and admitted Join encodings."""

import os
import subprocess
import unittest
from collections import Counter
from dataclasses import replace
from itertools import product

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import join, smt, stages
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import (
    Database, Evaluator, PartitionFact, Relation, RelationError, Row, bag_equal,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value


SOLVER = (
    yatest_common.binary_path("contrib/tools/z3/z3")
    if yatest_common is not None else os.environ.get("RBO_Z3")
)
ABSENT = object()
KINDS = (
    "cross", "inner", "left", "right", "full",
    "left_semi", "right_semi", "left_anti", "right_anti", "exclusion",
)


def _snapshot(kind="inner", *, unique=True):
    tables = tuple(
        Table(
            name,
            (Column("k", "Int64", name == "L"),),
            (UniqueKey(("k",), False),) if name == "R" and unique else (),
        )
        for name in ("L", "R")
    )
    scans = tuple(
        Scan(name, name, (ScanColumn("k", f"{name}.k"),), None, None)
        for name in ("L", "R")
    )
    node = Join(
        "join", "L", "R", kind,
        (JoinKey("L.k", "R.k"),),
        Expr("literal", value=True, result_type="Bool", nullable=False),
    )
    if kind in {"left_semi", "left_anti"}:
        output = ("L.k",)
    elif kind in {"right_semi", "right_anti"}:
        output = ("R.k",)
    else:
        output = ("L.k", "R.k")
    return Snapshot(tables, Plan(scans + (node,), "join", output, ()))


def _evaluator(snapshot):
    script = smt.Script()
    scalar = Encoder(script)
    evaluator = Evaluator(snapshot, Database(snapshot, 2, script), scalar)
    return script, scalar, evaluator, snapshot.plan.node_map()["join"]


def _reference(kind, left, right, *, equal_nulls=False):
    """Concrete bag oracle: no symbolic terms or production join policy."""

    pairs = [
        (i, j)
        for i, l in enumerate(left) for j, r in enumerate(right)
        if l is not ABSENT and r is not ABSENT
        and (kind == "cross" or (l == r and (equal_nulls or (l is not None and r is not None))))
    ]
    result = Counter()
    if kind in {"cross", "inner", "left", "right", "full"}:
        result.update((left[i], right[j]) for i, j in pairs)
    for i, value in enumerate(left):
        if value is ABSENT:
            continue
        matched = any(li == i for li, _ in pairs)
        if (kind == "left_semi" and matched) or (kind == "left_anti" and not matched):
            result[(value,)] += 1
        if kind in {"left", "full", "exclusion"} and not matched:
            result[(value, None)] += 1
    for j, value in enumerate(right):
        if value is ABSENT:
            continue
        matched = any(ri == j for _, ri in pairs)
        if (kind == "right_semi" and matched) or (kind == "right_anti" and not matched):
            result[(value,)] += 1
        if kind in {"right", "full", "exclusion"} and not matched:
            result[(None, value)] += 1
    return result


class JoinKernelTest(unittest.TestCase):
    def test_a_shape_must_emit_pairs_or_a_valid_combination_of_standalone_rows(self):
        matched, unmatched = join.Retain.MATCHED, join.Retain.UNMATCHED
        for args in ((False,), (1,), (True, "outer"), (True, matched), (False, matched, unmatched),
                     (False, unmatched, matched), (False, matched, matched)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                join.Shape(*args)

    def test_every_kind_matches_independent_small_bag_oracle(self):
        for kind in KINDS:
            for left, right in product(product((ABSENT, None, 0, 1), repeat=2), repeat=2):
                conditions = tuple(
                    tuple(smt.bool_value(
                        kind == "cross" or (
                            left_value is not None and right_value is not None
                            and left_value == right_value
                        )
                    ) for right_value in right)
                    for left_value in left
                )
                rows = join.reference_rows(
                    join.shape(kind),
                    tuple(smt.bool_value(value is not ABSENT) for value in left),
                    tuple(smt.bool_value(value is not ABSENT) for value in right),
                    conditions,
                )
                actual = Counter()
                for row in rows:
                    if row.present == smt.FALSE:
                        continue
                    self.assertEqual(row.present, smt.TRUE)
                    left_value = None if row.left is None else left[row.left]
                    right_value = None if row.right is None else right[row.right]
                    if kind.startswith("left_"):
                        values = (left_value,)
                    elif kind.startswith("right_"):
                        values = (right_value,)
                    else:
                        values = (left_value, right_value)
                    actual[values] += 1
                self.assertEqual(actual, _reference(kind, left, right), (kind, left, right))

    def test_condition_dimensions_and_kind_fail_closed(self):
        with self.assertRaises(ValueError):
            join.reference_rows(join.shape("full"), (smt.TRUE,), (), ())
        with self.assertRaises(ValueError):
            join.shape("unknown")


class JoinEncodingTest(unittest.TestCase):
    def test_retained_columns_and_keys_match_the_concrete_join(self):
        left, right = frozenset({"L.k"}), frozenset({"R.k"})
        self.assertEqual(set(KINDS), set(join.SHAPES))
        for kind in KINDS:
            snapshot = _snapshot(kind)
            tables = tuple(replace(t, columns=(Column("k", "Int64", False),),
                                   unique_keys=(UniqueKey(("k",), False),)) for t in snapshot.tables)
            snapshot = replace(snapshot, tables=tables)
            if kind == "cross":
                scan_l, scan_r, node = snapshot.plan.nodes
                snapshot = replace(snapshot, plan=replace(snapshot.plan, nodes=(scan_l, scan_r, replace(node, keys=()))))
            with self.subTest(kind=kind):
                script = smt.Script()
                database = Database(snapshot, 2, script, logical_key_compaction=True)
                evaluator = Evaluator(snapshot, database, Encoder(script))
                node = snapshot.plan.node_map()["join"]
                inputs = tuple(evaluator.node(name).certain() for name in ("L", "R"))
                result = evaluator._join(node, *inputs, encoding="baseline")
                # Derive nullability independently by joining non-NULL disjoint
                # inputs. Also include a match so every retained side is seen.
                rows = _reference(kind, (1, 2), (1, 3))
                expected = tuple(
                    Column(name, "Int64", any(row[i] is None for row in rows))
                    for i, name in enumerate(snapshot.plan.output)
                )
                self.assertEqual(result.columns, expected)
                unique = {
                    "inner": left | right, "cross": left | right,
                    "left_semi": left, "left_anti": left,
                    "right_semi": right, "right_anti": right,
                }.get(kind)
                self.assertEqual(result.null_safe_unique_key, unique)

    def test_partition_key_needs_a_real_row_on_every_output(self):
        for kind in KINDS:
            _, _, evaluator, node = _evaluator(_snapshot(kind))
            left, right = (evaluator.node(name).certain() for name in ("L", "R"))
            for side, retained in (
                ("L", {"inner", "cross", "left", "left_semi", "left_anti"}),
                ("R", {"inner", "cross", "right", "right_semi", "right_anti"}),
            ):
                key = frozenset({f"{side}.k"})
                lhs = replace(left, task_partition_key=key if side == "L" else None)
                rhs = replace(right, task_partition_key=key if side == "R" else None)
                encodings = ("baseline", "compact") if kind in {"inner", "left"} else ("baseline",)
                for encoding in encodings:
                    with self.subTest(kind=kind, side=side, encoding=encoding):
                        result = evaluator._join(node, lhs, rhs, encoding=encoding)
                        self.assertEqual(result.task_partition_key, key if kind in retained else None)
                        self.assertIsNone(result.null_safe_unique_key)

    @unittest.skipUnless(SOLVER, "set RBO_Z3 to check symbolic encoding equivalence")
    def test_baseline_auto_and_forced_compact_share_symbolic_inputs(self):
        for kind in ("inner", "left"):
            script, scalar, evaluator, node = _evaluator(_snapshot(kind))
            left, right = (evaluator.node(name).certain() for name in ("L", "R"))
            baseline = evaluator._join(node, left, right, encoding="baseline")
            compact = evaluator._join(node, left, right, encoding="compact")
            self.assertEqual(evaluator._join(node, left, right), compact)
            self.assertEqual(len(compact.rows), 2)
            self.assertGreater(len(baseline.rows), len(compact.rows))
            script.assert_term(smt.not_(bag_equal(baseline, compact, scalar)))
            solved = subprocess.run(
                [SOLVER, "-in"], input=script.render(), text=True,
                capture_output=True, timeout=30, check=True,
            )
            self.assertEqual(solved.stdout.strip(), "unsat", solved.stderr)

    @unittest.skipUnless(SOLVER, "set RBO_Z3 to check symbolic encoding equivalence")
    def test_logical_compaction_on_either_nullable_unique_side_with_a_residual(self):
        for kind, unique in (("inner", "L"), ("right", "L"), ("left", "R")):
            snapshot = _snapshot(kind, unique=False)
            tables = tuple(
                replace(table, columns=(Column("k", "Int64", True),),
                        unique_keys=(UniqueKey(("k",), False),) if table.name == unique else ())
                for table in snapshot.tables
            )
            node = replace(
                snapshot.plan.nodes[-1], keys=(JoinKey("L.k", "R.k", True),),
                predicate=Expr("exists", args=(Expr("column", column="R.k"),)),
            )
            snapshot = replace(snapshot, tables=tables, plan=replace(snapshot.plan, nodes=(*snapshot.plan.nodes[:-1], node)))
            script = smt.Script()
            scalar = Encoder(script)
            evaluator = Evaluator(snapshot, Database(snapshot, 2, script, logical_key_compaction=True), scalar)
            left, right = (evaluator.node(name).certain() for name in ("L", "R"))
            baseline = evaluator._join(node, left, right, encoding="baseline")
            compact = evaluator._join(node, left, right)
            self.assertEqual(len(compact.rows), 2)
            self.assertGreater(len(baseline.rows), len(compact.rows))
            script.assert_term(smt.not_(bag_equal(baseline, compact, scalar)))
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                    timeout=30, check=True)
            self.assertEqual(result.stdout.strip(), "unsat", result.stderr)

    @unittest.skipUnless(SOLVER, "set RBO_Z3 to audit routed probes")
    def test_broadcast_probe_recovers_only_a_matched_global_key_route(self):
        for kind in ("inner", "left"):
            script, scalar, evaluator, node = _evaluator(_snapshot(kind))
            left, right = (evaluator.node(name).certain() for name in ("L", "R"))
            bits = tuple(script.fresh_constant("destination", smt.BOOL) for _ in right.rows)
            copies = []
            baseline = []
            violations = []
            for side in (False, True):
                rows = tuple(replace(
                    row, present=smt.and_(row.present, bit if side else smt.not_(bit)),
                    partition_facts=frozenset((PartitionFact(bit, side),)),
                ) for row, bit in zip(right.rows, bits))
                part = replace(right, rows=rows)
                baseline.extend(evaluator._join(node, left, part, encoding="baseline").rows)
                for row in evaluator._join(node, left, part, encoding="compact").rows:
                    copies.append(row)
                    if kind == "inner":
                        fact, = row.partition_facts
                        self.assertEqual(fact.value, side)
                        violations.append(smt.and_(row.present, smt.not_(fact.term) if side else fact.term))
                    else:
                        self.assertFalse(row.partition_facts)
            columns = evaluator._columns(node.id)
            merged = stages._compact_exclusive_rows(tuple(copies), columns)
            self.assertEqual(len(merged), 2 if kind == "inner" else 4)
            violations.append(smt.not_(bag_equal(Relation(columns, tuple(baseline)), Relation(columns, merged), scalar)))
            script.assert_term(smt.or_(*violations))
            solved = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                    capture_output=True, timeout=30, check=True)
            self.assertEqual(solved.stdout.strip(), "unsat", solved.stderr)

    def test_task_local_key_cannot_supply_a_global_route(self):
        snapshot = _snapshot(unique=False)
        script = smt.Script()
        evaluator = Evaluator(snapshot, Database(snapshot, 2, script, logical_key_compaction=True), Encoder(script))
        left, right = (evaluator.node(name).certain() for name in ("L", "R"))
        bit = script.fresh_constant("task", smt.BOOL)
        row = right.rows[0]
        part = replace(right, rows=(replace(row, present=smt.and_(row.present, bit),
                                            partition_facts=frozenset((PartitionFact(bit, True),))),),
                       null_safe_unique_key=frozenset(("R.k",)))
        result = evaluator._join(snapshot.plan.node_map()["join"], left, part)
        self.assertEqual(len(result.rows), len(left.rows))
        self.assertTrue(all(not row.partition_facts for row in result.rows))

    def test_forced_compact_requires_both_shape_and_row_admission(self):
        for kind, unique in (("right", True), ("full", True), ("inner", False)):
            _, _, evaluator, node = _evaluator(_snapshot(kind, unique=unique))
            left, right = (evaluator.node(name).certain() for name in ("L", "R"))
            with self.assertRaisesRegex(RelationError, "provenance-checked unique RHS"):
                evaluator._join(node, left, right, encoding="compact")
            self.assertEqual(
                evaluator._join(node, left, right),
                evaluator._join(node, left, right, encoding="baseline"),
            )
        _, _, evaluator, node = _evaluator(_snapshot())
        left, right = (evaluator.node(name).certain() for name in ("L", "R"))
        duplicate = replace(right, rows=(right.rows[0], right.rows[0]))
        with self.assertRaisesRegex(RelationError, "provenance-checked unique RHS"):
            evaluator._join(node, left, duplicate, encoding="compact")

    def test_baseline_annotations_follow_only_retained_input_occurrences(self):
        _, _, evaluator, node = _evaluator(_snapshot("full"))
        left, right = (evaluator.node(name).certain() for name in ("L", "R"))
        lf = frozenset((PartitionFact(smt.symbol("left_route", smt.BOOL), True),))
        rf = frozenset((PartitionFact(smt.symbol("right_route", smt.BOOL), False),))
        left = replace(left, rows=(replace(
            left.rows[0], partition_facts=lf,
            present=smt.and_(left.rows[0].present, next(iter(lf)).term),
        ),))
        right = replace(right, rows=(replace(
            right.rows[0], partition_facts=rf,
            present=smt.and_(right.rows[0].present, smt.not_(next(iter(rf)).term)),
        ),))
        matched, left_only, right_only = evaluator._join(node, left, right, encoding="baseline").rows
        self.assertEqual(
            tuple(row.partition_facts for row in (matched, left_only, right_only)),
            (lf | rf, lf, rf),
        )
        self.assertEqual(
            tuple(row.occurrence.operation for row in (matched, left_only, right_only)),
            ("join_match", "join_full_left", "join_full_right"),
        )
        self.assertEqual(matched.occurrence.inputs, (left.rows[0].occurrence, right.rows[0].occurrence))
        self.assertEqual(left_only.occurrence.inputs, (left.rows[0].occurrence,))
        self.assertEqual(right_only.occurrence.inputs, (right.rows[0].occurrence,))


class NullEqualJoinEncodingTest(unittest.TestCase):
    def test_every_join_kind_matches_concrete_null_equal_bags(self):
        for kind in KINDS:
            snapshot = _snapshot(kind, unique=False)
            tables = tuple(replace(table, columns=(Column("k", "Int64", True),)) for table in snapshot.tables)
            node = replace(snapshot.plan.nodes[-1], keys=() if kind == "cross" else (JoinKey("L.k", "R.k", True),))
            snapshot = replace(snapshot, tables=tables, plan=replace(snapshot.plan, nodes=snapshot.plan.nodes[:-1] + (node,)))
            _, _, evaluator, _ = _evaluator(snapshot)
            for left, right in product(product((ABSENT, None, 0, 1), repeat=2), repeat=2):
                inputs = []
                for name, values in (("L.k", left), ("R.k", right)):
                    rows = tuple(Row(smt.bool_value(value is not ABSENT), {
                        name: Value("Int64", smt.bool_value(value is None),
                                    smt.int_value(value if type(value) is int else 0)),
                    }) for value in values)
                    inputs.append(Relation((Column(name, "Int64", True),), rows))
                result = evaluator._join(node, *inputs, encoding="baseline")
                actual = Counter()
                for row in result.rows:
                    if row.present == smt.FALSE:
                        continue
                    self.assertEqual(row.present, smt.TRUE)
                    payload = []
                    for column in result.columns:
                        value = row.values[column.name]
                        self.assertIn(value.is_null, (smt.TRUE, smt.FALSE))
                        self.assertEqual(value.value.operation, "int")
                        payload.append(None if value.is_null == smt.TRUE else value.value.atom)
                    actual[tuple(payload)] += 1
                self.assertEqual(actual, _reference(kind, left, right, equal_nulls=True),
                                 (kind, left, right))

    @unittest.skipUnless(SOLVER, "set RBO_Z3 to check symbolic encoding equivalence")
    def test_null_equal_compact_join_preserves_nonnullable_unique_rhs(self):
        for kind in ("inner", "left"):
            snapshot = _snapshot(kind)
            node = replace(snapshot.plan.nodes[-1], keys=(JoinKey("L.k", "R.k", True),))
            snapshot = replace(snapshot, plan=replace(snapshot.plan, nodes=snapshot.plan.nodes[:-1] + (node,)))
            script, scalar, evaluator, _ = _evaluator(snapshot)
            left, right = (evaluator.node(name).certain() for name in ("L", "R"))
            baseline = evaluator._join(node, left, right, encoding="baseline")
            compact = evaluator._join(node, left, right, encoding="compact")
            script.assert_term(smt.not_(bag_equal(baseline, compact, scalar)))
            solved = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                    capture_output=True, timeout=30, check=True)
            self.assertEqual(solved.stdout.strip(), "unsat", solved.stderr)
