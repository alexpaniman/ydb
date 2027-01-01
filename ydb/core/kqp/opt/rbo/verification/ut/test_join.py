"""The same inputs exercise the baseline and admitted Join encodings."""

import os
import subprocess
import unittest
from collections import Counter
from dataclasses import replace
from itertools import combinations, product
from unittest.mock import patch

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import join, join_extrema, smt, stages
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table, UniqueKey,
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


class MatchPresenceTest(unittest.TestCase):
    def test_equal_spanning_trees_and_a_missing_link(self):
        a, b, c, d = (smt.symbol(name, smt.INT) for name in "abcd")
        status = smt.symbol("status", smt.BOOL)
        pair = smt.and_(smt.eq(a, b), smt.eq(c, d))
        full = join.match_presence(pair, status, smt.and_(smt.eq(a, c), smt.eq(b, d)))
        self.assertEqual(full, join.match_presence(pair, status, smt.eq(d, a)))
        self.assertNotEqual(full, join.match_presence(pair, status, smt.eq(b, a)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_all_four_symbol_graphs_match_unsimplified_smt(self):
        script = smt.Script()
        symbols = [script.fresh_constant(k, smt.INT) for k in "abcd"]
        missing, visible = (script.fresh_constant(k, smt.BOOL) for k in ("missing", "visible"))
        a, b, c, d = symbols
        # None of the following tests supplies a positive symbol equality.
        guarded = smt.or_(missing, smt.eq(a, b))
        converted = smt.eq(smt.add(c, smt.ONE), d)
        pairs = tuple(combinations(symbols, 2))
        bad = []
        for selected in product((False, True), repeat=len(pairs)):
            edges = [smt.eq(x, y) for use, (x, y) in zip(selected, pairs) if use]
            left = smt.and_(visible, *edges[::2])
            right = smt.and_(guarded, *edges[1::2])
            for predicate in (converted, smt.not_(smt.eq(a, d)), smt.eq(b, a), smt.eq(missing, visible)):
                optimized = join.match_presence(left, right, predicate)
                original = smt.and_(left, right, predicate)
                bad.append(smt.not_(smt.eq(optimized, original)))
        script.assert_term(smt.or_(*bad))
        answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                timeout=10, check=True)
        self.assertEqual(answer.stdout.strip(), "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_only_shared_conjuncts_can_leave_the_disjunction(self):
        script = smt.Script()
        flags = tuple(script.fresh_constant(k, smt.BOOL) for k in "abcd")
        # All 16 subsets, including the empty conjunction and terms
        # that occur only in the first or the last alternative.
        arms = tuple(smt.and_(*(f for f, used in zip(flags, mask) if used))
                     for mask in product((False, True), repeat=len(flags)))
        bad = []
        for first, last in product(arms, repeat=2):
            choices = (first, smt.and_(flags[0], flags[2]), last)
            bad.append(smt.not_(smt.eq(join.any_match(choices), smt.or_(*choices))))
        script.assert_term(smt.or_(*bad))
        answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                timeout=10, check=True)
        self.assertEqual(answer.stdout.strip(), "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_compact_inner_compares_both_keys_on_every_present_row(self):
        base = _snapshot()
        table, right_table = base.tables
        left, right, node = base.plan.nodes
        table = replace(table, columns=(*table.columns, Column("other", "Int64", True)))
        left = replace(left, columns=(*left.columns, ScanColumn("other", "other")))
        both = replace(node, keys=(*node.keys, JoinKey("other", "R.k")))
        snapshot = replace(base, tables=(table, right_table), plan=replace(base.plan, nodes=(left, right, both)))
        for condition, expected in ((both, "unsat"), (node, "sat")):
            script, scalar, evaluator, _ = _evaluator(snapshot)
            inputs = tuple(evaluator.node(name).certain() for name in ("L", "R"))
            with patch.object(join, "match_presence", smt.and_):
                reference = evaluator._join(both, *inputs, encoding="baseline")
            compact = evaluator._join(condition, *inputs, encoding="compact")
            script.assert_term(smt.not_(bag_equal(reference, compact, scalar)))
            answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                    capture_output=True, timeout=10, check=True)
            self.assertEqual(answer.stdout.strip(), expected)


class JoinExtremaTest(unittest.TestCase):
    def assert_smt(self, script, expected):
        answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                timeout=10, check=True)
        self.assertEqual(answer.stdout.strip(), expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_projected_guards_match_all_assignments_of_independent_predicates(self):
        # Deliberately model arbitrary binary tests. No equality, uniqueness,
        # symmetry or transitivity is available for this comparison.
        script = smt.Script()
        counts = (2, 3, 2, 2, 1)
        axes = tuple((i,) for i in range(len(counts))) + ((1, 0), (0, 1), (2, 1), (0, 2), (3, 0))
        factors = [join_extrema._Factor(axis, {
            indices: script.fresh_constant("test", smt.BOOL)
            for indices in product(*(range(counts[i]) for i in axis))
        }) for axis in axes]
        cases = {}
        for indices in product(*map(range, counts)):
            cases[indices] = smt.and_(*(f.tests[tuple(indices[i] for i in f.ports)] for f in factors))
        bad = []
        for ports in ((0,), (1, 2), (3, 4), (0, 2, 3), (0, 1, 2, 3, 4)):
            actual = join_extrema._project(factors, ports, counts)
            self.assertEqual(len(actual), len(set(tuple(row[i] for i in ports) for row in cases)))
            for key, guard in actual.items():
                reference = smt.or_(*(value for row, value in cases.items() if tuple(row[i] for i in ports) == key))
                bad.append(smt.not_(smt.eq(guard, reference)))
        script.assert_term(smt.or_(*bad))
        self.assert_smt(script, "unsat")

    @staticmethod
    def plan(*, nulls=False, drop_key=False, kind="inner", count=False, extra=0, residual=True):
        tables = tuple(Table(t, (Column("k", "Int64", True), Column("v", "Int64", True)), ()) for t in "abc")
        nodes = [Scan(t, t, tuple(ScanColumn(c, t + c) for c in "kv"), None, None) for t in "abc"]
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        # Each read of b has separate row slots even though they share a table.
        nodes.append(Join("product", "a", "b", "cross", (), true))
        for i in range(extra):
            name = "alias" + str(i)
            link = Join("branch" + str(i), nodes[-1].id, name, "inner", (JoinKey("ak", name, nulls),), true)
            nodes.extend((Scan(name, "b", (ScanColumn("k", name),), None, None), link))
        keys = (JoinKey("ak", "ck", nulls), JoinKey("bk", "ck", nulls))
        nodes.append(Join("join", nodes[-1].id, "c", kind, keys[:1] if drop_key else keys,
                          replace(true, value=residual)))
        traits = (AggregateTrait("av", "min", "low", "Int64", True, False, False),
                  AggregateTrait("cv", "max", "high", "Int64", True, False, False))
        if count:
            traits += (AggregateTrait("bv", "count", "n", "Uint64", False, False, False),)
        nodes.append(Aggregate("result", "join", (), traits, "undefined", False))
        return Snapshot(tables, Plan(tuple(nodes), "result", tuple(t.output for t in traits), ()))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_extrema_match_full_bag_and_distinguish_bad_keys(self):
        for nulls in (False, True):
            # With another alias matching ak, a b row with bk = ck
            # necessarily exists. Removing that key then changes at most
            # multiplicity. Without the alias the missing key matters.
            for extra, edit, different in ((1, {}, False), (1, {"drop_key": True}, False),
                                            (0, {"drop_key": True}, True), (1, {"nulls": not nulls}, True)):
                with self.subTest(nulls=nulls, extra=extra, edit=edit):
                    snapshot = self.plan(nulls=nulls, extra=extra)
                    script = smt.Script()
                    db, scalar = Database(snapshot, 2, script), Encoder(script)
                    observed = []
                    full = Evaluator(snapshot, db, scalar, node_observer=lambda _, n, family: observed.append(n))
                    candidate = self.plan(**({"nulls": nulls, "extra": extra} | edit))
                    reduced = Evaluator(candidate, db, scalar)
                    with patch.object(join_extrema, "_MIN_PRODUCT", 1):
                        expected = full.root().certain()
                        actual = reduced.root().certain()
                    self.assertIn("join", observed)
                    self.assertNotIn("join", reduced.cache)
                    self.assertEqual(len(reduced.node("join").certain().rows), 8 << extra)
                    script.assert_term(smt.not_(bag_equal(expected, actual, scalar)))
                    self.assert_smt(script, "sat" if different else "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_padded_support_must_fail_actual_ancestor_key_tests(self):
        for kind, nulls, dropped, reverse, reducible in (
            ("left", False, False, False, True),
            ("right", False, True, True, True),
            ("full", False, False, True, True),
            ("full", False, True, False, False),
            ("left", False, True, False, False),
            ("left", True, False, True, False),
        ):
            with self.subTest(kind=kind, nulls=nulls, dropped=dropped, reverse=reverse):
                snapshot = self.plan(nulls=nulls, drop_key=dropped)
                *scans, pairs, use, agg = snapshot.plan.nodes
                pairs = replace(pairs, kind=kind, keys=(JoinKey("ak", "bk"),))
                if reverse:
                    use = replace(use, left=use.right, right=use.left,
                                  keys=tuple(JoinKey(k.right, k.left, nulls) for k in use.keys))
                nodes = (*scans, pairs, use, agg)
                snapshot = replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))
                script = smt.Script()
                db, scalar = Database(snapshot, 2, script), Encoder(script)
                full = Evaluator(snapshot, db, scalar, node_observer=lambda *_: None)
                candidate = Evaluator(snapshot, db, scalar)
                with patch.object(join_extrema, "_MIN_PRODUCT", 1):
                    expected = full.root().certain()
                    actual = candidate.root().certain()
                self.assertIn("product", full.cache)
                self.assertEqual("product" not in candidate.cache, reducible)
                script.assert_term(smt.not_(bag_equal(expected, actual, scalar)))
                self.assert_smt(script, "unsat")

    def test_repeated_ports_do_not_materialize_the_product(self):
        # A plain pairwise expansion would create 2**17 candidate slots.
        _, _, evaluator, _ = _evaluator(self.plan(extra=14))
        self.assertEqual(len(evaluator.root().certain().rows), 1)
        self.assertNotIn("join", evaluator.cache)

    def test_multiplicity_padding_residual_and_budget_use_full_input(self):
        for change in ({"count": True}, {"kind": "left"}, {"residual": False}, {}):
            with self.subTest(change=change):
                _, _, evaluator, _ = _evaluator(self.plan(**change))
                with patch.object(join_extrema, "_MIN_PRODUCT", 1):
                    if change:
                        evaluator.root()
                    else:
                        with patch.object(join_extrema, "_project", return_value=None):
                            evaluator.root()
                self.assertIn("join", evaluator.cache)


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

    @unittest.skipUnless(SOLVER, "set RBO_Z3 to audit the preserved side of outer lookups")
    def test_preserved_lookup_keeps_every_probe_and_emits_only_misses(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import analyze_snapshot
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.join_traversal import VisitChange, traversal_changes
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.observation import sequence_equal

        for (kind, unique), null_safe in product((("left", "L"), ("right", "R")), (False, True)):
            original = _snapshot(kind, unique=False)
            tables = tuple(
                replace(t, columns=(Column("k", "Int64", True), Column("v", "Int64", True)),
                        unique_keys=(UniqueKey(("k",), False),) if t.name == unique else ())
                for t in original.tables
            )
            scans = tuple(replace(n, columns=n.columns + (ScanColumn("v", n.id + ".v"),))
                          for n in original.plan.nodes[:-1])
            residual = Expr("gt", (Expr("column", column="L.v"), Expr("column", column="R.v")))
            node = replace(original.plan.nodes[-1], predicate=residual, keys=(JoinKey("L.k", "R.k", null_safe),))
            plan = Snapshot(tables, Plan((*scans, node), node.id, ("L.k", "L.v", "R.k", "R.v"), ()))
            context = analyze_snapshot(plan)
            changes = traversal_changes(context)
            # A left lookup can reverse the order of two matched pairs.
            self.assertEqual(changes, {"join": VisitChange.RIGHT_FIRST_WHEN_COMPACT} if kind == "left" else {})
            script = smt.Script()
            scalar = Encoder(script)
            evaluator = Evaluator(plan, Database(plan, 2, script, logical_key_compaction=True), scalar)
            inputs = tuple(evaluator.node(n.id).certain() for n in scans)
            reference = evaluator._join(node, *inputs, encoding="baseline")
            compact = evaluator._join(node, *inputs)
            self.assertEqual((len(reference.rows), len(compact.rows)), (6, 4))
            self.assertIsNone(compact.null_safe_unique_key)
            agree = bag_equal(reference, compact, scalar)
            same_order = sequence_equal(replace(reference, sequence=True), replace(compact, sequence=True), scalar)
            script.assert_obligation(smt.not_(agree))
            for equality, expected in ((agree, "unsat"), (same_order, "sat" if kind == "left" else "unsat")):
                with self.subTest(kind=kind, null_safe=null_safe, expected=expected):
                    query = script.render_branch(smt.not_(equality))
                    result = subprocess.run([SOLVER, "-in"], input=query, text=True, capture_output=True,
                                            timeout=30, check=True)
                    self.assertEqual(result.stdout.strip(), expected, result.stderr)

    @unittest.skipUnless(SOLVER, "set RBO_Z3 to audit the key remaining on matches")
    def test_only_a_strict_following_join_can_use_the_matched_key(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import analyze_snapshot
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.join_traversal import VisitChange, traversal_changes

        key = Column("id", "Int64", False)
        fk = Column("fk", "Int64", True)
        unique = (UniqueKey(("id",), False),)
        tables = (Table("base", (key,), unique), Table("detail", (key, fk), unique), Table("tag", (fk,), ()))
        scans = tuple(Scan(t.name, t.name, tuple(ScanColumn(c.name, t.name + c.name) for c in t.columns), None, None)
                      for t in tables)
        yes = Expr("literal", result_type="Bool", nullable=False, value=True)
        outer = Join("outer", "base", "detail", "left", (JoinKey("baseid", "detailfk"),), yes)
        for null_safe in (False, True):
            parent = Join("parent", "outer", "tag", "inner", (JoinKey("detailid", "tagfk", null_safe),), yes)
            plan = Snapshot(tables, Plan((*scans, outer, parent), parent.id, ("baseid", "detailid"), ()))
            visits = traversal_changes(analyze_snapshot(plan))
            self.assertEqual(visits.get(parent.id), None if null_safe else VisitChange.RIGHT_FIRST_WHEN_COMPACT)
            script = smt.Script()
            scalar = Encoder(script)
            ev = Evaluator(plan, Database(plan, 2, script, logical_key_compaction=True), scalar)
            lhs, rhs = (ev.node(name).certain() for name in (outer.id, "tag"))
            self.assertIsNone(lhs.null_safe_unique_key)
            self.assertEqual(lhs.matched_key.columns, {"detailid"})
            self.assertIsNone(lhs.matched_key.for_join("unrelated", ("detailid",)))
            self.assertIsNone(lhs.matched_key.for_join(outer.id, ("baseid",)))
            baseline = ev._join(parent, lhs, rhs, encoding="baseline")
            compact = ev._join(parent, lhs, rhs)
            self.assertEqual(len(compact.rows), 8 if null_safe else 2)
            script.assert_term(smt.not_(bag_equal(baseline, compact, scalar)))
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                    timeout=30, check=True)
            self.assertEqual(result.stdout.strip(), "unsat", result.stderr)

    @unittest.skipUnless(SOLVER, "set RBO_Z3 to audit explicit outer misses")
    def test_adjacent_miss_slots_preserve_the_driving_order(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.observation import sequence_equal

        for kind, null_safe in product(("left", "right"), (False, True)):
            base = _snapshot(kind, unique=False)
            saved, probe = ("R", "L") if kind == "left" else ("L", "R")
            tables = tuple(replace(t, columns=(Column("k", "Int64", True),),
                                   unique_keys=(UniqueKey(("k",), False),) if t.name == saved else ())
                           for t in base.tables)
            tables += (Table("tag", (Column("k", "Int64", True),), ()),)
            scan = Scan("tag", "tag", (ScanColumn("k", "tag.k"),), None, None)
            outer = replace(base.plan.nodes[-1], keys=(JoinKey("L.k", "R.k", null_safe),))
            inner = Join("consume", outer.id, scan.id, "inner", (JoinKey(saved + ".k", "tag.k"),), outer.predicate)
            plan = Snapshot(tables, Plan((*base.plan.nodes[:-1], outer, scan, inner), inner.id, (probe + ".k",), ()))
            script = smt.Script()
            scalar = Encoder(script)
            ev = Evaluator(plan, Database(plan, 2, script, logical_key_compaction=True), scalar)
            inputs = tuple(ev.node(n).certain() for n in ("L", "R"))
            split = ev._join(outer, *inputs)
            with patch.object(ev, "_separate_misses", return_value=False):
                folded = ev._join(outer, *inputs)
            self.assertEqual((len(split.rows), len(folded.rows)), (4, 2))
            script.assert_term(smt.not_(sequence_equal(replace(split, sequence=True),
                                                       replace(folded, sequence=True), scalar)))
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                    timeout=30, check=True)
            self.assertEqual(result.stdout.strip(), "unsat", result.stderr)

    def test_nulls_distinct_is_insufficient_for_a_preserved_lookup(self):
        plan = _snapshot("left", unique=False)
        tables = replace(plan.tables[0], unique_keys=(UniqueKey(("k",), True),)), plan.tables[1]
        node = replace(plan.plan.nodes[-1], keys=(JoinKey("L.k", "R.k", True),))
        plan = Snapshot(tables, replace(plan.plan, nodes=(*plan.plan.nodes[:-1], node)))
        script = smt.Script()
        ev = Evaluator(plan, Database(plan, 2, script, logical_key_compaction=True), Encoder(script))
        self.assertEqual(len(ev.node(node.id).certain().rows), 6)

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
