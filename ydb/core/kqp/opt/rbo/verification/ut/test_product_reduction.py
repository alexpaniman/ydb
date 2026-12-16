"""Filtered products and unique lookups below a rounded reduction."""

import subprocess
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import relation, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, BINARY64_SEMANTIC_MODE, Column, Expr, Filter, INTEGRAL_DOUBLE_AVERAGE_STATE,
    Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table, UnionAll, UnionInput, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.product_reduction import product_reduction_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, build_transformation_pair_problem, solve,
)
from .test_join import SOLVER
from .test_lookup_reduction import boolean, change, col


def products(*, key=("k",), nullable=False, unique_driver=False):
    tables = (
        Table("t", (Column("i", "Int64", not unique_driver), Column("v", "Int64", True)),
              (UniqueKey(("i",), False),) if unique_driver else ()),
        Table("s", (Column("k", "Int64", nullable), Column("w", "Int64", True)),
              (UniqueKey(key, False),) if key else ()),
    )
    scans = tuple(Scan(t.name, t.name, tuple(ScanColumn(c.name, c.name) for c in t.columns), None, None)
                  for t in tables)
    cross = Join("cross", "t", "s", "cross", (), boolean(True))
    condition = Filter("rows", "cross", Expr("eq", (col("k"), col("i"))))
    lookup = Join("rows", "t", "s", "inner", (JoinKey("i", "k"),), boolean(True))
    mean = AggregateTrait("w", "avg", "mean", "Double", True, False, False, INTEGRAL_DOUBLE_AVERAGE_STATE)
    group = Aggregate("avg", "rows", (), (mean,), "undefined", False)
    return tuple(Snapshot(tables, Plan((*scans, *body, group), "avg", ("mean",), ()),
                          semantic_mode=BINARY64_SEMANTIC_MODE) for body in ((cross, condition), (lookup,)))


def shared_mean(rewrite, *, copy=False):
    """Push filter equalities below and above the same grouped AVG."""
    snapshot = products()[rewrite]
    group = replace(snapshot.plan.nodes[-1], keys=("i", "v"))
    nodes = [*snapshot.plan.nodes[:-1], group]
    if copy:
        nodes.append(replace(group, id="copy"))
    for arm in ("l", "r"):
        source = "copy" if copy and arm == "r" else group.id
        columns = tuple(Projection(arm + k, col(k)) for k in ("i", "v", "mean"))
        nodes.append(Project(arm, source, columns, True))
    if rewrite:
        nodes.append(Join("result", "l", "r", "inner", (JoinKey("lv", "rv"),), boolean(True)))
    else:
        nodes.append(Join("pairs", "l", "r", "cross", (), boolean(True)))
        nodes.append(Filter("result", "pairs", Expr("eq", (col("lv"), col("rv")))))
    return replace(snapshot, plan=Plan(tuple(nodes), "result", ("li", "ri", "lmean", "rmean"), ()))


class ProductReductionTest(unittest.TestCase):
    def assertRejected(self, left, right):
        for a, b in ((left, right), (right, left)):
            self.assertIsNone(product_reduction_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18))

    def test_both_directions_including_two_unique_sides(self):
        for unique in (False, True):
            left, right = products(unique_driver=unique)
            for a, b in ((left, right), (right, left)):
                self.assertEqual(product_reduction_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18), "bag")
                proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
                self.assertEqual(proof.proof_method, "logical_product_reduction")

    def test_missing_or_incomplete_key(self):
        for key in ((), ("k", "w"), ("w",)):
            self.assertRejected(*products(key=key))

    def test_self_join_of_one_shared_mean(self):
        left, right = shared_mean(False), shared_mean(True)
        for a, b in ((left, right), (right, left)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_product_reduction")
        self.assertRejected(left, shared_mean(True, copy=True))
        self.assertRejected(left, change(right, "result", keys=(JoinKey("li", "ri"),)))
        self.assertRejected(left, change(right, "result", keys=(JoinKey("lv", "rv", True),)))
        self.assertRejected(left, change(right, "rows", predicate=boolean(False)))
        mean = right.plan.node_map()["avg"].aggregates[0]
        self.assertRejected(left, change(right, "avg", aggregates=(replace(mean, input="v"),)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_shared_mean_against_explicit_rows(self):
        left, right = shared_mean(False), shared_mean(True)
        wrong = change(right, "result", keys=(JoinKey("lv", "rv", True),))
        for other, expected in ((right, "VERIFIED_BOUNDED"), (wrong, "COUNTEREXAMPLE")):
            problem = build_logical_kernel_problem_for_tests(left, other, 1, 10000)
            self.assertEqual(solve(problem, SOLVER, 1, 10000).status, expected)

    def test_pruning_below_shared_mean_keeps_the_driver_and_actual_measure(self):
        left, right = shared_mean(False), shared_mean(True)
        t, s = left.tables
        tables = (replace(t, columns=(*t.columns, Column("extra", "Int64", True))),
                  replace(s, columns=(*s.columns, Column("spare", "Int64", True))))
        left, right = replace(left, tables=tables), replace(right, tables=tables)
        read = left.plan.node_map()["s"]
        left = change(left, "s", columns=(*read.columns, ScanColumn("spare", "spare")))
        aliases = Project("aliases", "rows", tuple(Projection(k, col(k)) for k in ("i", "v")) +
                          (Projection("measure", col("w")),), False)
        group = left.plan.node_map()["avg"]
        left = change(left, "avg", input=aliases.id, aggregates=(replace(group.aggregates[0], input="measure"),))
        left = replace(left, plan=replace(left.plan, nodes=(*left.plan.nodes, aliases)))
        for a, b in ((left, right), (right, left)):
            self.assertEqual(product_reduction_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18), "bag")

        # A same-named output can still read a different stored column.
        wrong = change(right, "s", columns=(read.columns[0], ScanColumn("spare", "w")))
        self.assertRejected(left, wrong)
        changed = (*aliases.columns[:2], Projection("measure", col("spare")))
        self.assertRejected(change(left, "aliases", columns=changed), right)
        driver = left.plan.node_map()["t"]
        self.assertRejected(change(left, "t", columns=(*driver.columns, ScanColumn("extra", "extra"))), right)

    def test_shared_rows_must_feed_only_groups(self):
        def append(snapshot, *nodes):
            return replace(snapshot, plan=replace(snapshot.plan, nodes=(*snapshot.plan.nodes, *nodes), root=nodes[-1].id))

        def two_groups(snapshot):
            second = replace(snapshot.plan.nodes[-1], id="other", keys=("i",))
            union = UnionAll("both", (UnionInput("avg", ("mean",)), UnionInput("other", ("mean",))), ("mean",), False)
            return ValidatedPlan(append(snapshot, second, union))

        left, right = products()
        self.assertEqual(product_reduction_observation(two_groups(left), two_groups(right), 10**18), "bag")
        # A second consumer of the same stream could choose its driving
        # side using the key facts available only after the rewrite.
        use = Join("probe", "avg", "rows", "cross", (), boolean(True))
        self.assertRejected(append(left, use), append(right, use))

    def test_predicates_keys_and_aggregate_arguments_must_agree(self):
        left, right = products()
        mean = right.plan.nodes[-1].aggregates[0]
        for altered in (
            change(right, "rows", predicate=boolean(False)),
            change(right, "rows", keys=(JoinKey("v", "k"),)),
            change(right, "avg", aggregates=(replace(mean, input="v"),)),
            change(right, "t", predicate=boolean(False)),
        ):
            self.assertRejected(left, altered)
        # A match buried under another AND cannot prevent a seed swap.
        eq = left.plan.node_map()["rows"].predicate
        nested = Expr("and", (boolean(True), Expr("and", (eq, boolean(True)))))
        self.assertRejected(change(left, "rows", predicate=nested), right)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_full_kernel_and_changed_measure(self):
        left, right = products()
        mean = right.plan.nodes[-1].aggregates[0]
        wrong = change(right, "avg", aggregates=(replace(mean, input="v"),))
        for other, expected in ((right, "VERIFIED_BOUNDED"), (wrong, "COUNTEREXAMPLE")):
            problem = build_logical_kernel_problem_for_tests(left, other, 1, 10000)
            self.assertEqual(solve(problem, SOLVER, 1, 10000).status, expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_live_rows_in_order_across_encodings(self):
        # Compare actual inputs to AVG, ignoring absent slots. Allow duplicates,
        # NULL probes and arbitrary storage order in the two-row database.
        for compact in (False, True):
            for mode in ("baseline", "factored"):
                self.assertEqual(self.stream_mismatch(products(), compact, mode), "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_rebased_product_can_have_the_same_bag_in_a_different_order(self):
        # The delayed planner only admits non-null keys and swaps the
        # scans. The inner join can still compact on the nullable right
        # key. The same two matches can now arrive in opposite orders.
        pair = products(unique_driver=True, nullable=True)
        self.assertRejected(*pair)
        self.assertEqual(self.stream_mismatch(pair, True, "factored"), "sat")

    def stream_mismatch(self, pair, compact, mode):
        left, right = pair
        script = smt.Script()
        db = relation.Database(left, 2, script, logical_key_compaction=compact)
        scalar = Encoder(script)
        source = relation.Evaluator(left, db, scalar)
        a = source._filter(left.plan.node_map()["rows"], encoding=mode).certain()
        b = relation.Evaluator(right, db, scalar).node("rows").certain()
        equal = relation.sequence_equal(replace(a, sequence=True), replace(b, sequence=True), scalar)
        script.assert_term(smt.not_(equal))
        result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                timeout=30, check=True)
        return result.stdout.strip()
