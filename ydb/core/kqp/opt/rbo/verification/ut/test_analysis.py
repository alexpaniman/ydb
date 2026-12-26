"""Plan facts are immutable and shared; symbolic evaluation state is not."""

import unittest
from dataclasses import FrozenInstanceError, replace
from unittest.mock import patch

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import analysis, relation, smt, stages, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Limit, Plan, Project, Projection, Scan, ScanColumn,
    Snapshot, Sort, SortOrder, Stage, StageEdge, StageGraph, StageOutput, Table, UnionAll, UnionInput,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder


def _snapshot(*, staged=False):
    scan = Scan("scan", "A", (ScanColumn("k", "a.k"),), None, None)
    predicate = Expr("literal", value=True, result_type="Bool", nullable=False)
    plan = Plan((scan, Filter("filter", "scan", predicate)), "filter", ("a.k",), ())
    graph = None
    if staged:
        graph = StageGraph("result", (
            Stage("source", ("scan",), (), (StageOutput(0, "scan"),), "row"),
            Stage("result", ("filter",), ("scan",), (StageOutput(0, "filter"),), None),
        ), (StageEdge("edge", "source", "result", 0, 0, 0, "map"),))
    return Snapshot((Table("A", (Column("k", "Int64", False),), ()),), plan, graph)


def _rank_project(sort):
    rank = Expr("window_rank", result_type="Uint64", nullable=False, partition_by=(),
                window_name="r", execution_order=0, order_by=sort.order, window_frame="rows_unbounded_preceding_current_row")
    return Project("rank", sort.id, (Projection("a.k", Expr("column", column="a.k")), Projection("r", rank)), False)


class AnalyzedPlanTest(unittest.TestCase):
    def test_logical_result_order_matches_evaluated_bags_and_sequences(self):
        base = _snapshot()
        scan, keep = base.plan.nodes
        x = "a.k"
        sort = Sort("sorted", scan.id, (SortOrder(x, True, True),), None, "undefined")
        count = Expr("literal", result_type="Uint64", nullable=False, value=1)
        union = UnionAll("union", (UnionInput(scan.id, (x,)), UnionInput(scan.id, (x,))), (x,), True)
        window = _rank_project(sort)
        group = Aggregate("group", sort.id, (x,), (), "undefined", False)
        cases = (
            ((scan, keep), x, False),
            ((scan, union), x, True),
            ((scan, replace(union, ordered=False)), x, False),
            ((scan, sort, replace(keep, input=sort.id)), x, True),
            ((scan, sort, group), x, False),
            ((scan, sort, window), "r", False),
        )
        for nodes, output, ordered in cases:
            for bound in (0, 2):
                limit = Limit("take", nodes[-1].id, count, None, "undefined")
                plan = Plan((*nodes, limit), limit.id, (output,), ())
                snapshot = replace(base, plan=plan)
                with self.subTest(root=nodes[-1], bound=bound):
                    facts = analysis.analyze_snapshot(snapshot)
                    script = smt.Script()
                    evaluated = relation.Evaluator(snapshot, relation.Database(snapshot, bound, script),
                                                   Encoder(script), _context=facts).root()
                    self.assertEqual(evaluated.sequence, ordered)
                    self.assertEqual(facts.logical_result_ordered(), evaluated.sequence)
                    self.assertFalse(analysis.analyze_snapshot(replace(snapshot, unordered_result=True)).logical_result_ordered())
        with self.assertRaisesRegex(analysis.AnalysisError, "logical snapshot"):
            analysis.analyze_snapshot(_snapshot(staged=True)).logical_result_ordered()

    def test_separate_aggregate_observation_needs_no_symbolic_rows(self):
        base = _snapshot()
        scan = base.plan.nodes[0]
        group = Aggregate("groups", scan.id, ("a.k",), (), "undefined", False)
        anchor = replace(base, plan=Plan((scan, group), group.id, base.plan.output, ()))
        # A separate anchor specifies how the pair is observed. Its grouping
        # and its rows contribute nothing to the equivalence obligation.
        with patch.object(verify, "Database", side_effect=AssertionError("allocated input rows")):
            problem = verify.build_transformation_pair_problem(
                base, replace(base, plan=replace(base.plan, nodes=(scan,), root=scan.id)),
                10**18, observation_snapshot=anchor)
        self.assertEqual((problem.observation_kind, problem.proof_method), ("bag", "logical_bag_congruence"))

    def test_limit_branches_after_rank_cannot_reuse_the_pre_window_sort(self):
        base = _snapshot()
        scan = base.plan.nodes[0]
        sort = Sort("sorted", scan.id, (SortOrder("a.k", True, True),), None, "undefined")
        rank = _rank_project(sort)
        alias = Project("alias", rank.id, (Projection("k", Expr("column", column="a.k")),), True)
        count = Expr("literal", result_type="Uint64", nullable=False, value=1)
        left, right = (Limit(label, alias.id, count, None, "undefined") for label in ("left", "right"))
        union = UnionAll("both", (UnionInput(left.id, ("k",)), UnionInput(right.id, ("k",))), ("k",), False)
        branches = replace(base, plan=Plan((scan, sort, rank, alias, left, right, union), union.id, ("k",), ()))
        shared = replace(branches, plan=replace(branches.plan, nodes=(
            scan, sort, rank, alias, left, replace(union, inputs=(union.inputs[0], union.inputs[0])))))
        with self.assertRaisesRegex(verify.VerificationError, "correlated fan-out"):
            verify.build_transformation_pair_problem(branches, shared, 2, observation_snapshot=branches)
        # A fresh Sort after rank supplies an order shared by both Takes.
        ordered = replace(sort, id="restored", input=alias.id, order=(SortOrder("k", True, True),))
        restored = replace(branches, plan=replace(branches.plan, nodes=(
            scan, sort, rank, alias, ordered, replace(left, input=ordered.id), replace(right, input=ordered.id), union)))
        analysis.analyze_snapshot(restored)

    def test_limit_fanout_ignores_only_cardinality_certified_takes(self):
        base = _snapshot()

        def literal(value):
            return Expr("literal", value=value, result_type="Uint64", nullable=False)
        aggregate = Aggregate("aggregate", "scan", (), (
            AggregateTrait("a.k", "count", "n", "Uint64", False, False, False),
        ), "undefined", False)
        for grouped in (False, True):
            for count in (0, 1, 2):
                producer = replace(aggregate, keys=("a.k",) if grouped else ())
                plan = Plan((
                    base.plan.nodes[0], producer,
                    Limit("left", producer.id, literal(count), None, "undefined"),
                    Limit("right", producer.id, literal(count), None, "undefined"),
                    UnionAll("union", (UnionInput("left", ("n",)), UnionInput("right", ("n",))),
                             ("n",), False),
                ), "union", ("n",), ())
                snapshot = replace(base, plan=plan)
                with self.subTest(grouped=grouped, count=count):
                    if grouped and count:
                        with self.assertRaisesRegex(analysis.AnalysisError, "correlated fan-out"):
                            analysis.analyze_snapshot(snapshot)
                    else:
                        analysis.analyze_snapshot(snapshot)
                        problem = verify.build_logical_kernel_problem_for_tests(snapshot, snapshot, 2)
                        self.assertIsNotNone(problem.semantic_mismatch)

        # A global aggregate emits one row per producer task, not one overall.
        # Broadcasting both rows to one task cannot certify its LIMIT 1.
        plan = Plan((
            base.plan.nodes[0], aggregate,
            Limit("right", "aggregate", literal(1), None, "undefined"),
        ), "right", ("n",), ())
        graph = StageGraph("result", (
            Stage("source", ("scan",), (), (StageOutput(0, "scan"),), "row"),
            Stage("groups", ("aggregate",), ("scan",), (StageOutput(0, "aggregate"),), None),
            Stage("result", ("right",), ("aggregate",), (StageOutput(0, "right"),), None),
        ), (
            StageEdge("aggregate_input", "source", "groups", 0, 0, 0, "map"),
            StageEdge("copied_input", "groups", "result", 0, 0, 0, "broadcast"),
        ))
        snapshot = Snapshot((Table("A", (Column("k", "Uint64", False),), ()),), plan, graph)
        analysis.validate_snapshot(snapshot)
        self.assertNotIn("right", analysis._order_insensitive_limits(snapshot, plan.node_map()))
        wide = replace(plan, nodes=tuple(
            replace(node, count=literal(2)) if node.id == "right" else node for node in plan.nodes
        ))
        snapshot = replace(snapshot, plan=wide)
        analysis.validate_snapshot(snapshot)
        self.assertIn("right", analysis._order_insensitive_limits(snapshot, wide.node_map()))

    def test_root_schema_mismatch_precedes_relational_fanout_rejection(self):
        base = _snapshot()
        count = Expr("literal", value=1, result_type="Uint64", nullable=False)
        fanout = replace(base, plan=Plan((
            base.plan.nodes[0],
            Limit("left", "scan", count, None, "undefined"),
            Limit("right", "scan", count, None, "undefined"),
            UnionAll("union", (
                UnionInput("left", ("a.k",)),
                UnionInput("right", ("a.k",)),
            ), ("a.k",), False),
        ), "union", ("a.k",), ()))
        # Both snapshots pass strict IR/schema validation. Relational fanout is
        # unsupported, but must not hide a directly observable schema mismatch.
        self.assertEqual(analysis.validate_snapshot(fanout)["union"]["a.k"].type, "Int64")
        mutations = (
            ("type", Expr("literal", value=True, result_type="Bool", nullable=False)),
            ("nullability", Expr("null", result_type="Int64", nullable=True)),
        )
        for difference, expression in mutations:
            project = Project("project", base.plan.root,
                              (Projection("a.k", expression),), False)
            changed = replace(base, plan=replace(
                base.plan, nodes=base.plan.nodes + (project,), root="project"))
            for before, after in ((fanout, changed), (changed, fanout)):
                with self.subTest(difference=difference, fanout_before=before is fanout):
                    with self.assertRaisesRegex(verify.SchemaMismatch, difference):
                        verify.build_logical_kernel_problem_for_tests(before, after, 1)
        with self.assertRaisesRegex(verify.VerificationError, "correlated fan-out"):
            verify.build_logical_kernel_problem_for_tests(fanout, base, 1)

    def test_problem_validates_each_side_once(self):
        before, after = _snapshot(), _snapshot(staged=True)
        with patch.object(analysis, "validate_snapshot", wraps=analysis.validate_snapshot) as validate:
            verify.build_problem(before, after, 1)
        self.assertEqual(validate.call_count, 2)

    def test_separate_observation_is_validated_once_and_does_not_constrain_the_input(self):
        before, after = _snapshot(), _snapshot()
        scan, keep = before.plan.nodes
        discard = replace(keep, predicate=replace(keep.predicate, value=False))
        anchor = replace(before, plan=replace(before.plan, nodes=(scan, discard)))
        with patch.object(analysis, "validate_snapshot", wraps=analysis.validate_snapshot) as validate:
            problem = verify.build_transformation_pair_problem(
                before, after, 1, observation_snapshot=anchor, explicit_rows=True)
        self.assertEqual([call.args[0] for call in validate.call_args_list], [before, after, anchor])
        reference = verify.build_transformation_pair_problem(
            before, after, 1, observation_snapshot=before, explicit_rows=True)
        self.assertEqual(problem.formula(), reference.formula())

    def test_endpoint_and_pair_reject_contradictory_evaluation_modes(self):
        logical, staged = _snapshot(), _snapshot(staged=True)
        with self.assertRaisesRegex(verify.VerificationError, "structural-only"):
            verify.build_problem(logical, staged, 1, structural_only=True, explicit_rows=True)
        with self.assertRaisesRegex(verify.VerificationError, "structural-only"):
            verify.build_transformation_pair_problem(
                logical, logical, 1, observation_snapshot=logical, structural_only=True, explicit_rows=True)

    def test_facts_are_deeply_read_only(self):
        validated = analysis.ValidatedPlan(_snapshot())
        facts = analysis.analyze_validated(validated)
        self.assertEqual(validated.output_schema, (Column("a.k", "Int64", False),))
        self.assertEqual(facts.parents["scan"], frozenset(("filter",)))
        for mapping in (facts.nodes, facts.schemas, facts.schemas["scan"], facts.parents,
                        facts.subplans_by_consumer, facts.subplan_outer_binds, facts.project_effects):
            with self.subTest(mapping=mapping), self.assertRaises(TypeError):
                mapping["injected"] = None

    def test_project_effects_are_immutable_and_shared_without_discharging_totality(self):
        base = _snapshot()
        project = Project("project", "filter", (
            Projection("a.k", Expr("column", column="a.k"), error_on_null=True, require_total=True),
        ), False)
        snapshot = replace(
            base,
            tables=(Table("A", (Column("k", "String", True),), ()),),
            plan=replace(base.plan, nodes=base.plan.nodes + (project,), root=project.id),
        )
        with patch.object(analysis, "project_effects", wraps=analysis.project_effects) as classify:
            facts = analysis.analyze_snapshot(snapshot)
            effects = facts.project_effects[project.id]
            self.assertEqual(effects.totality, analysis.TotalityChecks(("a.k",), ()))
            self.assertEqual(effects.null_error_sources, ("a.k",))
            with self.assertRaises(FrozenInstanceError):
                effects.totality = None
            for _ in range(2):
                script = smt.Script()
                evaluator = relation.Evaluator(snapshot, relation.Database(snapshot, 1, script),
                                               Encoder(script), _context=facts)
                with self.assertRaisesRegex(relation.RelationError, "mandatory totality observer"):
                    evaluator.root()
            self.assertEqual(classify.call_count, 1)

    def test_cardinality_check_has_one_owner(self):
        guarded = Projection("out", Expr("column", column="k"), require_at_most_one="n")
        node = Project("p", "input", (guarded,), False)
        guarded_input = analysis.project_effects(node)
        self.assertEqual(guarded_input.totality, analysis.TotalityChecks((), ("n",)))
        self.assertFalse(guarded_input.has_errors)
        demanded = analysis.project_effects(node, demanded=True)
        self.assertIsNone(demanded.totality)
        self.assertTrue(demanded.has_errors)
        self.assertEqual(demanded.demanded_count, "n")

        # A certificate for a single count cannot erase the second count.
        extra = replace(guarded, output="other", require_at_most_one="m")
        two = replace(node, columns=(guarded, extra))
        self.assertEqual(analysis.project_effects(two).totality.scalar_counts, ("m", "n"))
        with self.assertRaisesRegex(analysis.AnalysisError, "one scalar count"):
            analysis.project_effects(two, demanded=True)

    def test_reuse_does_not_share_evaluation_caches(self):
        snapshot = _snapshot()
        facts = analysis.analyze_snapshot(snapshot)
        script = smt.Script()
        database = relation.Database(snapshot, 1, script)
        evaluators = tuple(relation.Evaluator(snapshot, database, Encoder(script), _context=facts)
                           for _ in range(2))
        evaluators[0].root()
        self.assertEqual(evaluators[1].cache, {})
        self.assertIs(evaluators[0].schemas, evaluators[1].schemas)
        with self.assertRaisesRegex(relation.RelationError, "one snapshot"):
            relation.Evaluator(replace(snapshot), database, Encoder(script), _context=facts)

    def test_all_stage_tasks_share_one_validation(self):
        snapshot = _snapshot(staged=True)
        script = smt.Script()
        database = relation.Database(snapshot, 1, script)
        with patch.object(analysis, "validate_snapshot", wraps=analysis.validate_snapshot) as validate:
            evaluator = stages.Evaluator(snapshot, database, Encoder(script), stages.Router(script))
            evaluator.root()
        self.assertEqual(validate.call_count, 1)
        self.assertEqual(evaluator.task_counts, {"source": 2, "result": 2})
        with self.assertRaisesRegex(stages.StageError, "one snapshot"):
            stages.Evaluator(replace(snapshot), database, Encoder(script), stages.Router(script),
                             _context=evaluator._context)
