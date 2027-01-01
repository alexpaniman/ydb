"""Cross-check peer choices and the ownership premise with the row evaluator."""

from dataclasses import replace
from itertools import product
import math
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import aggregate, floating, ir, smt, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_congruence import endpoint_proof
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_folding import fold_endpoint
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value
from .test_join import SOLVER
from .test_join_lifting import LARGE, TRUE, column, exists_pair
from .test_physical_congruence import decimal_join, phased_double, stage


def _shuffle(name, source, target, port, key):
    return ir.StageEdge(name, source, target, 0, 0, port, "hash_shuffle", keys=(key,),
                        hash_function="HashV2", use_spilling=False)


def staged_exists():
    before, after = exists_pair("Float", safe=True)
    a, copy, group, b, pairs, node = after.plan.nodes
    left, right = before.tables
    right = replace(right, columns=(*right.columns, ir.Column("unrelated", "Float", False)))
    before, after = (replace(p, tables=(left, right)) for p in (before, after))
    b = replace(b, columns=(*b.columns, ir.ScanColumn("unrelated", "extra")))
    partial = replace(group, id="partial", phase="intermediate")
    final = replace(group, input=partial.id, phase="final")
    stages = (
        stage("probe", (a.id,), storage="column"), stage("copy", (copy.id, partial.id), storage="column"),
        stage("keys", (final.id,), (partial.id,)), stage("inner", (b.id,), storage="column"),
        stage("match", (pairs.id,), (final.id, b.id)), stage("root", (node.id,), (a.id, pairs.id)),
    )
    edges = (
        _shuffle("domain", "copy", "keys", 0, "d"),
        ir.StageEdge("owners", "keys", "match", 0, 0, 0, "map"),
        ir.StageEdge("values", "inner", "match", 0, 0, 1, "broadcast"),
        _shuffle("outer", "probe", "root", 0, "a"), _shuffle("hits", "match", "root", 1, "d"),
    )
    plan = replace(after.plan, nodes=(a, copy, partial, final, b, pairs, node))
    return before, replace(after, plan=plan, stage_graph=ir.StageGraph("root", stages, edges))


def payload(dtype, number):
    return Value(dtype, smt.bool_value(number is None), floating.exact_bits(0. if number is None else number, dtype))


def winners(trait, inputs):
    """Enumerate all tied-payload choices at one local or final reduction."""
    guards = tuple(smt.not_(v.is_null) for v in inputs)
    return {aggregate.floating_extremum(trait, inputs, guards, smt.int_value(i)) for i in range(len(inputs))}


class PeerSelectionTest(unittest.TestCase):
    def test_selecting_any_winner_survives_either_split_of_three_rows(self):
        for dtype, op in product(("Float", "Double"), ("min", "max")):
            before, after = phased_double(op, dtype)
            proof = endpoint_proof(ValidatedPlan(before), ValidatedPlan(after), LARGE)
            self.assertEqual(proof.children[1].rule, "group_peer_selection")
            _, partial, final = after.plan.nodes
            sample = tuple(payload(dtype, n) for n in (None, 0., -0., -math.inf, math.inf, math.nan, -math.nan))
            for items in product(sample, repeat=3):
                direct = winners(before.plan.nodes[-1].aggregates[0], items)
                for split in (1, 2):
                    parts = [winners(partial.aggregates[0], xs) for xs in (items[:split], items[split:])]
                    actual = set().union(*(winners(final.aggregates[0], pair) for pair in product(*parts)))
                    self.assertEqual(actual, direct, (dtype, op, split, items))

    def test_crossed_reduction_and_arithmetic_do_not_inherit_the_certificate(self):
        for dtype in ("Float", "Double"):
            before, after = phased_double("min", dtype)
            *source, final = after.plan.nodes
            wrong = replace(final, aggregates=(replace(final.aggregates[0], function="max"),))
            changed = replace(after, plan=replace(after.plan, nodes=(*source, wrong)))
            self.assertIsNone(endpoint_proof(ValidatedPlan(before), ValidatedPlan(changed), LARGE))
            _, maximum = phased_double("max", dtype)
            self.assertIsNone(endpoint_proof(ValidatedPlan(before), ValidatedPlan(maximum), LARGE))
        for op in ("sum", "avg"):
            self.assertIsNone(endpoint_proof(*map(ValidatedPlan, phased_double(op)), LARGE))

    def test_only_required_conjuncts_and_the_same_width_prove_ownership(self):
        test = ir.Expr("eq", (column("R.k"), column("L.k")), null_safe=True)
        for types, op in product((("Float", "Double"), ("Float", "Float"), ("Double", "Double")), ("and", "or")):
            _, snapshot = decimal_join("inner", types, ("hash_shuffle", "hash_shuffle"), nullable=False)
            *sides, join = snapshot.plan.nodes
            join = replace(join, keys=(), predicate=ir.Expr(op, (TRUE, test)))
            plan = replace(snapshot.plan, nodes=(*sides, join))
            staged = ValidatedPlan(replace(snapshot, plan=plan, semantic_mode=ir.BINARY64_SEMANTIC_MODE))
            folded = fold_endpoint(staged.snapshot, staged.schemas, row_bound=LARGE)
            with self.subTest(types=types, op=op):
                self.assertEqual(folded is not None, op == "and" and types[0] == types[1])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_domain_recheck_keeps_both_routing_and_null_tests(self):
        before, after = staged_exists()
        proof = endpoint_proof(ValidatedPlan(before), ValidatedPlan(after), LARGE)
        placement, semantics = proof.children
        self.assertEqual(semantics.rule, "existence_join")
        self.assertEqual([dict(s.facts)["strategy"] for s in placement.children
                          if s.rule == "distributed_join_ownership"], ["broadcast", "hash"])
        # A match has d = b, so either can route the hit. Only the
        # independent payload can send it to a different task.
        for key in ("d", "b", "extra"):
            graph = after.stage_graph
            route = replace(graph.edges[-1], keys=(key,))
            changed = replace(after, stage_graph=replace(graph, edges=(*graph.edges[:-1], route)))
            if key == "extra":
                self.assertIsNone(endpoint_proof(ValidatedPlan(before), ValidatedPlan(changed), LARGE))
            problem = verify.build_problem(before, changed, 1, 5000, explicit_rows=True)
            if key == "extra":
                tables = {"L": [{"x": None}], "R": [{"x": None, "unrelated": {"bits": "00000001"}}]}
                result = verify.replay_input(problem, SOLVER, tables)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertEqual(result.witness_routing, "dq_hash_v2_two_tasks")
            else:
                self.assertEqual(verify.solve(problem, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
        *prefix, probe = after.plan.nodes
        wrong = replace(probe, predicate=replace(probe.predicate, null_safe=False))
        changed = replace(after, plan=replace(after.plan, nodes=(*prefix, wrong)))
        self.assertIsNone(endpoint_proof(ValidatedPlan(before), ValidatedPlan(changed), LARGE))
        problem = verify.build_problem(before, changed, 1, 5000, explicit_rows=True)
        self.assertEqual(verify.solve(problem, SOLVER, 1, 5000).status, "COUNTEREXAMPLE")
