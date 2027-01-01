"""Independent errors and joint output values of several scalar lookups."""

from dataclasses import replace
import unittest

from native_adapter.scalar_timing import verify_timing
from rbo_verifier import guard_probe, verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.bundle import build_bundle_problem
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Expr, Filter, Join, JoinKey, Limit, Project, Projection, ScalarSubplan, Scan,
    ScanColumn, Stage, StageEdge, StageOutput, SubplanOutput, UniqueKey,
)
from rbo_verifier.physical_congruence import proves_endpoint
from rbo_verifier.outcomes import GuardKind, ScalarGuard
from rbo_verifier.physical_scalar import returned_join_guards, witness_bound
from rbo_verifier.returned_scalars import guard_reduction, returned_scalars

from .test_keyed_scalar import ONE, SOLVER, TRUE, change, col, pair, physical_lookup


def mixed(*, domain=True, key="p"):
    """Return one correlated scalar and one global scalar from the probe table."""
    before, after = pair(output=True, domain=domain)
    source = Scan("other", "P", (ScanColumn("z", "x"),), None, None)
    zero = Expr("literal", result_type="Int64", value=0, nullable=False)
    lookup = Filter("selected", source.id, Expr("gt", (col("x"), zero)))
    scalar = ScalarSubplan("g", lookup.id, SubplanOutput("x", "Int64", False), ("use",))
    count = AggregateTrait("x", "count", "rows", "Uint64", False, False, False)
    minimum = AggregateTrait("x", "min", "minimum", "Int64", True, False, False)
    group = Aggregate("global", lookup.id, (), (count, minimum), "undefined", False)
    checked = Project("guard", group.id, (Projection("rows", col("rows")),
                                          Projection("g", col("minimum"), require_at_most_one="rows")), False)
    cross = Join("both", "attach", checked.id, "cross", (), TRUE)
    columns = (Projection("key", col(key)), Projection("a", col("s")), Projection("b", col("g")))

    def extend(snapshot, inputs, extra, calls):
        project = Project("use", inputs, columns, False)
        plan = snapshot.plan
        nodes = (*plan.nodes[:-1], source, lookup, *extra, project)
        return replace(snapshot, plan=replace(plan, nodes=nodes, subplans=(*plan.subplans, *calls),
                                              output=("key", "a", "b")))

    return extend(before, "probe", (), (scalar,)), extend(after, cross.id, (group, checked, cross), ())


def routed(*, shuffle=False, same_table=True):
    """Attach the keyed scalar first, then cross with a global scalar on the left."""
    initial, logical = mixed(domain=False)
    _, final = physical_lookup(output=True)
    *first, attach, _ = final.plan.nodes
    *_, source, lookup, group, checked, both, out = logical.plan.nodes
    partial = replace(group, id="part", phase="intermediate",
                      aggregates=tuple(replace(t, output=t.output + "1", output_nullable=False) for t in group.aggregates))
    group = replace(group, input=partial.id, phase="final", aggregates=(
        replace(group.aggregates[0], input="rows1", function="sum"),
        replace(group.aggregates[1], input="minimum1")))
    both = replace(both, left=checked.id, right=attach.id)
    nodes = (*first, attach, source, lookup, partial, group, checked, both, out)
    *sources, join = final.stage_graph.stages
    stages = (*sources, replace(join, nodes=(attach.id,), outputs=(StageOutput(0, attach.id),)),
              Stage("scan", (source.id, lookup.id, partial.id), (), (StageOutput(0, partial.id),), "column"),
              Stage("global", (group.id, checked.id), (partial.id,), (StageOutput(0, checked.id),), None),
              Stage("last", (both.id, out.id), (checked.id, attach.id), (StageOutput(0, out.id),), None))
    gather, left, right = final.stage_graph.edges
    if shuffle:
        left = replace(left, kind="hash_shuffle", keys=("p",), hash_function="HashV2", use_spilling=False)
        right = replace(right, kind="map")
    edges = (gather, left, right,
             StageEdge("gather", "scan", "global", 0, 0, 0, "union_all", parallel=False),
             StageEdge("map", "global", "last", 0, 0, 0, "map"),
             StageEdge("broadcast", "root", "last", 0, 0, 1, "broadcast"))
    graph = replace(final.stage_graph, root_stage="last", stages=stages, edges=edges,
                    native_block_joins=frozenset((attach.id, both.id)))
    final = replace(final, plan=replace(logical.plan, nodes=nodes), stage_graph=graph)
    if not same_table:
        return initial, final

    def shared(s):
        probe, other = s.tables
        table = replace(probe, columns=(*probe.columns, other.columns[1]))
        return change(replace(s, tables=(table,)), "lookup", table=table.name,
                      columns=(ScanColumn("p", "k"), ScanColumn("v", "v")))
    return shared(initial), shared(final)


def compare(a, b, bound=10**18):
    return returned_scalars(ValidatedPlan(a), ValidatedPlan(b), bound, (a, b))


def explicit(a, b, rows=None):
    problem = verify.build_transformation_pair_problem(a, b, 2, 10000, observation_snapshot=a, explicit_rows=True)
    if rows is not None:
        return verify.replay_input(problem, SOLVER, rows, timeout_ms=10000)
    return verify.solve(problem, SOLVER, 2, 10000)


class ReturnedScalarTests(unittest.TestCase):
    def test_returned_checks_have_distinct_consumers_and_counts(self):
        a, b = mixed(domain=False)
        for left, right, side in ((a, b, "after"), (b, a, "before")):
            with self.subTest(side=side):
                result = verify_timing(left, right, a, 10**18, SOLVER, 5000, 5000, "consumer", structural_only=True)
                self.assertEqual(result["proof_method"], "scalar_demand_congruence")
                self.assertEqual(result["status"], "VERIFIED_BOUNDED_CONDITIONAL")
                for mode in ("producer", "independent"):
                    result = verify_timing(left, right, a, 2, SOLVER, 5000, 5000, mode)
                    self.assertEqual(result["status"], "COUNTEREXAMPLE_CONDITIONAL")
                    self.assertEqual(result["witness_error_side"], side)
                    checks = {g["node"]: g for g in result["guards"]}
                    # The global count can fail only when P has at least
                    # two rows, in which case both plans must fail.
                    self.assertFalse(checks["guard"]["count_exceeded"])
                    self.assertTrue(checks["checked"]["count_exceeded"])
                    self.assertFalse(checks["checked"]["failing_group_consumed"])
                    if mode == "independent":
                        self.assertEqual(checks["checked"]["timing"], "producer")

    def test_consumer_proof_checks_each_failure_and_joint_result(self):
        a, b = mixed(domain=False)
        k, x, y = b.plan.node_map()["use"].columns
        swapped = change(b, "use", columns=(k, replace(x, expression=y.expression), replace(y, expression=x.expression)))
        for changed in (swapped, change(b, "selected", predicate=replace(TRUE, value=False)),
                        change(b, "attach", keys=(JoinKey("z", "k"),))):
            proof = verify_timing(a, changed, a, 10**18, SOLVER, 5000, 5000, "consumer", structural_only=True)
            self.assertIsNone(proof)
            result = verify_timing(a, changed, a, 2, SOLVER, 5000, 5000, "consumer")
            self.assertEqual(result["status"], "COUNTEREXAMPLE_CONDITIONAL")
            if changed is swapped:
                self.assertIsNone(result["witness_error_side"])
            else:
                self.assertIn(result["witness_error_side"], {"before", "after"})

        # Matching the marginal results on a field which does not
        # determine the scalar does not justify pairing those results.
        original, candidate = mixed(domain=False, key="z")
        proof = verify_timing(original, candidate, original, 10**18, SOLVER, 5000, 5000, "consumer", structural_only=True)
        self.assertIsNone(proof)

    def test_returned_scalars_on_both_sides_of_block_joins(self):
        for shuffle in (False, True):
            a, b = routed(shuffle=shuffle)
            self.assertEqual(returned_join_guards(b, b.plan.node_map()), {"guard", "checked"})
            self.assertTrue(proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), 10**18))
            check = build_bundle_problem(((a, b),), 2, 10000)
            self.assertIsNone(check.proof_method)
            self.assertEqual(verify.solve(check, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")
            wrong = change(b, "attach", keys=(JoinKey("z", "k"),))
            self.assertFalse(proves_endpoint(ValidatedPlan(a), ValidatedPlan(wrong), 10**18))
            hidden = replace(b, plan=replace(b.plan, output=("key", "b")))
            self.assertEqual(returned_join_guards(hidden, hidden.plan.node_map()), {"guard"})

    def test_self_lookup_does_not_cover_filtered_out_probes(self):
        test = Expr("lt", (col("p"), replace(ONE, result_type="Int64")))
        a, b = (change(s, "probe", predicate=test) for s in routed())
        self.assertFalse(proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), 10**18))
        # A visible probe exists, but neither discarded contributor has
        # its key. Keep the global lookup at exactly one matching row.
        rows = [dict(p=7, z=1, v=None), dict(p=7, z=0, v=None), dict(p=0, z=0, v=1)]
        problem = build_bundle_problem(((a, b),), 3, 10000)
        result = verify.replay_input(problem, SOLVER, {"P": rows}, timeout_ms=10000)
        self.assertEqual(result.witness_error_side, "after")

    def test_routing_key_must_survive_the_projection(self):
        from rbo_verifier.physical_congruence import _logical_endpoint

        a, b = routed(shuffle=True)
        k, count, value = b.plan.node_map()["checked"].columns
        other = change(b, "checked", columns=(replace(k, expression=replace(ONE, result_type="Int64")), count, value))
        self.assertIsNone(_logical_endpoint(other, ValidatedPlan(other).schemas, row_bound=2))
        self.assertFalse(proves_endpoint(ValidatedPlan(a), ValidatedPlan(other), 2))
        # A different hash on the other join input is also insufficient.
        graph = b.stage_graph
        edges = tuple(replace(e, hash_function="HashV1") if e.id == "a" else e for e in graph.edges)
        other = replace(b, stage_graph=replace(graph, edges=edges))
        self.assertFalse(proves_endpoint(ValidatedPlan(a), ValidatedPlan(other), 2))

    def test_empty_probe_needs_both_join_implementations(self):
        for shuffle in (False, True):
            a, b = routed(shuffle=shuffle, same_table=False)
            self.assertEqual(witness_bound(((a, b),), 10**18), 2)
            for blocked in (None, "both", "attach"):
                graph = b.stage_graph
                graph = replace(graph, native_block_joins=graph.native_block_joins - {blocked})
                other = replace(b, stage_graph=graph)
                problem = build_bundle_problem(((a, other),), 2, 10000, use_physical_congruence=True)
                rows = {"P": [], "T": [dict(k=1, v=None)] * 2}
                result = verify.replay_input(problem, SOLVER, rows, timeout_ms=10000)
                if blocked is None:
                    self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "after"))
                else:
                    self.assertEqual(result.status, "UNKNOWN")

    def test_complete_result_and_both_lookup_errors(self):
        a, b = mixed()
        for left, right in ((a, b), (b, a)):
            proof = verify.build_transformation_pair_problem(left, right, 10**18, observation_snapshot=a)
            self.assertEqual(proof.proof_method, "logical_returned_scalars")
            self.assertEqual(explicit(left, right).status, "VERIFIED_BOUNDED")
        empty = replace(TRUE, value=False)
        for key, rows in (("body", {"P": [dict(p=7, z=0)], "T": [dict(k=7, v=None)] * 2}),
                          ("selected", {"P": [dict(p=7, z=1), dict(p=8, z=2)], "T": []})):
            lost = change(b, key, predicate=empty)
            self.assertFalse(compare(a, lost))
            result = explicit(b, lost, rows)
            self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))

    def test_probe_fields_must_determine_correlated_values(self):
        a, b = mixed(key="z")
        self.assertFalse(compare(a, b))
        tables = (replace(a.tables[0], unique_keys=(UniqueKey(("z",), False),)), a.tables[1])
        self.assertTrue(compare(replace(a, tables=tables), replace(b, tables=tables)))
        # A nullable SQL unique key can have two NULLs with different p.
        fields = tables[0].columns
        table = replace(tables[0], unique_keys=(UniqueKey(("z",), True),),
                        columns=(fields[0], replace(fields[1], nullable=True)))
        source = change(replace(a, tables=(table, tables[1])), "other", columns=(ScanColumn("p", "x"),))
        target = change(replace(b, tables=source.tables), "other", columns=(ScanColumn("p", "x"),))
        self.assertFalse(compare(source, target))

    def test_swapped_outputs_and_changed_key_are_observable(self):
        a, b = mixed()
        k, x, y = b.plan.node_map()["use"].columns
        swapped = change(b, "use", columns=(k, replace(x, expression=y.expression), replace(y, expression=x.expression)))
        wrong_key = change(b, "attach", keys=(JoinKey("z", "arg"),))
        for changed in (swapped, wrong_key):
            self.assertFalse(compare(a, changed))
            result = explicit(a, changed, {"P": [dict(p=1, z=2)], "T": [dict(k=1, v=3)]})
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertIsNone(result.witness_error_side)

    def test_unmatched_failure_survives_reduction(self):
        a, b = mixed(domain=False)
        for left, right, side in ((a, b, "after"), (b, a, "before")):
            reduced = guard_reduction(ValidatedPlan(left), ValidatedPlan(right), 10**18, (left, right))
            self.assertEqual(reduced.rows, 2)
            self.assertEqual(reduced.sites, {
                ScalarGuard(side, name, GuardKind.UNPROBED) for name in ("guard", "checked")
            })
            problem = verify.build_transformation_pair_problem(left, right, 10**18, 10000, observation_snapshot=a)
            self.assertEqual(problem.solver_row_bound, 2)
            self.assertEqual(verify.solve(problem, SOLVER, 10**18, 10000).status, "UNKNOWN")
            sample = guard_probe.prepare(left, right, a, 10**18, 10000)
            report = guard_probe.check(sample, SOLVER, 10**18, 10000)
            self.assertEqual(report["guard_example"]["failed_guards"],
                             [{"side": side, "node": "checked", "condition": "unprobed_group"}])
        # The global failure is mandatory. An unused failing group can no
        # longer affect whether this complete result raises an error.
        rows = {"P": [dict(p=1, z=2)] * 2, "T": [dict(k=7, v=None)] * 2}
        self.assertEqual(explicit(a, b, rows).status, "WITNESS_NOT_REPRODUCED")

    def test_hidden_columns_pages_and_overflow_block_the_rule(self):
        a, b = mixed()
        self.assertFalse(compare(a, b, 1 << 64))
        hidden = tuple(replace(s, plan=replace(s.plan, output=("key", "b"))) for s in (a, b))
        self.assertFalse(compare(*hidden))
        page = Limit("limit", "use", ONE, None, "undefined")
        originals = tuple(replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, page), root=page.id)) for s in (a, b))
        self.assertFalse(returned_scalars(ValidatedPlan(a), ValidatedPlan(b), 5, originals))
        self.assertIsNone(guard_reduction(ValidatedPlan(a), ValidatedPlan(b), 5, originals))
