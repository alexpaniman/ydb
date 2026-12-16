"""Independent errors and joint output values of several scalar lookups."""

from dataclasses import replace
import unittest

from offline.witness import bind_witness
from rbo_verifier import guard_probe, verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Expr, Filter, Join, JoinKey, Limit, Project, Projection, ScalarSubplan, Scan,
    ScanColumn, SubplanOutput, UniqueKey,
)
from rbo_verifier.returned_scalars import guard_reduction, returned_scalars

from .test_keyed_scalar import ONE, SOLVER, TRUE, change, col, pair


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


def compare(a, b, bound=10**18):
    return returned_scalars(ValidatedPlan(a), ValidatedPlan(b), bound, (a, b))


def explicit(a, b, rows=None):
    problem = verify.build_transformation_pair_problem(a, b, 2, 10000, observation_snapshot=a, explicit_rows=True)
    if rows is not None:
        bind_witness(problem, rows)
    return verify.solve(problem, SOLVER, 2, 10000)


class ReturnedScalarTests(unittest.TestCase):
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
            self.assertEqual(reduced.matched, {(side, "guard"), (side, "checked")})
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
        self.assertEqual(explicit(a, b, rows).status, "VERIFIED_BOUNDED")

    def test_hidden_columns_pages_and_overflow_block_the_rule(self):
        a, b = mixed()
        self.assertFalse(compare(a, b, 1 << 64))
        hidden = tuple(replace(s, plan=replace(s.plan, output=("key", "b"))) for s in (a, b))
        self.assertFalse(compare(*hidden))
        page = Limit("limit", "use", ONE, None, "undefined")
        originals = tuple(replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, page), root=page.id)) for s in (a, b))
        self.assertFalse(returned_scalars(ValidatedPlan(a), ValidatedPlan(b), 5, originals))
        self.assertIsNone(guard_reduction(ValidatedPlan(a), ValidatedPlan(b), 5, originals))
