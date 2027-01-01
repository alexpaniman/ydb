"""Contributor and key coverage for scalar cardinality errors."""

from dataclasses import replace
import operator
import unittest

from native_adapter.scalar_demand import _sites
from native_adapter.scalar_timing import _problem, verify_timing
from rbo_verifier import verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.ir import Expr, Filter, JoinKey, Scan, ScanColumn, UniqueKey
from rbo_verifier.scalar_coverage import _misses_at_most_one

from .test_keyed_scalar import SOLVER, change, col, pair


def key_test(name, kind, value):
    literal = Expr("literal", result_type="Int64", nullable=False, value=value)
    return Expr(kind, (col(name), literal))


def filtered(cutoff, *, unique=True, nullable=False, whole=False):
    """Two reads of P. The lookup can see rows outside the outer filter."""
    for side in pair(domain=False, output=True):
        outer, inner = side.tables
        p, z = outer.columns
        keys = (UniqueKey(("z",), True),) if unique else ()
        table = replace(outer, columns=(p, replace(z, nullable=nullable), inner.columns[1]), unique_keys=keys)
        probe, scan, *rest = side.plan.nodes
        test = Expr("not", (key_test("z", "eq", cutoff),)) if whole else key_test("z", "gt", cutoff)
        gate = Filter("gate", probe.id, test)
        columns = (ScanColumn("p", "k"), ScanColumn("v", "v"))
        source = replace(scan, table=outer.name, columns=columns)
        lookup = (source,)
        if not whole:
            source = replace(source, id="source", columns=(*columns, ScanColumn("z", "w")))
            eligible = Expr("and", (key_test("w", "gt", 0), key_test("w", "lt", 3)))
            lookup = (source, Filter(scan.id, source.id, eligible))
        plan = replace(side.plan, nodes=(probe, gate, *lookup, *rest))
        side = replace(side, tables=(table,), plan=plan)
        if side.plan.subplans:
            yield change(side, "use", input=gate.id)
        else:
            yield change(side, "attach", left=gate.id)


def copied_domain():
    """Build the parameter groups from a distinct scan occurrence."""
    before, after = pair(domain=True, nullable=True, null_safe=True)
    nodes = after.plan.node_map()
    nodes["params"] = Scan("params", "P", (ScanColumn("p", "arg"),), None, None)
    comparison = nodes.pop("body").predicate
    nodes["cross"] = replace(nodes["cross"], kind="inner", predicate=comparison)
    nodes["marked"] = replace(nodes["marked"], input="cross")
    return before, replace(after, plan=replace(after.plan, nodes=tuple(nodes.values())))


class FailureCoverageTests(unittest.TestCase):
    def test_exact_key_interval_on_a_required_unique_field(self):
        _, lookup = filtered(1)
        nodes = lookup.plan.node_map()
        source = nodes["probe"]
        # The supplier filter admits exactly the integer keys 1 and 2.
        for op in ("eq", "lt", "lte", "gt", "gte"):
            compare = getattr(operator, {"lte": "le", "gte": "ge"}.get(op, op))
            for bound in (-(1 << 63), 0, 1, 2, 3, (1 << 63) - 1):
                for negate in (False, True):
                    gate = key_test("z", op, bound)
                    if negate:
                        gate = Expr("not", (gate,))
                    missing = sum(compare(x, bound) == negate for x in (1, 2))
                    with self.subTest(op=op, bound=bound, negate=negate):
                        self.assertEqual(_misses_at_most_one(lookup, "marked", source, gate), missing <= 1)
        # One source row can produce several joined rows or be dropped
        # by a second predicate on the probe. Neither shortcut is safe.
        gate = key_test("z", "gt", 1)
        self.assertFalse(_misses_at_most_one(lookup, "attach", source, gate))
        narrowed = replace(source, predicate=key_test("z", "gt", 2))
        self.assertFalse(_misses_at_most_one(lookup, "marked", narrowed, gate))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_coverage_proof_agrees_with_complete_two_row_comparison(self):
        for a, b in (filtered(1), filtered(2, whole=True), copied_domain()):
            for x, y in ((a, b), (b, a)):
                result = verify_timing(x, y, a, 10**18, SOLVER, 5000, 5000, "independent", structural_only=True)
                self.assertEqual(result["proof_method"], "keyed_scalar_demand_congruence")
                self.assertEqual(result["status"], "VERIFIED_BOUNDED_CONDITIONAL")
                plans = {"before": ValidatedPlan(x), "after": ValidatedPlan(y)}
                sites = {k: _sites(v) for k, v in plans.items()}
                problem, branches, _ = _problem(plans, sites, 2, "independent", 5000, errors_only=False)
                replies = verify.query_diagnostic_obligations(problem, branches, SOLVER, 5000)
                self.assertEqual([q.status for q in replies], ["unsat", "unsat"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_a_second_missed_contributor_invalidates_the_proof(self):
        for a, b in (filtered(2), filtered(1, unique=False), filtered(2, whole=True, nullable=True)):
            proof = verify_timing(a, b, a, 10**18, SOLVER, 5000, 5000, "independent", structural_only=True)
            self.assertIsNone(proof)
            result = verify_timing(a, b, a, 2, SOLVER, 5000, 5000, "independent")
            self.assertEqual(result["witness_error_side"], "after")
            self.assertEqual(result["guards"][0]["timing"], "producer")
            self.assertFalse(result["guards"][0]["failing_group_consumed"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_repeated_domain_scan_still_needs_null_matching(self):
        a, b = copied_domain()
        changed = change(b, "attach", keys=(JoinKey("p", "arg"),))
        result = verify_timing(a, changed, a, 10**18, SOLVER, 5000, 5000, "independent")
        self.assertEqual(result["witness_error_side"], "before")
        self.assertTrue(any(row["p"] is None for row in result["witness"]["P"]))
        self.assertEqual([row["k"] for row in result["witness"]["T"]], [None, None])
