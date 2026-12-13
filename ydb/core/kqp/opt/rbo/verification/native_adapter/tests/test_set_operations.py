"""Order independence of the packed-key pipeline used by INTERSECT and EXCEPT."""

from dataclasses import replace
import unittest

from native_adapter import AdapterError, cbo
from rbo_verifier import decimal
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Join, JoinKey, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, Sort, SortOrder, Table, validate_snapshot,
)


def intersect(*, scalar=True, sort=False, limited=False, guarded=False, kind="left_semi"):
    dtype = "Decimal(15,4)"
    table = Table("T", (Column("id", "Int64", False),), ())
    nodes = []
    for side in ("a", "b"):
        scan = Scan(side, "T", (ScanColumn("id", side + "_id"),), None, None)
        literal = Expr("literal", result_type=dtype, value=decimal.Literal(decimal.NAN_KIND), nullable=False)
        if guarded:
            literal = Expr("null", result_type=dtype, nullable=True)
        value = Project(side + "_value", side, (Projection(side, literal),), False)
        key = Expr("stable_pickle", (Expr("column", column=side),), source_type=dtype,
                   result_type="String", nullable=False)
        packed = Project(side + "_key", value.id, (
            Projection(side, Expr("column", column=side), error_on_null=guarded, require_total=guarded),
            Projection(side + "_bytes", key)), False)
        nodes.extend((scan, value, packed))
    nodes.append(Join("match", "a_key", "b_key", kind, (JoinKey("a_bytes", "b_bytes"),),
                      Expr("literal", result_type="Bool", value=True, nullable=False)))
    if sort or limited:
        by = "a_bytes" if limited else "a"
        limit = Expr("literal", result_type="Uint64", value=1, nullable=False) if limited else None
        nodes.append(Sort("sort", "match", (SortOrder(by, True, True),), limit, "undefined"))
    distinct = AggregateTrait("a", "distinct", "x", dtype, False, distinct=False, unwrap=False)
    nodes.append(Aggregate("dedup", nodes[-1].id, ("a",), (distinct,), "undefined", True))
    if scalar:
        count = AggregateTrait("x", "count", "n", "Uint64", False, distinct=False, unwrap=False)
        nodes.append(Aggregate("total", "dedup", (), (count,), "undefined", False))
    return Snapshot((table,), Plan(tuple(nodes), nodes[-1].id, ("n" if scalar else "x",), ()))


def obligations(snapshot):
    return cbo.observation_requirements(snapshot, validate_snapshot(snapshot))


class PackedSetTest(unittest.TestCase):
    def test_distinct_decimal_then_count_preserves_singleton(self):
        for kind in ("left_semi", "left_anti"):
            plan = intersect(kind=kind)
            requirements = obligations(plan)
            self.assertEqual(len(requirements), 1)
            self.assertEqual(requirements[0].reason, "unstaged count scalar carrier needs order independence")

    def test_no_visible_order_without_a_proven_singleton(self):
        with self.assertRaisesRegex(AdapterError, "visible result"):
            obligations(intersect(scalar=False))

    def test_singleton_does_not_authorize_an_inner_limit_or_decimal_sort(self):
        with self.assertRaisesRegex(AdapterError, "unreviewed evaluation"):
            obligations(intersect(limited=True))
        with self.assertRaisesRegex(AdapterError, "scalar carrier"):
            obligations(intersect(sort=True))

    def test_packing_cannot_hide_a_partial_child_or_a_guard(self):
        term = Expr("stable_pickle", (Expr("column", column="a"),), source_type="Int32")
        self.assertTrue(cbo._total_value(term))
        self.assertFalse(cbo._total_value(replace(term, source_type="Double")))
        self.assertFalse(cbo._total_value(replace(term, args=(Expr("unwrap", term.args),))))
        with self.assertRaisesRegex(AdapterError, "scalar carrier"):
            obligations(intersect(guarded=True))
