"""Check row bounds against all small bags, without using the SMT evaluator."""

import operator
import unittest
from collections import Counter
from itertools import combinations_with_replacement, product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import join, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import column_integer_range, resolve_table_bounds, table_rows
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, Column, Expr, Filter, Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn, Snapshot, Table, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import input_cardinality_bound
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scan_filters import filtered_domain, stored_filter


def small_bags():
    rows = tuple(product((None, 0, 1), repeat=2))
    return [bag for size in range(3) for bag in combinations_with_replacement(rows, size)]


def multiplicity(keys):
    return max(Counter(keys).values(), default=0)


def maxima(left_bags, right_bags, equal_nulls, keep):
    """Count matching occurrences, then count distinct (left key, right payload) tuples."""
    total = per_key = groups_per_key = 0
    for lhs, rhs in product(left_bags, right_bags):
        matches = [(a, d) for a, _ in lhs for c, d in rhs if a == c and (a is not None or equal_nulls) and keep(d)]
        total = max(total, len(matches))
        per_key = max(per_key, multiplicity(a for a, _ in matches))
        groups_per_key = max(groups_per_key, multiplicity(a for a, _ in set(matches)))
    return total, per_key, groups_per_key


class ScanFilterTest(unittest.TestCase):
    def test_integer_ranges_cover_all_selected_rows(self):
        x = ("stored", "x", ("Int8", True))
        y = ("stored", "y", ("Int8", True))
        table = Table("t", tuple(Column(c, "Int8", True) for c in ("x", "y")), ())
        aliases = {"first": "x", "second": "y"}
        rows = list(product((None, -128, -1, 0, 1, 127), repeat=2))
        atoms = []
        for field, column in enumerate((x, y)):
            for name, compare in (("eq", operator.eq), ("lt", operator.lt), ("lte", operator.le),
                                  ("gt", operator.gt), ("gte", operator.ge)):
                for reverse in (False, True):
                    literal = ("literal", "Uint32", 1)
                    args = (literal, column) if reverse else (column, literal)
                    outcomes = [None if v is None else compare(1, v) if reverse else compare(v, 1)
                                for v in (row[field] for row in rows)]
                    field_expr = Expr("column", column=("first", "second")[field])
                    value_expr = Expr("literal", result_type="Uint32", value=1, nullable=False)
                    expr = Expr(name, (value_expr, field_expr) if reverse else (field_expr, value_expr))
                    self.assertEqual(stored_filter(expr, aliases, table.column_map()), (name, False, *args))
                    atoms.append((expr, outcomes))
        # A disjunction can be TRUE while one operand is NULL, and
        # negation of the same expression still preserves UNKNOWN.
        for (a, xs), (b, ys), op in product(atoms, atoms, ("and", "or")):
            predicate = Expr(op, (a, b))
            decisive = op == "or"
            outcomes = [decisive if decisive in (u, v) else None if None in (u, v) else not decisive
                        for u, v in zip(xs, ys)]
            for expr, want in ((predicate, True), (Expr("not", (predicate,)), False)):
                term = stored_filter(expr, aliases, table.column_map())
                domain = filtered_domain(table, 50, [term])
                for row, outcome in zip(rows, outcomes):
                    if outcome is not want:
                        continue
                    self.assertGreater(table_rows(domain, table), 0, term)
                    for column, value in zip(("x", "y"), row):
                        limits = column_integer_range(domain, table, column)
                        if limits is not None:
                            self.assertIsNotNone(value, term)
                            self.assertTrue(limits[0] <= value <= limits[1], (term, row, limits))

    def test_computed_or_unrelated_columns_do_not_restrict_the_stored_field(self):
        table = Table("t", (Column("x", "Int64", True),), ())
        copied = Expr("column", column="copy")
        zero = Expr("literal", result_type="Int64", value=0, nullable=False)
        predicate = Expr("eq", (copied, zero))
        for other in (Expr("column", column="x"), Expr("mul", (copied, zero))):
            unbounded = Expr("eq", (other, zero))
            for expr in (unbounded, Expr("or", (predicate, unbounded)),
                         Expr("not", (Expr("and", (predicate, unbounded)),))):
                term = stored_filter(expr, {"copy": "x"}, table.column_map())
                self.assertEqual(filtered_domain(table, 1000, [term]), 1000)

    def test_filter_intersection_and_unrestricted_alternatives(self):
        table = Table("t", (Column("k", "Int64", False), Column("v", "Int64", True)),
                      (UniqueKey(("k",), False),))
        key = ("stored", "k", ("Int64", False))
        low = ("lte", False, ("literal", "Int32", 3), key)
        high = ("lt", False, key, ("literal", "Int32", 5))
        present = ("exists", ("stored", "v", ("Int64", True)))
        domain = resolve_table_bounds(10**18, [], (table,), ["t.k=0..6"])
        for filters, expected in (([low, high], 2), ([low, ("not", high)], 2),
                                  ([("or", (low, high))], 7), ([("or", (high, present))], 7),
                                  ([high, ("not", high)], 0)):
            self.assertEqual(table_rows(filtered_domain(table, domain, filters), table), expected)
        self.assertEqual(table_rows(domain, table), 7)


class RowCardinalityTest(unittest.TestCase):
    def test_join_bounds_are_attainable_and_cover_every_small_match_matrix(self):
        for kind, left, right in product(join.SHAPES, range(4), range(4)):
            layout = join.shape(kind)
            maximum = 0
            for entries in product((smt.FALSE, smt.TRUE), repeat=left * right):
                matches = tuple(entries[i * right:(i + 1) * right] for i in range(left))
                rows = join.reference_rows(layout, (smt.TRUE,) * left, (smt.TRUE,) * right, matches)
                self.assertEqual(len(rows), layout.candidate_count(left, right))
                maximum = max(maximum, sum(row.present == smt.TRUE for row in rows))
            with self.subTest(kind=kind, left=left, right=right):
                self.assertEqual(layout.max_rows(left, right), maximum)

    def test_one_sided_joins_can_bound_the_output_without_bounding_the_probe(self):
        for kind in join.SHAPES:
            layout = join.shape(kind)
            self.assertIsNone(layout.max_rows(None, None))
            self.assertEqual(layout.max_rows(3, None), 3 if kind in {"left_semi", "left_anti"} else None)
            self.assertEqual(layout.max_rows(None, 3), 3 if kind in {"right_semi", "right_anti"} else None)
        self.assertEqual(join.shape("left_semi").max_rows(None, 0), 0)
        self.assertEqual(join.shape("right_semi").max_rows(0, None), 0)
        self.assertIsNone(join.shape("left_anti").max_rows(None, 0))
        self.assertIsNone(join.shape("right_anti").max_rows(0, None))

    def test_bounds_cover_every_two_row_bag_including_nulls_and_duplicates(self):
        bags = small_bags()
        columns = (Column("k", "Int32", True), Column("v", "Int32", True))
        left = Scan("left", "t", (ScanColumn("k", "a"), ScanColumn("v", "b")), None, None)
        right = Scan("right", "u", (ScanColumn("k", "c"), ScanColumn("v", "d")), None, None)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        present = Expr("exists", (Expr("column", column="d"),))
        missing = Expr("not", (present,))
        restrictions = (
            ((), (), lambda rows: True),
            ((UniqueKey(("k",), True),), (), lambda rows: multiplicity(k for k, _ in rows if k is not None) <= 1),
            ((UniqueKey(("v",), True),), (), lambda rows: multiplicity(v for _, v in rows if v is not None) <= 1),
            ((), ("u:k=1",), lambda rows: multiplicity(k for k, _ in rows) <= 1),
            ((), ("u:v=1",), lambda rows: multiplicity(v for _, v in rows) <= 1),
            ((), ("u:k,v=1",), lambda rows: len(set(rows)) == len(rows)),
        )
        filters = ((truth, lambda v: True), (present, lambda v: v is not None), (missing, lambda v: v is None))
        for equal_nulls, (unique, caps, allowed), (predicate, keep) in product((False, True), restrictions, filters):
            tables = (Table("t", columns, ()), Table("u", columns, unique))
            selected = Filter("selected", right.id, predicate)
            join = Join("pairs", left.id, selected.id, "inner", (JoinKey("a", "c", equal_nulls),), truth)
            group = Aggregate("groups", join.id, ("a", "d"), (), "undefined", False)
            snapshot = Snapshot(tables, Plan((left, right, selected, join, group), group.id, group.keys, ()))
            bound = resolve_table_bounds(2, [], tables, key_row_bounds=caps)
            schemas = ValidatedPlan(snapshot).schemas
            actual = maxima(bags, [bag for bag in bags if allowed(bag)], equal_nulls, keep)
            for (node, keys), observed in zip(((join, ()), (join, ("a",)), (group, ("a",))), actual):
                with self.subTest(nulls=equal_nulls, key=unique, cap=caps, predicate=predicate.kind,
                                  node=node.id, grouped=keys):
                    maximum = input_cardinality_bound(snapshot, node.id, bound, schemas, group_columns=keys)
                    self.assertIsNotNone(maximum)
                    self.assertGreaterEqual(maximum, observed)

    def test_grouped_lookup_keeps_the_per_parameter_bound_through_aliases(self):
        columns = (Column("k", "Int64", True), Column("v", "Int64", True))
        tables = tuple(Table(t, columns, ()) for t in ("t", "u"))
        left = Scan("left", "t", (ScanColumn("k", "a"), ScanColumn("v", "b")), None, None)
        right = Scan("right", "u", (ScanColumn("k", "d"),), None, None)
        domain = Aggregate("params", left.id, ("a", "b"), (), "undefined", False)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        pair = Join("pairs", domain.id, right.id, "cross", (), truth)
        group = Aggregate("groups", pair.id, ("a", "b", "d"), (), "undefined", False)
        rows = Filter("selected", group.id, truth)
        copies = Project("aliases", rows.id, (
            Projection("x", Expr("column", column="b")), Projection("y", Expr("column", column="a")),
            Projection("again", Expr("column", column="a"))), False)
        plan = Plan((left, right, domain, pair, group, rows, copies), copies.id, ("x", "y"), ())
        snap = Snapshot(tables, plan)
        schemas = ValidatedPlan(snap).schemas
        # Two tuples (NULL, 0), (NULL, 1) and two values NULL, 1 attain
        # both bounds. Fixing two copies of a leaves b unrestricted.
        for size in (2, 10**18):
            for site, keys in ((group, ("a", "b")), (copies, ("x", "y"))):
                self.assertEqual(input_cardinality_bound(snap, site.id, size, schemas, group_columns=keys), size)
            self.assertGreaterEqual(input_cardinality_bound(
                snap, copies.id, size, schemas, group_columns=("y", "again")), size * size)

    def test_checked_prefix_covers_every_name_in_small_join_bags(self):
        bags = small_bags()
        columns = (Column("k", "Int32", True), Column("v", "String", True))
        left, right = (Scan(table, table, (ScanColumn("k", key), ScanColumn("v", value)), None, None)
                       for table, key, value in (("t", "a", "b"), ("u", "c", "d")))
        fanout = Scan("f", "f", (ScanColumn("k", "e"),), None, None)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        root = Join("copies", "pairs", fanout.id, "cross", (), truth)
        for equal_nulls, nulls_distinct in product((False, True), (False, True, None)):
            unique = () if nulls_distinct is None else (UniqueKey(("k",), nulls_distinct),)
            tables = (Table("t", columns, ()), Table("u", columns, unique), Table("f", columns, ()))
            pairs = Join("pairs", left.id, right.id, "inner", (JoinKey("a", "c", equal_nulls),), truth)
            plan = Plan((left, right, pairs, fanout, root), root.id, ("b", "d"), ())
            snapshot = Snapshot(tables, plan)
            bound = input_cardinality_bound(snapshot, root.id, 2, ValidatedPlan(snapshot).schemas,
                                            checked_columns=plan.output)
            worst = 0
            for lhs, rhs in product(bags, repeat=2):
                if unique and multiplicity(k for k, _ in rhs if k is not None or not nulls_distinct) > 1:
                    continue
                names = Counter((b, d) for (a, b), (c, d) in product(lhs, rhs)
                                if a == c and (a is not None or equal_nulls))
                if names:
                    # The rarest name may appear last. Each joined pair
                    # can have two copies from the independent third scan.
                    worst = max(worst, 2 * (sum(names.values()) - min(names.values())) + 1)
            with self.subTest(equal_nulls=equal_nulls, nulls_distinct=nulls_distinct):
                self.assertEqual(bound, worst)

    def test_groups_per_partial_key_require_all_remaining_fields_fixed(self):
        columns = (Column("k", "Int32", True), Column("v", "Int32", True))
        left = Scan("left", "t", (ScanColumn("k", "a"), ScanColumn("v", "b")), None, None)
        right = Scan("right", "u", (ScanColumn("k", "c"), ScanColumn("v", "d")), None, None)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)
        for equal_nulls, restriction, payload, singleton in (
            (False, "u:k=1", "d", True),   # repeated left rows collapse into one group
            (True, "u:k=1", "d", True),    # the explicit cap includes NULL
            (False, "u:k=2", "d", False),
            (False, "t:k=1", "d", False),  # uniqueness on the wrong side
            (False, "u:k=1", "b", False),  # fields from a fanout are not fixed
            (False, None, "d", True),      # matching excludes NULL in a SQL unique key
            (True, None, "d", False),
        ):
            unique = () if restriction else (UniqueKey(("k",), True),)
            tables = (Table("t", columns, ()), Table("u", columns, unique))
            join = Join("pairs", left.id, right.id, "inner", (JoinKey("a", "c", equal_nulls),), truth)
            group = Aggregate("groups", join.id, ("a", payload), (), "undefined", False)
            snap = Snapshot(tables, Plan((left, right, join, group), group.id, group.keys, ()))
            bound = resolve_table_bounds(100, [], tables, key_row_bounds=[restriction] if restriction else [])
            schemas = ValidatedPlan(snap).schemas
            with self.subTest(nulls=equal_nulls, cap=restriction, payload=payload):
                maximum = input_cardinality_bound(snap, group.id, bound, schemas, group_columns=("a",))
                self.assertIsNotNone(maximum)
                self.assertEqual(maximum == 1, singleton)
                self.assertGreater(input_cardinality_bound(snap, group.id, bound, schemas), 1)
                self.assertGreater(input_cardinality_bound(snap, join.id, bound, schemas, group_columns=("a",)), 1)

    def test_filtered_unique_lookup_preserves_the_fact_limit_in_either_order(self):
        columns = (Column("k", "Int32", False), Column("v", "Int32", True))
        pk = (UniqueKey(("k",), False),)
        facts = Scan("f", "facts", (ScanColumn("k", "id"), ScanColumn("v", "fk")), None, None)
        dims = Scan("d", "dims", (ScanColumn("k", "dk"), ScanColumn("v", "dv")), None, None)
        truth = Expr("literal", result_type="Bool", nullable=False, value=True)

        def choices(key, count):
            values = tuple(Expr("literal", result_type="Int32", nullable=False, value=i) for i in range(count))
            return Expr("in", (Expr("column", column=key), *values))

        predicate = Expr("and", (choices("id", 3), choices("dk", 2)))
        for reverse, key in product((False, True), (True, False)):
            tables = (Table("facts", columns, pk), Table("dims", columns, pk if key else ()))
            left, right, condition = ("d", "f", JoinKey("dk", "fk")) if reverse else ("f", "d", JoinKey("fk", "dk"))
            join = Join("j", left, right, "inner", (condition,), truth)
            root = Filter("selected", "j", predicate)
            plan = Snapshot(tables, Plan((facts, dims, join, root), root.id, ("id", "dv"), ()))
            bound = input_cardinality_bound(plan, root.id, 10**18, ValidatedPlan(plan).schemas)
            if key:
                self.assertEqual(bound, 3)
            else:
                # All dimension rows may have key 0. No row limit follows
                # from allowing just two key values in this filter.
                self.assertGreaterEqual(bound, 3 * 10**18)

    def test_null_filter_fixes_a_key_without_proving_presence(self):
        columns = (Column("k", "Int32", False), Column("v", "Int32", True))
        scan = Scan("read", "t", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        present = Expr("exists", (Expr("column", column="v"),))
        missing = Expr("not", (present,))
        either = Expr("or", (missing, present))
        for predicate, nulls_distinct, cap, total, per_key in (
            (missing, False, None, 1, 1),
            (missing, True, None, 100, 100),
            (missing, True, "t:v=2", 2, 2),
            (missing, True, "t:k,v=1", 100, 1),
            (present, True, "t:v=1", 100, 100),
            (either, True, "t:v=1", 100, 100),
        ):
            table = Table("t", columns, (UniqueKey(("v",), nulls_distinct),))
            filt = Filter("selected", scan.id, predicate)
            snapshot = Snapshot((table,), Plan((scan, filt), filt.id, ("k",), ()))
            bound = resolve_table_bounds(100, [], (table,), key_row_bounds=[cap] if cap else [])
            schemas = ValidatedPlan(snapshot).schemas
            with self.subTest(predicate=predicate.kind, distinct=nulls_distinct, cap=cap):
                self.assertEqual(input_cardinality_bound(snapshot, filt.id, bound, schemas), total)
                self.assertEqual(input_cardinality_bound(snapshot, filt.id, bound, schemas, group_columns=("k",)), per_key)
