"""Test containment on complete plans and against a separate finite relation model."""

from dataclasses import replace
from itertools import product
import unittest

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, Join, JoinKey, Plan, Scan, ScanColumn, Snapshot, Table, UnionAll, UnionInput, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.lookup_samples import lookup_difference, lookup_samples
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.semijoin_containment import _Test, semijoin_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests, replay_transformation_input, solve,
)
from .test_join import SOLVER


_TRUE = Expr("literal", result_type="Bool", value=True, nullable=False)


def _plans(*, relax=(), shared=False, reverse=False):
    key = Column("order", "Int64", True)
    tables = (Table("orders", (key,), ()), Table("returns", (key,), ()),
              Table("sales", (key, Column("location", "Int64", True)), ()))
    probe = Scan("probe", "orders", (ScanColumn("order", "p"),), None, None)
    reference = Scan("ref", "returns", (ScanColumn("order", "r"),), None, None)
    nodes = [probe, reference]
    for prefix in ("a", "b"):
        x, y = prefix + "x", prefix + "y"
        for name in (x, y):
            nodes.append(Scan(name, "sales", (ScanColumn("order", name), ScanColumn("location", name + "l")),
                              None, None))
        link = Join(prefix + "j", x, y, "inner", (JoinKey(x, y),), _TRUE)
        equal = Expr("eq", (Expr("column", column=x + "l"), Expr("column", column=y + "l")))
        test = _TRUE if prefix in relax else Expr("not", (equal,))
        nodes.extend((link, Filter(prefix, link.id, test)))

    def semi(name, source, lookup, field):
        if reverse:
            return Join(name, lookup, source, "right_semi", (JoinKey(field, "p"),), _TRUE)
        return Join(name, source, lookup, "left_semi", (JoinKey("p", field),), _TRUE)

    nodes.append(semi("first", probe.id, "a", "ax"))
    nodes.append(Join("returned", reference.id, "b", "inner", (JoinKey("r", "bx"),), _TRUE))
    nodes.append(semi("both", "first", "returned", "r"))
    if shared:
        arms = (UnionInput("both", ("p",)), UnionInput("a", ("ax",)))
        nodes.append(UnionAll("all", arms, ("p",), False))
    return Snapshot(tables, Plan(tuple(nodes), nodes[-1].id, ("p",), ()))


def _change(side, name, **options):
    nodes = tuple(replace(n, **options) if n.id == name else n for n in side.plan.nodes)
    return replace(side, plan=replace(side.plan, nodes=nodes))


class SemijoinContainmentTest(unittest.TestCase):
    def assertMatch(self, a, b, same, *, explicit=True):
        for first, second in ((a, b), (b, a)):
            match = semijoin_match(ValidatedPlan(first), ValidatedPlan(second))
            self.assertEqual(match is not None, same)
            if same:
                self.assertEqual(match.check.children[0].rule, "mutual_lookup_containment")
        if explicit and SOLVER:
            problem = build_logical_kernel_problem_for_tests(a, b, 2, 10000)
            self.assertIsNone(problem.proof_method)
            result = solve(problem, SOLVER, 2, 10000)
            self.assertEqual(result.status, "VERIFIED_BOUNDED" if same else "COUNTEREXAMPLE", result.reason)

    def test_one_conjunct_can_supply_the_other_lookups_rows(self):
        for reverse in (False, True):
            side = _plans(reverse=reverse)
            for name in ("aj", "bj", "first", "returned"):
                with self.subTest(reverse=reverse, change=name):
                    self.assertMatch(side, _change(side, name, keys=()), True)
            for name in ("aj", "bj", "returned"):
                with self.subTest(reverse=reverse, left=name):
                    self.assertMatch(side, _change(side, name, kind="left"), True)
            for relax in ("a", "b", "ab"):
                with self.subTest(reverse=reverse, relax=relax):
                    self.assertMatch(side, _plans(reverse=reverse, relax=relax), relax != "ab")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_find_two_separate_keys_with_a_pair_of_locations_each(self):
        side = _change(_plans(), "probe", table="sales")
        _, returns, sales = side.tables
        sales = replace(sales, columns=(*sales.columns, Column("id", "Int64", False)),
                        primary_key=("id",), unique_keys=(UniqueKey(("id",), False),))
        side = replace(side, tables=(returns, sales))
        changed = _change(side, "both", keys=())
        pair = side, changed
        self.assertFalse(list(lookup_samples(pair, TableRowBounds(10**18, {"sales": 3}))))
        result = lookup_difference(pair, 10**18, SOLVER, side, 5000)
        self.assertIsNotNone(result)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness["returns"], [{"order": 1}])
        rows = result.witness["sales"]
        self.assertEqual({r["id"] for r in rows}, {1, 2, 3, 4})
        self.assertEqual({(r["order"], r["location"]) for r in rows}, set(product((1, 2), repeat=2)))
        replay = replay_transformation_input(side, changed, result.row_bound, SOLVER, result.witness,
                                              observation_snapshot=side, timeout_ms=5000)
        self.assertEqual(replay.status, "COUNTEREXAMPLE")
        self.assertEqual(replay.witness, result.witness)

    def test_disconnected_return_and_shared_reader(self):
        side = _plans()
        broken = _change(side, "both", keys=())
        self.assertMatch(side, broken, False, explicit=False)
        if SOLVER:
            data = {"orders": [{"order": 1}], "returns": [{"order": 2}],
                    "sales": [{"order": k, "location": v} for k, v in product((1, 2), repeat=2)]}
            hit = replay_transformation_input(side, broken, 4, SOLVER, data,
                                              observation_snapshot=side, timeout_ms=10000)
            self.assertEqual(hit.status, "COUNTEREXAMPLE")
        self.assertMatch(_plans(shared=True), _plans(shared=True, relax="a"), False)

    def test_preserved_rows_still_need_all_used_bindings(self):
        side = _plans()
        # The second port survives only in the output of a successful
        # inner match. The key on the parent observes that very port.
        keyed = _change(side, "both", keys=(JoinKey("p", "bx"),))
        self.assertMatch(keyed, _change(keyed, "returned", kind="left"), False, explicit=False)
        # Equality to the probe alone cannot replace a required match
        # in a different relation.
        self.assertMatch(side, _change(side, "ref", table="orders"), False)
        self.assertMatch(side, _change(side, "first", kind="left_anti"), False)

    def test_decline_null_safe_comparisons_and_filtered_scans(self):
        side = _plans()
        for change in (
                _change(side, "aj", keys=(JoinKey("ax", "ay", True),)),
                _change(side, "by", predicate=Expr("literal", result_type="Bool", value=False, nullable=False))):
            self.assertMatch(side, change, False, explicit=False)

    def test_small_containment_maps_imply_actual_boolean_answers(self):
        # A probe and two occurrences of the same nullable one-column
        # table. The two occurrences may choose the same stored row.
        scans = [Scan(str(i), "t", (ScanColumn("x", "x"),), None, None) for i in (1, 2)]
        values = (None, 0, 1)
        databases = [(probe, [v for v, present in zip(values, bits) if present])
                     for probe in values for bits in product((False, True), repeat=len(values))]
        fields = [(i, "x") for i in range(3)]
        edges = [(fields[i], fields[j]) for i, j in ((0, 1), (1, 2), (0, 2), (2, 2))]

        def accepts(test, data):
            for x, y in product(data[1], repeat=2):
                row = (data[0], x, y)
                if (all(row[a] is not None and row[b] is not None and (row[a] == row[b]) == equal
                        for equal, pairs in ((True, test.equal), (False, test.unequal))
                        for (a, _), (b, _) in pairs)):
                    return True
            return False

        examples = []
        for modes in product((0, 1, 2), repeat=len(edges)):
            test = _Test(scans, *([e for e, op in zip(edges, modes) if op == value] for value in (1, 2)))
            examples.append((test, {i for i, db in enumerate(databases) if accepts(test, db)}))
        for (a, hits), (b, other) in product(examples, repeat=2):
            if a.witness_for(b) is not None:
                self.assertLessEqual(hits, other)
