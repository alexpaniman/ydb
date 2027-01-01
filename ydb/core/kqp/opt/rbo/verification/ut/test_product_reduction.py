"""Filtered products and unique lookups below a rounded reduction."""

import subprocess
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import relation, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE, Column, ExistsSubplan, Expr, Filter,
    INTEGRAL_DOUBLE_AVERAGE_STATE, InSubplan, Join, JoinKey, Limit, Plan, Project, Projection, ScalarSubplan,
    Scan, ScanColumn, Snapshot, SubplanOutput, Table, UnionAll, UnionInput, UniqueKey, VarianceStateType,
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


def filtered_inner(*, unique_driver=False):
    """Push k > 0 below both sides of an inner join, preserving all matching pairs."""
    _, src = products(key=(), nullable=True, unique_driver=unique_driver)
    left, right, join, group = src.plan.nodes
    mean, = group.aggregates
    sd = replace(mean, function="stddev_samp", output="sd", state=VarianceStateType("Int64", True))
    group = replace(group, keys=("k",), aggregates=(mean, sd))

    def positive(name):
        return Expr("gt", (col(name), Expr("literal", result_type="Int64", nullable=False, value=0)))

    before = replace(join, id="pairs"), Filter("rows", "pairs", positive("k"))
    after = (Filter("positive_t", left.id, positive("i")), Filter("positive_s", right.id, positive("k")),
             replace(join, left="positive_t", right="positive_s"))
    return tuple(replace(src, plan=Plan((left, right, *body, group), group.id, ("k", "mean", "sd"), ()))
                 for body in (before, after))


def pruned_products():
    """The inner join has lost the driving key and unused payloads on both ports."""
    left, right = products()
    t, s = left.tables
    tables = (replace(t, columns=(Column("pk", "Int64", False), *t.columns),
                      unique_keys=(UniqueKey(("pk",), False),)),
              replace(s, columns=(*s.columns, Column("extra", "Int64", True))))
    left = change(left, "t", columns=(ScanColumn("pk", "pk"), *left.plan.node_map()["t"].columns))
    left = change(left, "s", columns=(*left.plan.node_map()["s"].columns, ScanColumn("extra", "extra")))
    right = change(right, "t", columns=(ScanColumn("i", "i"),))
    return replace(left, tables=tables), replace(right, tables=tables)


def subtotal_products():
    """Two private joins feed different means. One mean has two consumers."""
    def combine(snapshot):
        copies = []
        for node in snapshot.plan.nodes:
            copy = replace(node, id=node.id + "2")
            if isinstance(node, Join):
                copy = replace(copy, left=node.left + "2", right=node.right + "2")
            elif isinstance(node, (Filter, Aggregate)):
                copy = replace(copy, input=node.input + "2")
            if isinstance(node, Aggregate):
                copy = replace(copy, aggregates=(replace(node.aggregates[0], input="v"),))
            copies.append(copy)
        arms = tuple(UnionInput(k, ("mean",)) for k in ("avg", "avg2", "avg"))
        union = UnionAll("both", arms, ("mean",), False)
        return replace(snapshot, plan=Plan((*snapshot.plan.nodes, *reversed(copies), union), "both", ("mean",), ()))

    return tuple(map(combine, products()))


def repeated_products(*, probe="k", unique_driver=False):
    """Multiple orders can match a single lookup. The order number is pruned."""
    left, right = products(unique_driver=unique_driver)
    orders = Table("orders", (Column("a", "Int64", False), Column("number", "Int64", False),
                              Column("amount", "Int64", True)), (UniqueKey(("a", "number"), False),))
    scan = Scan("orders", "orders", tuple(ScanColumn(c, c) for c in ("a", "amount")), None, None)
    cross = Join("pairs", "cross", scan.id, "cross", (), boolean(True))
    match = Expr("eq", (col(probe), col("a")))
    rows = Filter("rows", "pairs", Expr("and", (left.plan.node_map()["rows"].predicate, match)))
    lookup = replace(right.plan.node_map()["rows"], id="lookup")
    join = Join("rows", lookup.id, scan.id, "inner", (JoinKey(probe, "a"),), boolean(True))
    group = left.plan.node_map()["avg"]
    group = replace(group, aggregates=(replace(group.aggregates[0], input="amount"),))
    reads = (*left.plan.nodes[:2], scan)
    return tuple(replace(left, tables=(*left.tables, orders),
                         plan=replace(left.plan, nodes=(*reads, *body, group)))
                 for body in ((left.plan.node_map()["cross"], cross, rows), (lookup, join)))


def add_matches(pair, *, unique):
    """Append a fourth scan to exercise the order of multiple matches."""
    extra = Table("items", (Column("item", "Int64", False), Column("price", "Int64", True)),
                  (UniqueKey(("item",), False),) if unique else ())
    scan = Scan("items", "items", tuple(ScanColumn(c, c) for c in ("item", "price")), None, None)
    left, right = pair
    cross = Join("all", "pairs", scan.id, "cross", (), boolean(True))
    rows = left.plan.node_map()["rows"]
    match = Expr("eq", (col("k"), col("item")))
    rows = replace(rows, input=cross.id, predicate=Expr("and", (*rows.predicate.args, match)))
    first = replace(right.plan.node_map()["rows"], id="matches")
    join = Join("rows", first.id, scan.id, "inner", (JoinKey("k", "item"),), boolean(True))
    return tuple(replace(side, tables=(*side.tables, extra),
                         plan=replace(side.plan, nodes=(*side.plan.nodes[:-2], scan, *body, side.plan.nodes[-1])))
                 for side, body in ((left, (cross, rows)), (right, (first, join))))


def member_products(kind, *, negate=False):
    """Filter the joined rows by a nullable membership or correlated test."""
    left, right = products()
    table = Table("values", (Column("x", "Int64", True),), ())
    scan = Scan("values", "values", (ScanColumn("x", "x"),), None, None)
    value = SubplanOutput("x", "Int64", True)
    test = col("hit")
    if kind == "exists":
        predicate = Expr("eq", (col("i"), col("x")))
        sub = ExistsSubplan("hit", scan.id, predicate, ("i",), ("rows",))
    elif kind == "in":
        sub = InSubplan("hit", scan.id, SubplanOutput("i", "Int64", True), value, ("rows",), True)
    elif kind == "scalar":
        sub = ScalarSubplan("hit", scan.id, value, ("rows",))
        test = Expr("eq", (test, col("i")))
    else:
        raise ValueError(kind)
    if negate:
        test = Expr("not", (test,))
    a = left.plan.node_map()["rows"]
    left = change(left, "rows", predicate=Expr("and", (a.predicate, test)))
    right = change(right, "rows", id="lookup")
    rows = Filter("rows", "lookup", test)
    return tuple(replace(side, tables=(*side.tables, table),
                         plan=replace(side.plan, nodes=(*side.plan.nodes, scan, *extra), subplans=(sub,)))
                 for side, extra in ((left, ()), (right, (rows,))))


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

    def test_pushed_filters_keep_repeated_matches_inside_each_group(self):
        left, right = filtered_inner()
        for a, b in ((left, right), (right, left)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_product_reduction")
        self.assertRejected(left, change(right, "positive_t", predicate=boolean(False)))
        self.assertRejected(left, change(right, "rows", keys=(JoinKey("v", "k"),)))
        mean, sd = right.plan.node_map()["avg"].aggregates
        self.assertRejected(left, change(right, "avg", aggregates=(mean, replace(sd, input="v"))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_inner_visits_match_unless_only_one_compact_lookup_reverses_the_ports(self):
        for unique in (False, True):
            pair = filtered_inner(unique_driver=unique)
            self.assertEqual(product_reduction_observation(*map(ValidatedPlan, pair), 10**18), "bag")
            for compact in (False, True):
                self.assertEqual(self.stream_mismatch(pair, compact, "baseline"), "unsat")
        # A residual equality does not enable a left lookup. Moving it
        # to a key reverses the live visits for some storage orders.
        left, right = filtered_inner(unique_driver=True)
        left = change(left, "pairs", keys=(), predicate=Expr("eq", (col("i"), col("k"))))
        self.assertRejected(left, right)
        self.assertEqual(self.stream_mismatch((left, right), False, "baseline"), "unsat")
        self.assertEqual(self.stream_mismatch((left, right), True, "baseline"), "sat")

    def test_restore_fields_for_bag_equality_only(self):
        left, right = pruned_products()
        for a, b in ((left, right), (right, left)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_product_reduction")
        # Both bindings still have the same type and NULL policy.
        self.assertRejected(left, change(right, "t", columns=(ScanColumn("v", "i"),)))
        self.assertRejected(left, change(right, "s", columns=(ScanColumn("k", "k"), ScanColumn("extra", "w"))))
        self.assertRejected(left, change(right, "rows", predicate=boolean(False)))
        # A complete key on the *original* right port is still required.
        # Adding a missing field to the proof copy must never supply it.
        t, s = left.tables
        tables = (t, replace(s, unique_keys=(UniqueKey(("k", "extra"), False),)))
        self.assertRejected(replace(left, tables=tables), replace(right, tables=tables))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_projected_visits_on_original_products(self):
        left, right = pruned_products()
        wrong = change(right, "t", columns=(ScanColumn("v", "i"),))
        for compact in (False, True):
            for mode in ("baseline", "factored"):
                with self.subTest(compact=compact, mode=mode):
                    for other, expected in ((right, "unsat"), (wrong, "sat")):
                        self.assertEqual(self.stream_mismatch((left, other), compact, mode, project=True), expected)

    def test_membership_filters_keep_their_complete_inputs(self):
        for kind in ("exists", "in"):
            for negate in (False, True):
                left, right = member_products(kind, negate=negate)
                for a, b in ((left, right), (right, left)):
                    proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
                    self.assertEqual(proof.proof_method, "logical_product_reduction")
                self.assertRejected(left, change(right, "values", predicate=boolean(False)))
        # A scalar check can fail on a rejected pair. LIMIT can change
        # which inner value is visible to an IN predicate.
        self.assertRejected(*member_products("scalar"))

        def limited(side):
            one = Expr("literal", value=1, result_type="Uint64", nullable=False)
            take = Limit("take", "values", one, None, "undefined")
            sub, = side.plan.subplans
            return replace(side, plan=replace(side.plan, nodes=(*side.plan.nodes, take),
                                              subplans=(replace(sub, root=take.id),)))

        self.assertRejected(*map(limited, member_products("in")))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_membership_and_nullable_negation_against_explicit_rows(self):
        for kind in ("exists", "in"):
            for negate in (False, True):
                pair = member_products(kind, negate=negate)
                for compact in (False, True):
                    self.assertEqual(self.stream_mismatch(pair, compact, "baseline"), "unsat")
        # A NULL inner value can suppress a row under NOT IN while
        # NOT EXISTS still retains it. Make the actual AVG observe it.
        left, right = member_products("in", negate=True)
        _, wrong = member_products("exists", negate=True)
        self.assertRejected(left, wrong)
        for other, expected in ((right, "VERIFIED_BOUNDED"), (wrong, "COUNTEREXAMPLE")):
            problem = build_logical_kernel_problem_for_tests(left, other, 1, 10000)
            self.assertEqual(solve(problem, SOLVER, 1, 10000).status, expected)

    def test_repeat_visits_include_all_order_columns(self):
        left, right = repeated_products(unique_driver=True)
        for a, b in ((left, right), (right, left)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_product_reduction")
        self.assertRejected(left, change(right, "rows", keys=(JoinKey("v", "a"),)))
        self.assertRejected(left, change(right, "rows", predicate=boolean(False)))
        read = right.plan.node_map()["orders"]
        self.assertRejected(left, change(right, "orders", columns=(*read.columns, ScanColumn("number", "number"))))
        mean = right.plan.node_map()["avg"].aggregates[0]
        self.assertRejected(left, change(right, "avg", aggregates=(replace(mean, input="w"),)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_repeated_matches_keep_their_order(self):
        # A later unique factor can move before the orders. A second
        # repeating input must stay after them.
        base = repeated_products()
        for pair in (base, repeated_products(unique_driver=True),
                     add_matches(base, unique=True), add_matches(base, unique=False)):
            self.assertEqual(product_reduction_observation(*map(ValidatedPlan, pair), 10**18), "bag")
            for compact in (False, True):
                for mode in ("baseline", "factored"):
                    self.assertEqual(self.stream_mismatch(pair, compact, mode), "unsat")

    def test_require_direct_lookups_before_later_repeats(self):
        left, right = repeated_products()
        # Turn the middle scan into a lookup but bury its equality.
        tables = (*left.tables[:2], replace(left.tables[2], unique_keys=(UniqueKey(("a",), False),)))
        pair = add_matches((replace(left, tables=tables), replace(right, tables=tables)), unique=False)
        self.assertEqual(product_reduction_observation(*map(ValidatedPlan, pair), 10**18), "bag")
        first, middle, last = pair[0].plan.node_map()["rows"].predicate.args
        nested = Expr("and", (first, Expr("and", (middle, boolean(True))), last))
        self.assertRejected(change(pair[0], "rows", predicate=nested), pair[1])

    def test_decimal_avg_must_bound_the_joined_count(self):
        def decimal_mean(side):
            kind = "Decimal(35,2)"
            t, s, orders = side.tables
            orders = replace(orders, columns=(*orders.columns[:-1], Column("amount", kind, True)))
            mean = replace(side.plan.node_map()["avg"].aggregates[0], output_type=kind,
                           state=AverageStateType(kind, "Uint64", True))
            return change(replace(side, tables=(t, s, orders), semantic_mode=None), "avg", aggregates=(mean,))

        left, right = map(decimal_mean, repeated_products())
        # A single lookup row can link every driving row to every order.
        for a, b in ((left, right), (right, left)):
            for bound, expected in (((1 << 32) - 1, "bag"), (1 << 32, None)):
                self.assertEqual(product_reduction_observation(ValidatedPlan(a), ValidatedPlan(b), bound), expected)
            self.assertIsNone(build_transformation_pair_problem(a, b, 1 << 32, observation_snapshot=a,
                                                                structural_only=True))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_left_lookup_can_reverse_the_order_of_matches(self):
        pair = repeated_products(probe="i", unique_driver=True)
        self.assertRejected(*pair)
        self.assertEqual(self.stream_mismatch(pair, False, "factored"), "unsat")
        self.assertEqual(self.stream_mismatch(pair, True, "factored"), "sat")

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
        wider = change(left, "t", columns=(*driver.columns, ScanColumn("extra", "extra")))
        for a, b in ((wider, right), (right, wider)):
            self.assertEqual(product_reduction_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18), "bag")

    def test_all_subtotal_inputs_and_shared_consumers_must_match(self):
        left, right = subtotal_products()
        for a, b in ((left, right), (right, left)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
            self.assertEqual(proof.proof_method, "logical_product_reduction")
        for key in ("rows", "rows2"):
            self.assertRejected(left, change(right, key, predicate=boolean(False)))
        first, second, _ = right.plan.node_map()["both"].inputs
        self.assertRejected(left, change(right, "both", inputs=(first, second, second)))
        mean = right.plan.node_map()["avg"].aggregates[0]
        self.assertRejected(left, change(right, "avg2", aggregates=(mean,)))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_subtotal_inputs_against_explicit_rows(self):
        left, right = subtotal_products()
        wrong = change(right, "rows2", predicate=boolean(False))
        for other, expected in ((right, "VERIFIED_BOUNDED"), (wrong, "COUNTEREXAMPLE")):
            problem = build_logical_kernel_problem_for_tests(left, other, 1, 10000)
            self.assertEqual(solve(problem, SOLVER, 1, 10000).status, expected)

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
    def test_repeated_matches_reach_checked_projection_in_order(self):
        from .test_checked_concat import _name_product

        pair = _name_product(False), _name_product(True)
        for compact in (False, True):
            for mode in ("baseline", "factored"):
                with self.subTest(compact=compact, mode=mode):
                    self.assertEqual(self.stream_mismatch(pair, compact, mode), "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_rebased_product_can_have_the_same_bag_in_a_different_order(self):
        # The delayed planner only admits non-null keys and swaps the
        # scans. The inner join can still compact on the nullable right
        # key. The same two matches can now arrive in opposite orders.
        pair = products(unique_driver=True, nullable=True)
        self.assertRejected(*pair)
        self.assertEqual(self.stream_mismatch(pair, True, "factored"), "sat")

    def stream_mismatch(self, pair, compact, mode, *, project=False):
        left, right = pair
        script = smt.Script()
        db = relation.Database(left, 2, script, logical_key_compaction=compact)
        scalar = Encoder(script)
        source = relation.Evaluator(left, db, scalar)
        a = source._filter(left.plan.node_map()["rows"], encoding=mode).certain()
        b = relation.Evaluator(right, db, scalar).node("rows").certain()
        if project:
            self.assertLess({c.name for c in b.columns}, {c.name for c in a.columns})
            a = replace(a, columns=b.columns, null_safe_unique_key=None, task_partition_key=None)
        equal = relation.sequence_equal(replace(a, sequence=True), replace(b, sequence=True), scalar)
        script.assert_term(smt.not_(equal))
        result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                timeout=30, check=True)
        return result.stdout.strip()
