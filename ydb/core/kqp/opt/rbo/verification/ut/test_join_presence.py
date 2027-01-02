"""Cross-check NULL elimination at ordinary Join sites against fresh explicit rows."""

import unittest
from dataclasses import replace
from itertools import product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.effects import closed_probe_input, total_paired_input
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Plan, Project, Projection, Scan, ScanColumn,
    Snapshot, Table, UnionAll, UnionInput, UniqueKey,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import signature_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.predicate_facts import required_by_filter
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.projection_congruence import projection_match
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar_coverage import all_groups_probed
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_logical_kernel_problem_for_tests, solve
from .test_join import SOLVER


TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
FALSE = replace(TRUE, value=False)
ONE = Expr("literal", result_type="Int64", nullable=False, value=1)
TABLES = tuple(Table(t, (Column("x", "Int64", True), Column("z", "Int64", True)), ()) for t in "LRS")
LEFT = Scan("l", "L", (ScanColumn("x", "a"), ScanColumn("z", "d")), None, None)
RIGHT = Scan("r", "R", (ScanColumn("x", "b"),), None, None)
OTHER = Scan("s", "S", (ScanColumn("x", "c"),), None, None)


def col(name):
    return Expr("column", column=name)


def exists(name):
    return Expr("exists", (col(name),))


def plan(nodes, field="a"):
    return Snapshot(TABLES, Plan(nodes, nodes[-1].id, (field,), ()))


def chain(first=False, second=False, *, field="b", swapped=False, shared=False, kind="inner", residual=TRUE):
    pairs = Join("pairs", "l", "r", "inner", (JoinKey("a", "b", first),), TRUE)
    if swapped:
        joined = Join("j", "s", "pairs", kind, (JoinKey("c", field, second),), residual)
    else:
        joined = Join("j", "pairs", "s", kind, (JoinKey(field, "c", second),), residual)
    nodes = (LEFT, RIGHT, pairs, OTHER, joined)
    if shared:
        inputs = (UnionInput("pairs", ("a",)), UnionInput("j", ("a",)))
        nodes += (UnionAll("both", inputs, ("a",), False),)
    return plan(nodes)


def filtered(test, mode, *, grouped=False):
    selected = Filter("selected", "l", test)
    inputs, key = (LEFT, selected), "a"
    if grouped:
        copy = Project("aliases", "selected", (Projection("alias", col("a")),), False)
        inputs += (copy, Aggregate("g", "aliases", ("alias",), (), "undefined", False))
        key = "alias"
    join = Join("j", inputs[-1].id, "r", "inner", (JoinKey(key, "b", mode),), TRUE)
    return plan((*inputs, RIGHT, join), key)


class GroupedPaddingTest(unittest.TestCase):
    def compare_rejected(self, a, b, expected):
        match = signature_match(a, b, before_evaluation=True, row_bound=10**18,
                                schemas=(ValidatedPlan(a).schemas, ValidatedPlan(b).schemas))
        self.assertEqual(match is not None, expected)
        if SOLVER:
            raw = build_logical_kernel_problem_for_tests(a, b, 1, 10000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(solve(raw, SOLVER, 1, 10000).status,
                             "VERIFIED_BOUNDED" if expected else "COUNTEREXAMPLE")

    def test_padding_and_existence_joins(self):
        def candidate(kind, swap, keep_pair, anti, null_safe):
            pairs = Join("pairs", "l", "r", kind, (JoinKey("a", "b"),), TRUE)
            side = "left" if keep_pair != swap else "right"
            what = "_anti" if anti else "_semi"
            left, right, x, y = ("s", pairs.id, "c", "b") if swap else (pairs.id, "s", "b", "c")
            joined = Join("j", left, right, side + what, (JoinKey(x, y, null_safe),), TRUE)
            return plan((LEFT, RIGHT, pairs, OTHER, joined), "a" if keep_pair else "c")

        for options in product((False, True), repeat=4):
            swap, keep_pair, anti, null_safe = options
            with self.subTest(swap=swap, keep_pair=keep_pair, anti=anti, null_safe=null_safe):
                a, b = (candidate(kind, *options) for kind in ("left", "inner"))
                self.compare_rejected(a, b, not null_safe and not (keep_pair and anti))

    def test_only_total_branches_that_can_return_a_value_supply_facts(self):
        def candidate(kind, *, earlier=None, null_else=False, inverted=False):
            field = "b" if earlier == "padded" else "d"
            test = Expr("gt", (col(field), ONE))
            condition = Expr("if_present", (test, FALSE if inverted else Expr("bound", depth=0), FALSE),
                             result_type="Bool", nullable=False)
            otherwise = Expr("null", result_type="Int64", nullable=True) if null_else else ONE
            use = Expr("if", (condition, col("b"), otherwise), result_type="Int64", nullable=True)
            left, right = LEFT.id, RIGHT.id
            nodes = [LEFT, RIGHT]
            if earlier == "preserved":
                nodes.append(Filter("known", left, test))
                left = "known"
            elif earlier == "padded":
                nodes.append(Filter("known", right, test))
                right = "known"
            pairs = Join("pairs", left, right, kind, (JoinKey("a", "b"),), TRUE)
            keep = Filter("keep", pairs.id, Expr("exists", (use,)))
            return plan((*nodes, pairs, keep))

        for options, same in (
            (dict(null_else=True), True), (dict(earlier="preserved"), True), ({}, False),
            (dict(earlier="preserved", inverted=True), False), (dict(earlier="padded"), False),
        ):
            with self.subTest(**options):
                a, b = (candidate(kind, **options) for kind in ("left", "inner"))
                self.compare_rejected(a, b, same)

    def test_extremum_can_drop_a_whole_rejected_group_only(self):
        for op, field in product(("min", "max"), ("b", "v")):
            snapshots = []
            for kind in ("left", "inner"):
                join = Join("pairs", "l", "r", kind, (JoinKey("a", "b"),), TRUE)
                trait = AggregateTrait("a", op, "v", "Int64", True, False, False)
                group = Aggregate("g", join.id, ("b",), (trait,), "undefined", False)
                keep = Filter("keep", group.id, exists(field))
                snapshots.append(plan((LEFT, RIGHT, join, group, keep), "v"))
            self.compare_rejected(*snapshots, field == "b")

    def test_decimal_filter_discards_only_strict_padding(self):
        def candidate(kind, filled, intervening):
            dtype = "Decimal(7,2)"
            price = Table("P", (Column("x", "Int64", True), Column("v", dtype, True)), ())
            read = Scan("p", "P", (ScanColumn("x", "k"), ScanColumn("v", "v")), None, None)
            pairs = Join("pairs", "l", "p", kind, (JoinKey("a", "k"),), TRUE)
            factor = Expr("literal", result_type=dtype, value=decimal.Literal("finite", 100), nullable=False)
            price_term = col("v")
            if filled:
                price_term = Expr("if_present", (price_term, Expr("bound", depth=0), factor),
                                  result_type=dtype, nullable=False)
            amount = Expr("mul", (price_term, factor), result_type=dtype, nullable=not filled)
            nodes = [LEFT, read, pairs]
            if intervening:
                # The earlier test lets a padded row through. Only the
                # later one can justify eliminating that row.
                optional = Expr("if_present", (col("v"), Expr("bound", depth=0), factor),
                                result_type=dtype, nullable=False)
                scaled = Expr("mul", (optional, factor), result_type=dtype, nullable=False)
                nodes.append(Filter("early", pairs.id, Expr("gte", (scaled, factor))))
            keep = Filter("pass", nodes[-1].id, Expr("gte", (amount, factor)))
            return replace(plan((*nodes, keep)), tables=(TABLES[0], price))

        for filled, intervening in product((False, True), repeat=2):
            with self.subTest(filled=filled, intervening=intervening):
                a, b = (candidate(kind, filled, intervening) for kind in ("left", "inner"))
                self.compare_rejected(a, b, not filled)

    def test_negated_comparisons_reject_padding_only_when_strict(self):
        for op, null_safe in (("eq", False), ("lt", False), ("eq", True)):
            with self.subTest(op=op, null_safe=null_safe):
                compare = Expr(op, (col("b"), ONE), null_safe=null_safe)
                keep = Filter("selected", "pairs", Expr("not", (compare,)))
                cases = []
                for kind in ("left", "inner"):
                    pairs = Join("pairs", "l", "r", kind, (JoinKey("a", "b"),), TRUE)
                    cases.append(plan((LEFT, RIGHT, pairs, keep)))
                self.compare_rejected(*cases, not null_safe)

    def test_require_both_operands_of_strict_arithmetic(self):
        def candidate(kind, expr, mapped):
            join = Join("pairs", "l", "r", kind, (JoinKey("a", "b"),), TRUE)
            nodes = [LEFT, RIGHT, join]
            if mapped:
                nodes.append(Project("calc", join.id, (Projection("a", col("a")), Projection("v", expr)), False))
                expr = col("v")
            nodes.append(Filter("keep", nodes[-1].id, Expr("exists", (expr,))))
            return plan(tuple(nodes))

        fallback = Expr("if_present", (col("b"), Expr("bound", depth=0), ONE), result_type="Int64", nullable=False)
        for operation, mapped, filled in product(("add", "sub", "mul", "div", "rem"), (False, True), (False, True)):
            with self.subTest(operation=operation, mapped=mapped, filled=filled):
                expr = Expr(operation, (col("d"), fallback if filled else col("b")), result_type="Int64", nullable=True)
                a, b = (candidate(kind, expr, mapped) for kind in ("left", "inner"))
                self.compare_rejected(a, b, not filled)

    def test_cast_and_division_retain_requirements_but_default_precision_does_not(self):
        ratio = Expr("div", (col("a"), col("b")), result_type="Int64", nullable=True)
        for kind in ("Float", "Double"):
            cast = Expr("cast_" + kind.lower(), (ratio,), result_type=kind, source_type="Int64", nullable=True)
            one = Expr("literal", result_type=kind, value=0, nullable=False)
            test = Expr("lt", (cast, one))
            self.assertEqual(required_by_filter(test), {"a", "b"})
            either = Expr("or", (test, exists("b")))
            self.assertEqual(required_by_filter(either), {"b"})
            self.assertFalse(required_by_filter(Expr("eq", (cast, one), null_safe=True)))
        # A missing precision is a default argument of Round.
        rounded = Expr("round_double", (col("x"), col("p")), result_type="Double", nullable=True)
        self.assertNotIn("p", required_by_filter(Expr("exists", (rounded,))))

    @staticmethod
    def example(kind, *, left_side=True, swap_aliases=False, swap_arm=False, check=False,
                test_amount=False, global_group=False, expose=False):
        pairs = Join("pairs", "l", "r", kind, (JoinKey("a", "b"),), TRUE)
        # Pass padding through the preserved input of a second join.
        if left_side:
            extra = Join("extra", pairs.id, "s", "left", (JoinKey("a", "c"),), TRUE)
        else:
            extra = Join("extra", "s", pairs.id, "right", (JoinKey("c", "a"),), TRUE)
        copy = Project("copy", extra.id, (
            Projection("keep", col("a")), Projection("padded", col("b")),
            Projection("checked", col("b"), error_on_null=check, require_total=check),
        ), False)
        columns = ("keep", "padded")
        ports = (UnionInput(copy.id, columns), UnionInput(copy.id, columns[::-1] if swap_arm else columns))
        union = UnionAll("both", ports, ("x", "y"), False)
        output = ("y", "x") if swap_aliases else ("x", "y")
        traits = tuple(AggregateTrait(a, "distinct", b, "Int64", True, False, False)
                       for a, b in zip(union.output, output))
        unique = Aggregate("unique", union.id, union.output, traits, "undefined", True)
        count = AggregateTrait("x", "count", "n", "Uint64", False, False, False)
        group = Aggregate("g", unique.id, () if global_group else ("y",), (count,), "undefined", False)
        passing = Filter("pass", group.id, TRUE)
        predicate = exists("n" if test_amount or global_group else "y")
        keep = Filter("keep", passing.id, predicate)
        nodes = [LEFT, RIGHT, pairs, OTHER, extra, copy, union, unique, group, passing, keep]
        if expose:
            arms = tuple(UnionInput(n.id, ("n",)) for n in (group, keep))
            nodes.append(UnionAll("also_unfiltered", arms, ("n",), False))
        return plan(tuple(nodes), "n")

    def compare(self, equivalent, **options):
        left, right = (self.example(kind, **options) for kind in ("left", "inner"))
        match = signature_match(left, right, before_evaluation=True, row_bound=10**18,
                                schemas=(ValidatedPlan(left).schemas, ValidatedPlan(right).schemas))
        if equivalent:
            self.assertIsNotNone(match)
            self.assertEqual(dict(match.check.facts)["strategy"], "reject_outer_join_padding")
        else:
            self.assertIsNone(match)
        if SOLVER and not options.get("check"):
            raw = build_logical_kernel_problem_for_tests(left, right, 1, 10000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(solve(raw, SOLVER, 1, 10000).status,
                             "VERIFIED_BOUNDED" if equivalent else "COUNTEREXAMPLE")

    def test_require_the_actual_group_key_on_each_private_path(self):
        for options in ({}, {"left_side": False}):
            with self.subTest(**options):
                self.compare(True, **options)
        for option in ("swap_aliases", "swap_arm", "check", "test_amount", "global_group", "expose"):
            with self.subTest(option=option):
                self.compare(False, **{option: True})


class JoinPresenceTest(unittest.TestCase):
    def test_scalar_coverage_follows_distinct_aliases(self):
        body = Scan("body", "L", (ScanColumn("x", "u"), ScanColumn("z", "v")), None, None)
        # Reuse a key name on the opposite value and emit a second copy.
        traits = tuple(AggregateTrait(a, "distinct", b, "Int64", True, False, False)
                       for a, b in (("u", "v"), ("v", "u"), ("u", "another")))
        group = Aggregate("g", body.id, ("u", "v"), traits, "undefined", True)
        for field in ("u", "v", "another"):
            with self.subTest(field=field):
                attach = Join("attach", LEFT.id, group.id, "left", (JoinKey("a", field, True),), TRUE)
                inputs = (LEFT, body, group)
                view = ValidatedPlan(plan((*inputs, attach)))
                covers = field != "u"
                if SOLVER:
                    # Check the inclusion directly. The anti join returns
                    # exactly the produced keys with no matching probe.
                    missing = replace(attach, kind="right_anti")
                    actual = plan((*inputs, missing), field)
                    empty = plan((*inputs, missing, Filter("none", missing.id, FALSE)), field)
                    raw = build_logical_kernel_problem_for_tests(actual, empty, 2, 5000)
                    self.assertIsNone(raw.proof_method)
                    self.assertEqual(solve(raw, SOLVER, 2, 5000).status,
                                     "VERIFIED_BOUNDED" if covers else "COUNTEREXAMPLE")
                self.assertEqual(all_groups_probed(view, attach, ()), covers)

    def compare(self, before, after, *, rule=None, status="VERIFIED_BOUNDED"):
        for first, second in ((before, after), (after, before)):
            match = projection_match(ValidatedPlan(first), ValidatedPlan(second), require_layout_change=False)
            if rule is None:
                self.assertIsNone(match)
            else:
                self.assertEqual(match.observation, "bag")
                self.assertIn(rule, [s.rule for s in match.check.children])
        if SOLVER:
            raw = build_logical_kernel_problem_for_tests(before, after, 2, 10000)
            self.assertIsNone(raw.proof_method)
            result = solve(raw, SOLVER, 2, 10000)
            self.assertEqual(result.status, status, result.reason)

    def test_only_shared_requirements_escape_a_disjunction(self):
        positive = Expr("gt", (col("a"), ONE))
        negative = Expr("lt", (col("a"), ONE))
        # The second branch never reads d.
        test = Expr("or", (Expr("and", (positive, exists("d"))), negative))
        self.assertEqual(required_by_filter(test), {"a"})
        twice = Expr("not", (Expr("not", (test,)),))
        for predicate, group in product((exists("a"), test, twice), (False, True)):
            self.compare(filtered(predicate, False, grouped=group), filtered(predicate, True, grouped=group),
                         rule="required_join_keys")

        null = Expr("null", result_type="Int64", nullable=True)
        for predicate in (Expr("or", (positive, exists("d"))), Expr("not", (exists("a"),)),
                          Expr("eq", (col("a"), null), null_safe=True)):
            self.assertNotIn("a", required_by_filter(predicate))
            self.compare(filtered(predicate, False), filtered(predicate, True), status="COUNTEREXAMPLE")

    def test_static_membership_requires_just_the_lookup(self):
        test = Expr("in", (col("a"), ONE, replace(ONE, value=2)))
        negative = Expr("not", (test,))
        either = Expr("or", (test, Expr("lt", (col("a"), ONE))))
        for predicate in (test, negative, either):
            self.assertEqual(required_by_filter(predicate), {"a"})
            self.compare(filtered(predicate, False), filtered(predicate, True), rule="required_join_keys")
        # The second branch can accept a padded row regardless of a.
        other = Expr("or", (test, exists("d")))
        self.assertFalse(required_by_filter(other))
        self.compare(filtered(other, False), filtered(other, True), status="COUNTEREXAMPLE")
        self.assertEqual(required_by_filter(Expr("in", (col("a"), ONE, col("d")))), {"a"})
        self.assertFalse(required_by_filter(Expr("in_parameter", (col("a"),))))

    def test_distinct_uses_its_declared_aliases_for_presence(self):
        test = Filter("selected", LEFT.id, exists("a"))
        aliases = tuple(AggregateTrait(x, "distinct", y, "Int64", True, False, False)
                        for x, y in (("a", "d"), ("d", "a")))
        group = Aggregate("g", test.id, ("a", "d"), aliases, "undefined", True)

        def make(field, mode):
            join = Join("j", group.id, RIGHT.id, "inner", (JoinKey(field, "b", mode),), TRUE)
            return plan((LEFT, test, group, RIGHT, join), field)

        self.compare(make("d", False), make("d", True), rule="required_join_keys")
        self.compare(make("a", False), make("a", True), status="COUNTEREXAMPLE")

    def test_strict_neighbor_before_or_after_the_changed_site(self):
        for swapped, field in product((False, True), ("a", "b")):
            def make(first=False, second=False):
                return chain(first, second, swapped=swapped, field=field)

            self.compare(make(), make(second=True), rule="required_join_keys")
            self.compare(make(), make(first=True), rule="rejected_null_pairs")
            # Neither change can use the other as an assumed strict comparison.
            self.compare(make(), make(True, True), status="COUNTEREXAMPLE")

    def test_exact_key_match_survives_asymmetric_presence_facts(self):
        # Both plans compare the same values. Only one filter names the
        # exact column read by the key, so independent normalizations
        # would compare a strict key to a NULL-safe key.
        aliases = Project("p", "l", (Projection("a", col("a")), Projection("copy", col("a"))), False)
        join = Join("j", "selected", "r", "inner", (JoinKey("a", "b", True),), TRUE)

        def make(field):
            return plan((LEFT, aliases, Filter("selected", "p", exists(field)), RIGHT, join))

        a, b = map(ValidatedPlan, (make("a"), make("copy")))
        match = projection_match(a, b, require_layout_change=False)
        self.assertEqual(match.observation, "bag")
        self.assertFalse(match.check.children)

    def test_strict_lookup_needs_the_entire_identity_of_the_same_stored_row(self):
        stored = ("id", "tenant", "label", "other")
        key = UniqueKey(("id", "tenant"), True)
        table = Table("items", tuple(Column(k, "Int64", True) for k in stored), (key,))
        first = Scan("first", table.name, tuple(ScanColumn(k, k) for k in stored), None, None)
        peer = Scan("peer", table.name, tuple(ScanColumn(k, "p_" + k) for k in stored), None, None)
        links = (JoinKey("id", "p_id"), JoinKey("tenant", "p_tenant"))

        def make(mode, *, keys=links, kind="left_semi", same=True, tested="label"):
            item = peer if same else replace(peer, table="another")
            tables = (table, *TABLES) if same else (table, replace(table, name=item.table), *TABLES)
            eligible = Join("eligible", item.id, "r", "left_semi", (JoinKey("p_" + tested, "b"),), TRUE)
            matched = Join("matched", first.id, eligible.id, kind, keys, TRUE)
            final = Join("final", matched.id, "s", "inner", (JoinKey("label", "c", mode),), TRUE)
            return replace(plan((first, item, RIGHT, eligible, matched, OTHER, final), "label"), tables=tables)

        for kind in ("left_semi", "inner"):
            self.compare(make(False, kind=kind), make(True, kind=kind), rule="required_join_keys")
        nullable = (links[0], replace(links[1], equal_nulls=True))
        for options in ({"keys": links[:1]}, {"keys": nullable}, {"same": False}, {"tested": "other"},
                        {"kind": "left"}, {"kind": "left_anti"}):
            with self.subTest(options=options):
                self.compare(make(False, **options), make(True, **options), status="COUNTEREXAMPLE")

    def test_shared_scan_has_independent_occurrences_at_two_semi_join_ports(self):
        table = replace(TABLES[0], unique_keys=(UniqueKey(("x",), True),))
        peer = replace(LEFT, id="peer", columns=(ScanColumn("x", "k"), ScanColumn("z", "z")))
        eligible = Join("eligible", peer.id, "s", "left_semi", (JoinKey("z", "c"),), TRUE)
        # RIGHT is shared. The two uses can bind a different b and
        # therefore a different stored L row, even with a unique x.
        has_left = Join("left", "l", "r", "left_semi", (JoinKey("a", "b"),), TRUE)
        has_peer = Join("right", "r", eligible.id, "left_semi", (JoinKey("b", "k"),), TRUE)
        both = Join("both", has_left.id, has_peer.id, "left_semi", (), TRUE)
        target = replace(OTHER, id="target", columns=(ScanColumn("z", "probe"),))

        def make(mode):
            final = Join("final", both.id, target.id, "inner", (JoinKey("d", "probe", mode),), TRUE)
            nodes = (LEFT, RIGHT, OTHER, peer, eligible, has_left, has_peer, both, target, final)
            return replace(plan(nodes, "d"), tables=(table, *TABLES[1:]))

        self.compare(make(False), make(True), status="COUNTEREXAMPLE")

    def test_strict_arithmetic_sibling_after_a_matched_sum(self):
        stored = Column("v", "Decimal(12,2)", True)
        table = replace(TABLES[0], columns=(*TABLES[0].columns, stored))
        scan = replace(LEFT, columns=(*LEFT.columns, ScanColumn("v", "v")))
        trait = AggregateTrait("v", "sum", "sum", "Decimal(35,2)", True, False, False)
        group = Aggregate("g", scan.id, ("a", "d"), (trait,), "undefined", False)

        def make(mode, arg):
            adjusted = Expr("sub", (col(arg), ONE), result_type="Int64", nullable=True)
            output = (Projection("id", col("a")), Projection("adjusted", adjusted), Projection("sum", col("sum")))
            project = Project("p", group.id, output, False)
            first = Join("pairs", "p", "r", "inner", (JoinKey("id", "b", mode),), TRUE)
            second = Join("joined", "pairs", "s", "inner", (JoinKey("adjusted", "c"),), TRUE)
            result = plan((scan, group, project, RIGHT, first, OTHER, second), "sum")
            return replace(result, tables=(table, *TABLES[1:]))

        # A matched Decimal SUM is total on the same visits. The proof
        # still cannot use the result as an independently repeated bag.
        original = make(False, "a")
        nodes = original.plan.node_map()
        self.assertTrue(total_paired_input("joined", nodes, {}))
        self.assertFalse(closed_probe_input("joined", nodes, {}))
        self.compare(original, make(True, "a"), rule="rejected_null_pairs")
        self.compare(make(False, "d"), make(True, "d"), status="COUNTEREXAMPLE")

    def test_private_rejection_cannot_cross_another_use_or_outer_padding(self):
        for options in ({"shared": True}, {"kind": "left"}, {"kind": "right", "swapped": True}, {"field": "d"}):
            self.compare(chain(**options), chain(first=True, **options), status="COUNTEREXAMPLE")
        self.compare(chain(residual=FALSE), chain(first=True, residual=FALSE))

        def guarded(first):
            source = chain(first=first)
            extra = Column("count", "Uint64", False)
            table = replace(TABLES[-1], columns=(*TABLES[-1].columns, extra))
            scan = replace(OTHER, columns=(*OTHER.columns, ScanColumn("count", "n")))
            guard = Project("g", scan.id, (Projection("c", col("c"), require_at_most_one="n"),), False)
            nodes = source.plan.nodes
            result = plan((*nodes[:-2], scan, guard, replace(nodes[-1], right=guard.id)))
            return replace(result, tables=(*TABLES[:-1], table))

        # A new child pair could demand a checked operand on the other
        # port, even though no such pair would pass the parent comparison.
        self.assertIsNone(projection_match(ValidatedPlan(guarded(False)), ValidatedPlan(guarded(True)),
                                           require_layout_change=False))

        # A filter on the right operand cannot survive later NULL extension.
        def padded(mode):
            selected = Filter("selected", "r", exists("b"))
            outer = Join("outer", "l", "selected", "left", (JoinKey("a", "b"),), TRUE)
            probe = Join("probe", "outer", "s", "inner", (JoinKey("b", "c", mode),), TRUE)
            return plan((LEFT, RIGHT, selected, outer, OTHER, probe))

        self.compare(padded(False), padded(True), status="COUNTEREXAMPLE")
