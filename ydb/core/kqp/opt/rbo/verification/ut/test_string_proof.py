import os
import subprocess
import unittest
from dataclasses import replace

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import regexp, replay, smt, smt_process, witness_search
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, Limit, Plan, Project, Projection, Scan, ScanColumn,
    Snapshot, SnapshotError, Sort, SortOrder, StageEdge, Table, UniqueKey, _total_probe_expression, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.stages import Router
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests,
    build_transformation_pair_problem,
    replay_transformation_input, solve,
)


SOLVER = (
    yatest_common.binary_path("contrib/tools/z3/z3")
    if yatest_common is not None
    else os.environ.get("RBO_Z3")
)


def _hash_edge(version):
    return StageEdge(
        id=f"edge-{version}",
        producer="source",
        consumer="root",
        occurrence=0,
        producer_output=0,
        consumer_input=0,
        kind="hash_shuffle",
        keys=("key",),
        hash_function=version,
        use_spilling=False,
    )


def _text_order_snapshot(value_type, literal_type, filter_before_sort, ascending):
    scan = {
        "id": "scan",
        "op": "scan",
        "table": "T",
        "columns": [{"source": "key", "output": "t.key"}],
        "pushed_limit": None,
    }
    filter_node = {
        "id": "filter",
        "op": "filter",
        "input": "scan" if filter_before_sort else "sort",
        "predicate": {
            "kind": "lt",
            "left": {"kind": "column", "column": "t.key"},
            "right": {"kind": "literal", "type": literal_type, "value": "m"},
        },
    }
    sort = {
        "id": "sort",
        "op": "sort",
        "input": "filter" if filter_before_sort else "scan",
        "order": [
            {
                "column": "t.key",
                "ascending": ascending,
                "nulls_first": False,
            }
        ],
        "limit": None,
        "phase": "undefined",
    }
    return parse_snapshot(
        {
            "format": "ydb-rbo-semantic-snapshot",
            "version": 1,
            "schema": {
                "tables": [
                    {
                        "name": "T",
                        "columns": [
                            {"name": "key", "type": value_type, "nullable": True}
                        ],
                        "unique_keys": [],
                    }
                ]
            },
            "plan": {
                "nodes": [scan, filter_node, sort],
                "root": "sort" if filter_before_sort else "filter",
                "output": ["t.key"],
                "subplans": [],
            },
            "stage_graph": None,
        }
    )


def _literal(value, kind="Utf8"):
    return Expr("literal", result_type=kind, nullable=False, value=value)


def _text_call(name, *args, kind="Utf8", nullable=False):
    return Expr("text_call", args, result_type=kind, nullable=nullable, fingerprint=name)


class TextGroupTest(unittest.TestCase):
    def test_group_only_known_atoms_before_ranks_are_assigned(self):
        script = smt.Script()
        encoder = Encoder(script)
        first = Value("Utf8", smt.FALSE, script.string_atom("z"))
        other = Value("Utf8", smt.FALSE, script.string_atom("a"))
        unknown = Value("Utf8", smt.FALSE, script.fresh_constant("unknown", smt.INT))
        self.assertEqual(encoder.same_group(first, first), smt.TRUE)
        self.assertEqual(encoder.same_group(first, other), smt.FALSE)
        self.assertEqual(encoder.same_group(first, unknown), smt.eq(first.value, unknown.value))
        missing = replace(first, is_null=smt.TRUE)
        self.assertEqual(encoder.same_group(first, missing), smt.FALSE)
        self.assertEqual(encoder.same_group(missing, replace(other, is_null=smt.TRUE)), smt.TRUE)


class RegexpTest(unittest.TestCase):
    def test_default_encoding_newlines_and_nuls(self):
        for pattern, text, search, full in (
                ("foo", "afoo", True, False), ("^foo$", "foo\n", False, False),
                ("x$", "x\n", False, False), (r"^x\$", "x$y", True, False),
                ("^.$", "é", False, False), ("^..$", "é", True, True), ("^é.$", "é🙂", True, True),
                ("a.b", "a\0b", True, True), ("a.b", "a\nb", False, False),
                ("^foox?ar$", "fooar", True, True), ("^[a-z]+$", "aBc", False, False),
                ("[^a]+", "a\n", True, False), ("a*a+a", "aa", True, True),
                ("[ab]*", "c", True, False), ("", "x", True, False), ("^$", "", True, True)):
            with self.subTest(pattern=pattern, text=text):
                parsed = regexp.parse(pattern)
                self.assertEqual(parsed.matches(text.encode(), full=False), search)
                self.assertEqual(parsed.matches(text.encode(), full=True), full)

    def test_no_proof_for_invalid_or_unchecked_syntax(self):
        for pattern in ("(", "[", "[^]", "[]", "[z-a]", "a|b", "a$z", "a**", "x+?", r"\w", "\\", "a{2}", "(?i)x"):
            self.assertIsNone(regexp.parse(pattern), pattern)


@unittest.skipUnless(SOLVER, "requires Z3")
class TextFunctionTest(unittest.TestCase):
    def compare(self, left, right, *, gate=None, x_type="Utf8"):
        table = Table("T", (Column("x", x_type, False), Column("y", "Utf8", True), Column("z", "Utf8", True)), ())
        scan = Scan("s", "T", tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None, storage="column")
        source = (scan,) if gate is None else (scan, Filter("f", "s", gate))

        def plan(expr):
            output = Project("p", source[-1].id, (Projection("out", expr),), False)
            return Snapshot((table,), Plan((*source, output), output.id, ("out",), ()))

        a, b = plan(left), plan(right)
        p = build_transformation_pair_problem(a, b, 1, 5000, observation_snapshot=a, explicit_rows=True)
        return solve(p, SOLVER, 1, 5000)

    def test_date_parse_replays_canonical_days_but_leaves_other_spellings_open(self):
        for iso, days in (("1970-01-01", 0), ("2000-02-29", 11016), ("2001-01-12", 11334)):
            exact = _text_call("ParseDate", _literal(iso), kind="Date", nullable=True)
            valid = Expr("eq", (exact, _literal(days, "Date")), null_safe=True)
            self.assertEqual(self.compare(valid, _literal(True, "Bool")).status, "VERIFIED_BOUNDED")
        for value, expected in (("", "VERIFIED_BOUNDED"), ("2001-02-29", "UNKNOWN"), ("+000000", "UNKNOWN")):
            parsed = _text_call("ParseDate", _literal(value), kind="Date", nullable=True)
            self.assertEqual(self.compare(Expr("exists", (parsed,)), _literal(False, "Bool")).status, expected)
        parsed = _text_call("ParseDate", Expr("column", column="x"), kind="Date", nullable=True)
        for dtype in ("String", "Utf8"):
            match = Expr("eq", (parsed, _literal(11334, "Date")), null_safe=True)
            result = self.compare(match, _literal(False, "Bool"), x_type=dtype)
            self.assertEqual(result.status, "COUNTEREXAMPLE")
            self.assertEqual(result.witness["T"][0]["x"], "2001-01-12")

    def test_validation_preserves_matches_against_typed_utf8_inputs(self):
        x = Expr("column", column="x")
        valid = Expr("exists", (_text_call("ValidateUtf8", x, nullable=True),))
        yes = _literal(True, "Bool")
        for source in (Expr("column", column="y"),
                       Expr("parameter", parameter="$p", result_type="Utf8", nullable=True)):
            gate = Expr("eq", (x, source))
            self.assertEqual(self.compare(valid, yes, gate=gate, x_type="String").status, "VERIFIED_BOUNDED")
            # A missing Utf8 input puts no constraint on a String.
            absent = Expr("not", (Expr("exists", (source,)),))
            self.assertEqual(self.compare(valid, yes, gate=absent, x_type="String").status, "UNKNOWN")
        self.assertEqual(self.compare(valid, yes, x_type="String").status, "UNKNOWN")

    def test_utf8_bytes_commutes_with_optional_lift(self):
        def lift(value, kind):
            absent = Expr("null", result_type=kind, nullable=True)
            return Expr("if", (_literal(True, "Bool"), value, absent), result_type=kind, nullable=True)

        def as_bytes(value, nullable):
            return Expr("utf8_bytes", (value,), result_type="String", nullable=nullable)

        table = Table("T", (Column("x", "Utf8", False), Column("y", "Utf8", False)), ())
        scan = Scan("s", "T", tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)

        def plan(text):
            project = Project("p", "s", (Projection("out", text),), False)
            return Snapshot((table,), Plan((scan, project), "p", ("out",), ()), unordered_result=True)

        x = Expr("column", column="x")
        before = plan(lift(as_bytes(x, False), "String"))
        for source in (x, Expr("column", column="y")):
            after = plan(as_bytes(lift(source, "Utf8"), True))
            proof = build_transformation_pair_problem(before, after, 10**18, 5000,
                                                      observation_snapshot=before, structural_only=True)
            self.assertEqual(proof is not None, source == x)
            raw = build_logical_kernel_problem_for_tests(before, after, 1, 5000)
            self.assertEqual(solve(raw, SOLVER, 1, 5000).status,
                             "VERIFIED_BOUNDED" if source == x else "COUNTEREXAMPLE")

    def test_like_conjunction_can_replay_a_row_matching_both_patterns(self):
        text = Expr("utf8_bytes", (Expr("column", column="y"),), result_type="String", nullable=True)

        def like(pattern):
            return _text_call("Like", text, _literal(pattern, "String"), kind="Bool")

        left = Expr("and", (like("%a%b%"), like("%x%y%")))
        right = Expr("and", (like("%a%c%"), like("%x%y%")))
        result = self.compare(left, right)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertIn(result.witness["T"][0]["y"], ("abxy", "xyab", "acxy", "xyac"))

    def test_two_matching_text_values_can_separate_extrema(self):
        table = Table("T", (Column("x", "Utf8", False), Column("y", "Utf8", False)), ())
        scan = Scan("s", "T", (ScanColumn("x", "x"), ScanColumn("y", "y")), None, None)
        x, y = Expr("column", column="x"), Expr("column", column="y")
        check = {"StringContains": str.__contains__, "StartsWith": str.startswith, "EndsWith": str.endswith}
        for fn, field in (("StartsWith", "x"), ("EndsWith", "x"), ("StringContains", "x"),
                          ("StringContains", "y")):
            with self.subTest(fn=fn, field=field):
                keep = _text_call(fn, x, _literal("needle"), kind="Bool")
                if field == "y":
                    # The range admits just one literal. Only x needs
                    # concrete bytes for the containment predicate.
                    keep = Expr("and", (keep, Expr("gte", (y, _literal("P"))), Expr("lt", (y, _literal("Q")))))
                where = Filter("f", "s", keep)

                def plan(function):
                    trait = AggregateTrait(field, function, "out", "Utf8", True, False, False)
                    group = Aggregate("g", "f", (), (trait,), "undefined", False)
                    return Snapshot((table,), Plan((scan, where, group), "g", ("out",), ()))

                a, b = plan("min"), plan("max")
                problem = build_transformation_pair_problem(a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
                result = solve(problem, SOLVER, 2, 5000)
                self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
                rows = result.witness["T"]
                self.assertEqual(len({row[field] for row in rows}), 2)
                for row in rows:
                    self.assertTrue(check[fn](row["x"], "needle"))
                    if field == "y":
                        self.assertTrue("P" <= row["y"] < "Q")
                replayed = replay_transformation_input(a, b, 2, SOLVER, result.witness, observation_snapshot=a)
                self.assertEqual(replayed.status, "COUNTEREXAMPLE", replayed.reason)

    def test_short_text_hint_does_not_constrain_a_required_unique_key(self):
        table = Table("T", (Column("id", "String", False), Column("v", "String", False)),
                      (UniqueKey(("id",), False),))
        scan = Scan("s", "T", (ScanColumn("v", "v"),), None, None)
        keep = _text_call("StartsWith", Expr("column", column="v"), _literal("a", "String"), kind="Bool")
        where = Filter("f", "s", keep)
        distinct = Aggregate("g", "f", ("v",), (), "undefined", False)
        a = Snapshot((table,), Plan((scan, where, distinct), "g", ("v",), ()))
        b = Snapshot((table,), Plan((scan, where), "f", ("v",), ()))
        problem = build_transformation_pair_problem(a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
        # The short sample gives both id cells the same value. A witness
        # requires two identical payloads with distinct primary keys.
        self.assertEqual([name for name, _ in witness_search.literal_text(problem)],
                         ["short_text_input", "literal_input"])
        verdict = solve(problem, SOLVER, 2, 5000)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE")
        first, second = verdict.witness["T"]
        self.assertNotEqual(first["id"], second["id"])
        self.assertEqual(first["v"], second["v"])
        self.assertTrue(first["v"].startswith("a"))

    def test_short_join_sample_still_checks_the_date_and_the_measure(self):
        sales = Table("A", (Column("id", "Int32", False), Column("v", "Int32", False)),
                      (UniqueKey(("id",), False),))
        days = Table("B", (Column("d", "Int32", False), Column("day", "Utf8", False)),
                     (UniqueKey(("d",), False),))
        source = (
            Scan("a", "A", (ScanColumn("id", "id"), ScanColumn("v", "v")), None, None),
            Scan("b", "B", (ScanColumn("d", "d"), ScanColumn("day", "day")), None, None),
            Join("j", "a", "b", "inner", (JoinKey("id", "d", False),), _literal(True, "Bool")),
        )

        def plan(test):
            return Snapshot((sales, days), Plan((*source, Filter("f", "j", test)), "f", ("id",), ()))

        date = _text_call("ParseDate", Expr("column", column="day"), kind="Date", nullable=True)
        match = Expr("eq", (date, _literal(11334, "Date")), null_safe=True)
        for value in (1, 7):
            measure = Expr("eq", (Expr("column", column="v"), _literal(value, "Int32")))
            a, b = plan(Expr("and", (match, measure))), plan(_literal(False, "Bool"))
            p = build_transformation_pair_problem(a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
            hint = witness_search.short_text_join(p)
            self.assertIsNotNone(hint)
            suggestion = replay.Suggestion(replay.SearchKind.TEXT_JOIN, hint)
            sampled = replay.confirm_witness(p, SOLVER, p.witness_values(), smt_process.SolverBudget.start(5000),
                                             suggestion=suggestion)
            self.assertEqual(sampled is not None, value == 1)
            verdict = solve(p, SOLVER, 2, 5000)
            self.assertEqual(verdict.status, "COUNTEREXAMPLE")
            dates = {row["d"] for row in verdict.witness["B"] if row["day"] == "2001-01-12"}
            self.assertTrue(any(row["id"] in dates and row["v"] == value for row in verdict.witness["A"]))

    def test_date_join_hint_can_feed_two_days_at_a_decimal_price(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import AggregateTrait

        dtype = "Decimal(7,2)"
        sales = Table("A", (Column("ref", "Int32", False), Column("site", "Int32", False),
                            Column("price", dtype, False)), (UniqueKey(("ref", "site"), False),))
        days = Table("B", (Column("id", "Int32", False), Column("day", "Utf8", False)),
                     (UniqueKey(("id",), False),))
        a = Scan("a", "A", tuple(ScanColumn(k, k) for k in ("ref", "site", "price")), None, None)
        b = Scan("b", "B", (ScanColumn("id", "id"), ScanColumn("day", "day")), None, None)
        join = Join("j", "a", "b", "inner", (JoinKey("ref", "id"),), _literal(True, "Bool"))
        date = _text_call("ParseDate", Expr("column", column="day"), kind="Date", nullable=True)
        match = Expr("or", tuple(Expr("eq", (date, _literal(d, "Date")), null_safe=True) for d in (11334, 11335)))
        count = AggregateTrait("ref", "count", "n", "Uint64", False, True, False)
        group = Aggregate("g", "f", ("site",), (count,), "undefined", False)
        both = Expr("eq", (Expr("column", column="n"), _literal(2, "Uint64")))

        def plan(price, keep):
            cost = _literal(decimal.Literal(decimal.FINITE, price), dtype)
            gate = Expr("eq", (Expr("column", column="price"), cost))
            scan = Filter("f", "j", Expr("and", (match, gate)))
            nodes = a, b, join, scan, group, Filter("having", "g", both if keep else _literal(False, "Bool"))
            return Snapshot((sales, days), Plan(nodes, "having", ("site",), ()))

        for price in (100, 125):
            left, right = plan(price, True), plan(price, False)
            p = build_transformation_pair_problem(left, right, 2, 5000, observation_snapshot=left, explicit_rows=True)
            hint = witness_search.short_text_join(p)
            self.assertIsNotNone(hint)
            suggestion = replay.Suggestion(replay.SearchKind.TEXT_JOIN, hint)
            sample = replay.confirm_witness(p, SOLVER, p.witness_values(), smt_process.SolverBudget.start(5000),
                                            suggestion=suggestion)
            self.assertEqual(sample is not None, price == 100)
            verdict = solve(p, SOLVER, 2, 5000)
            self.assertEqual(verdict.status, "COUNTEREXAMPLE")
            self.assertEqual([row["price"] for row in verdict.witness["A"]], [price, price])
            self.assertEqual({row["day"] for row in verdict.witness["B"]}, {"2001-01-12", "2001-01-13"})

    def test_one_repeated_date_table_can_supply_a_missing_secondary_key(self):
        sales = Table("A", (Column("ref", "Int32", False),), ())
        days = Table("B", (Column("id", "Int32", False), Column("week", "Int32", True),
                           Column("day", "Utf8", False)), (UniqueKey(("id",), False),))
        date = _text_call("ParseDate", Expr("column", column="day"), kind="Date", nullable=True)
        keep = Expr("and", (Expr("eq", (date, _literal(11334, "Date")), null_safe=True),
                            Expr("eq", (Expr("column", column="id"), _literal(2, "Int32")))))
        truth = _literal(True, "Bool")
        source = (
            Scan("a", "A", (ScanColumn("ref", "ref"),), None, None),
            Scan("b", "B", tuple(ScanColumn(k, k) for k in ("id", "week", "day")), None, None),
            Join("j", "a", "b", "inner", (JoinKey("ref", "id"),), truth),
            Filter("f", "j", keep),
            Scan("c", "B", (ScanColumn("week", "w"),), None, None),
        )

        def plan(equal_nulls):
            probe = Join("p", "f", "c", "left_semi", (JoinKey("week", "w", equal_nulls),), truth)
            return Snapshot((sales, days), Plan((*source, probe), "p", ("ref",), ()))

        a, b = plan(False), plan(True)
        bound = TableRowBounds(2, {"A": 1})
        p = build_transformation_pair_problem(a, b, bound, 5000, observation_snapshot=a, explicit_rows=True)
        hint = witness_search.short_text_join(p)
        self.assertIsNotNone(hint)
        suggestion = replay.Suggestion(replay.SearchKind.TEXT_JOIN, hint)
        self.assertIsNotNone(replay.confirm_witness(p, SOLVER, p.witness_values(),
                                                   smt_process.SolverBudget.start(5000), suggestion=suggestion))
        verdict = solve(p, SOLVER, bound, 5000)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE")
        self.assertEqual(verdict.witness["A"], [{"ref": 2}])
        self.assertIn({"id": 2, "week": None, "day": "2001-01-12"}, verdict.witness["B"])

    def test_integer_round_trip_requires_destination_range(self):
        x = Expr("column", column="x")
        for source in ("Int64", "Uint64"):
            for kind in ("String", "Utf8"):
                formatted = _text_call("FormatInteger", x, kind=kind)
                for target in ("Int8", "Uint8", "Int16", "Uint16", "Int32", "Uint32"):
                    parsed = _text_call("ParseInteger", formatted, kind=target, nullable=True)
                    cast = Expr("cast_integral", (x,), result_type=target, nullable=True)
                    self.assertEqual(self.compare(parsed, cast, x_type=source).status, "VERIFIED_BOUNDED")
                present = Expr("exists", (_text_call("ParseInteger", formatted, kind=source, nullable=True),))
                self.assertEqual(self.compare(present, _literal(True, "Bool"), x_type=source).status, "VERIFIED_BOUNDED")
                narrowed = _text_call("ParseInteger", formatted, kind="Uint32", nullable=True)
                fits = Expr("exists", (narrowed,))
                self.assertEqual(self.compare(fits, _literal(True, "Bool"), x_type=source).status, "COUNTEREXAMPLE")

    def test_parser_width_change_has_a_concrete_overflow_witness(self):
        x = Expr("column", column="x")

        def accepted(kind):
            return Expr("exists", (_text_call("ParseInteger", x, kind=kind, nullable=True),))

        for width, wider in ((8, 16), (16, 32), (32, 64)):
            result = self.compare(accepted(f"Uint{width}"), accepted(f"Uint{wider}"))
            self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "function_independent"))
            value = int(result.witness["T"][0]["x"])
            self.assertTrue(2**width <= value < 2**wider)

    def test_integer_parser_rejects_bad_bytes_and_overflow(self):
        for text, kind, expected in (
            ("-0", "Int8", 0), ("-0", "Uint8", None), ("+000255", "Uint8", 255), ("256", "Uint8", None),
            ("-128", "Int8", -128), ("-129", "Int8", None), ("0" * 1000 + "1", "Int8", 1),
            (" 2", "Uint32", None), ("2\n", "Int32", None), ("+", "Uint32", None), ("１", "Int32", None),
            ("2\x00", "Uint64", None), ("0x2", "Int32", None), ("", "Int64", None), ("9" * 80, "Int64", None),
            (str(2**64 - 1), "Uint64", 2**64 - 1), (str(2**64), "Uint64", None),
            (str(-(2**63)), "Int64", -(2**63)), (str(-(2**63) - 1), "Int64", None),
        ):
            with self.subTest(text=text, kind=kind):
                parsed = _text_call("ParseInteger", _literal(text), kind=kind, nullable=True)
                if expected is None:
                    check = Expr("not", (Expr("exists", (parsed,)),))
                else:
                    check = Expr("eq", (parsed, _literal(expected, kind)), null_safe=True)
                self.assertEqual(self.compare(check, _literal(True, "Bool")).status, "VERIFIED_BOUNDED")

    def test_parsing_and_reformatting_need_not_preserve_spelling(self):
        text = _literal("+001")
        parsed = _text_call("ParseInteger", text, kind="Int64", nullable=True)
        canonical = _text_call("FormatInteger", parsed, nullable=True)
        for spelling, expected in (("1", "VERIFIED_BOUNDED"), ("+001", "COUNTEREXAMPLE")):
            match = Expr("eq", (canonical, _literal(spelling)), null_safe=True)
            self.assertEqual(self.compare(match, _literal(True, "Bool")).status, expected)
        y = Expr("column", column="y")
        parsed = _text_call("ParseInteger", y, kind="Int64", nullable=True)
        present = Expr("exists", (_text_call("FormatInteger", parsed, nullable=True),))
        self.assertEqual(self.compare(present, Expr("exists", (parsed,))).status, "VERIFIED_BOUNDED")

    def test_regexp_distinguishes_full_match_and_unanchored_search(self):
        x = Expr("column", column="x")
        y = Expr("column", column="y")
        arg = Expr("utf8_bytes", (y,), result_type="String", nullable=True)
        pattern = _literal(".*foo.*", "String")
        full = _text_call("Re2.Match", arg, pattern, kind="Bool")
        grep = _text_call("Re2.Grep", arg, pattern, kind="Bool")
        result = self.compare(full, grep)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        witness = result.witness["T"][0]["y"]
        self.assertIn("foo", witness)
        self.assertIn("\n", witness)
        absent = Expr("not", (Expr("exists", (y,)),))
        for test in (full, grep):
            self.assertEqual(self.compare(test, _literal(False, "Bool"), gate=absent).status, "VERIFIED_BOUNDED")
        for bad in (x, _literal("(", "String"), _literal("a|b", "String"), _literal("x" * 257, "String")):
            with self.assertRaisesRegex(SnapshotError, "checked literal"):
                self.compare(_text_call("Re2.Grep", arg, bad, kind="Bool"), grep, x_type="String")

    def test_compiled_like_distinguishes_case_and_quotes_parentheses(self):
        y = Expr("column", column="y")
        arg = Expr("utf8_bytes", (y,), result_type="String", nullable=True)
        for text, example in (("UID%002", "uid002"), ("A(_)%Z", "a(1)z")):
            pattern = _literal(text, "String")
            like = _text_call("Like", arg, pattern, kind="Bool")
            ilike = _text_call("ILike", arg, pattern, kind="Bool")
            self.assertEqual(self.compare(like, ilike).status, "COUNTEREXAMPLE")
            gate = Expr("eq", (y, _literal(example)))
            for call, expected in ((like, False), (ilike, True)):
                self.assertEqual(self.compare(call, _literal(expected, "Bool"), gate=gate).status, "VERIFIED_BOUNDED")
        for text in ("é", "A\\_", "x" * 129):
            self.assertIsNone(regexp.parse_like(text))

    def test_simple_ilike_checks_bytes_and_returns_false_on_null(self):
        x, y = Expr("column", column="x"), Expr("column", column="y")
        needle = _literal("fOo", "String")
        examples = {"StringContainsIgnoreCase": {"FOo", "Fooé", "éfoo", "\0fooé"},
                    "StartsWithIgnoreCase": {"FOo", "Fooé"},
                    "EndsWithIgnoreCase": {"FOo", "éfoo"},
                    "EqualsIgnoreCase": {"FOo"}}
        for name, matches in examples.items():
            optional = _text_call(name, y, needle, kind="Bool")
            absent = Expr("not", (Expr("exists", (y,)),))
            self.assertEqual(self.compare(Expr("not", (optional,)), _literal(True, "Bool"), gate=absent).status,
                             "VERIFIED_BOUNDED")
            call = _text_call(name, x, needle, kind="Bool")
            for value in ("FOo", "Fooé", "éfoo", "\0fooé", "f\0o", "fÖo"):
                gate = Expr("eq", (x, _literal(value)))
                with self.subTest(name=name, value=value):
                    result = self.compare(call, _literal(value in matches, "Bool"), gate=gate)
                    self.assertEqual(result.status, "VERIFIED_BOUNDED")

    def test_simple_ilike_witness_distinguishes_anchors_without_a_gate(self):
        x = Expr("column", column="x")
        for pattern in ("foo", "xxx", "xy"):
            needle = _literal(pattern, "String")
            contains = _text_call("StringContainsIgnoreCase", x, needle, kind="Bool")
            prefix = _text_call("StartsWithIgnoreCase", x, needle, kind="Bool")
            changed = self.compare(contains, prefix)
            self.assertEqual(changed.status, "COUNTEREXAMPLE")
            value = changed.witness["T"][0]["x"].lower()
            self.assertIn(pattern, value)
            self.assertFalse(value.startswith(pattern))

    def test_simple_ilike_requires_a_supported_ascii_needle(self):
        x = Expr("column", column="x")
        for needle in (x, _literal("é", "String"), _literal("a\0b", "String"), _literal("", "String")):
            with self.assertRaisesRegex(SnapshotError, "ASCII predicate"):
                call = _text_call("EqualsIgnoreCase", x, needle, kind="Bool")
                self.compare(call, _literal(True, "Bool"), x_type="String")

    def test_unicode_length_counts_code_points_and_preserves_nulls(self):
        x, y = Expr("column", column="x"), Expr("column", column="y")
        for value in ("", "abc", "é", "e\u0301", "é\x00𐐀"):
            n = _text_call("Unicode.GetLength", x, kind="Uint64")
            gate = Expr("eq", (x, _literal(value)))
            self.assertEqual(self.compare(n, _literal(len(value), "Uint64"), gate=gate).status, "VERIFIED_BOUNDED")
            if not value.isascii():
                changed = self.compare(n, _literal(len(value.encode()), "Uint64"), gate=gate)
                self.assertEqual(changed.status, "COUNTEREXAMPLE")
        length = _text_call("Unicode.GetLength", y, kind="Uint64", nullable=True)
        self.assertEqual(self.compare(Expr("exists", (length,)), Expr("exists", (y,))).status, "VERIFIED_BOUNDED")

    def test_byte_substring_clips_without_wrapping_and_preserves_nulls(self):
        x = Expr("column", column="x")
        zero = _literal(0, "Uint32")
        one = _literal(1, "Uint32")
        end = _literal(2**32 - 1, "Uint32")
        null = Expr("null", result_type="Uint32", nullable=True)
        empty = _literal("", "String")
        size = _text_call("Size", x, kind="Uint32")

        def part(offset, length):
            return _text_call("Substring", x, offset, length, kind="String")

        for sliced, expected in ((part(null, null), x), (part(zero, size), x), (part(size, one), empty),
                                 (part(end, end), empty), (part(one, zero), empty)):
            with self.subTest(offset=sliced.args[1].value, length=sliced.args[2].value):
                self.assertEqual(self.compare(sliced, expected, x_type="String").status, "VERIFIED_BOUNDED")
        y = Expr("column", column="y")
        data = Expr("utf8_bytes", (y,), result_type="String", nullable=True)
        part_y = _text_call("Substring", data, null, null, kind="String", nullable=True)
        self.assertEqual(self.compare(part_y, data).status, "VERIFIED_BOUNDED")

    def test_byte_and_code_point_slices_ground_only_representable_values(self):
        x = Expr("column", column="x")
        source = Expr("utf8_bytes", (x,), result_type="String", nullable=False)
        gate = Expr("eq", (x, _literal("é☀😀")))

        def part(start, count):
            return _text_call("Substring", source, _literal(start, "Uint32"), _literal(count, "Uint32"), kind="String")

        for start, count, text in ((0, 2, "é"), (2, 3, "☀"), (5, 2**32 - 1, "😀")):
            got = self.compare(part(start, count), _literal(text, "String"), gate=gate)
            self.assertEqual(got.status, "VERIFIED_BOUNDED")
        one = _literal(1, "Uint64")
        char = _text_call("Unicode.Substring", x, one, one)
        self.assertEqual(self.compare(char, _literal("☀"), gate=gate).status, "VERIFIED_BOUNDED")
        cut = part(0, 1)
        size = _text_call("Size", cut, kind="Uint32")
        self.assertEqual(self.compare(size, _literal(1, "Uint32"), gate=gate).status, "VERIFIED_BOUNDED")
        # No UTF-8 literal represents the first byte on its own. Do not
        # substitute a replacement character or silently drop that byte.
        self.assertEqual(self.compare(cut, _literal("a", "String"), gate=gate).status, "UNKNOWN")

    def test_byte_slice_witness_places_the_target_at_the_requested_offset(self):
        x = Expr("column", column="x")
        part = _text_call("Substring", x, _literal(1, "Uint32"), _literal(5, "Uint32"), kind="String")
        target = Expr("eq", (part, _literal("85669", "String")))
        result = self.compare(target, _literal(False, "Bool"), x_type="String")
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness["T"][0]["x"].encode()[1:6], b"85669")

    def test_pattern_search_uses_actual_operands_after_unrelated_literals(self):
        x, y = Expr("column", column="x"), Expr("column", column="y")
        gate = Expr("or", tuple(Expr("eq", (x, _literal(f"other-{i}"))) for i in range(18)))
        data = Expr("utf8_bytes", (y,), result_type="String", nullable=True)
        like = _text_call("Like", data, _literal("%(200%)%", "String"), kind="Bool")
        contains = _text_call("StringContains", y, _literal("(USA)"), kind="Bool", nullable=True)
        both = Expr("and", (like, contains))
        result = self.compare(both, Expr("and", (like, _literal(False, "Bool"), contains)), gate=gate)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        sample, = result.witness["T"]
        self.assertIn("(USA)", sample["y"])
        self.assertIn("(200)", sample["y"])
        parsed = _text_call("ParseDate", y, kind="Date", nullable=True)
        match = Expr("eq", (parsed, _literal(11334, "Date")), null_safe=True)
        dated = self.compare(match, _literal(False, "Bool"), gate=gate)
        self.assertEqual(dated.status, "COUNTEREXAMPLE")
        self.assertEqual(dated.witness["T"][0]["y"], "2001-01-12")

    def test_unicode_substring_skips_offset_then_length(self):
        x = Expr("column", column="x")
        n = _text_call("Unicode.GetLength", x, kind="Uint64")
        null = Expr("null", result_type="Uint64", nullable=True)
        one = _literal(1, "Uint64")
        huge = _literal(2**64 - 1, "Uint64")

        def part(offset, length):
            return _text_call("Unicode.Substring", x, offset, length)

        for sliced, expected in ((part(null, null), x), (part(null, n), x),
                                 (part(n, huge), _literal("")), (part(huge, one), _literal(""))):
            self.assertEqual(self.compare(sliced, expected).status, "VERIFIED_BOUNDED")
        gate = Expr("eq", (x, _literal("é☀😀")))
        for length, expected in ((huge, 2), (null, 2), (one, 1)):
            count = _text_call("Unicode.GetLength", part(one, length), kind="Uint64")
            self.assertEqual(self.compare(count, _literal(expected, "Uint64"), gate=gate).status, "VERIFIED_BOUNDED")

    def test_unicode_literal_mappings_and_replay(self):
        x = Expr("column", column="x")
        for op, value, expected in (
            ("ToUpper", "a b\0C", "A B\0C"),
            ("ToLower", "ABC", "abc"),
            ("ToTitle", "aB CD", "Ab cd"),
            ("ToTitle", " aB", " ab"),
            ("Strip", " \f\v\t\n\0aB\r\n", "\0aB"),
        ):
            with self.subTest(op=op, value=value):
                expr = _text_call("Unicode." + op, x)
                gate = Expr("eq", (x, _literal(value)))
                self.assertEqual(self.compare(expr, _literal(expected), gate=gate).status, "VERIFIED_BOUNDED")
                result = self.compare(expr, x, gate=gate)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertEqual(result.witness["T"][0]["x"], value)

    def test_unicode_mapping_outside_ascii_stays_open(self):
        x = Expr("column", column="x")
        gate = Expr("eq", (x, _literal("ß")))
        upper = _text_call("Unicode.ToUpper", x)
        # Python expands this character. YDB uses its own one-code-point table.
        self.assertEqual(self.compare(upper, _literal("SS"), gate=gate).status, "UNKNOWN")

    def test_unicode_case_suggests_an_input_with_a_known_output(self):
        x = Expr("column", column="x")
        upper = _text_call("Unicode.ToUpper", x)
        result = self.compare(upper, x)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        value = result.witness["T"][0]["x"]
        self.assertTrue(value.isascii())
        self.assertNotEqual(value.upper(), value)
        # ASCII byte mappings also apply after a non-ASCII first byte.
        title = _text_call("String.AsciiToTitle", x, kind="String")
        gate = Expr("eq", (x, _literal("ÉAbC", "String")))
        result = self.compare(title, _literal("Éabc", "String"), gate=gate, x_type="String")
        self.assertEqual(result.status, "VERIFIED_BOUNDED")

    def test_unicode_replace_uses_non_overlapping_matches(self):
        x = Expr("column", column="x")
        for value, pattern, expected in (("aaa", "aa", "xa"), ("éé", "é", "xx"), ("ab", "", "ab")):
            expr = _text_call("Unicode.ReplaceAll", x, _literal(pattern), _literal("x"))
            gate = Expr("eq", (x, _literal(value)))
            self.assertEqual(self.compare(expr, _literal(expected), gate=gate).status, "VERIFIED_BOUNDED")
            self.assertEqual(self.compare(expr, _literal(""), gate=gate).status, "COUNTEREXAMPLE")

    def test_unicode_replace_checks_bytes_and_empty_pattern(self):
        x = Expr("column", column="x")
        same = _text_call("Unicode.ReplaceAll", x, _literal(""), _literal("added"))
        self.assertEqual(self.compare(same, x).status, "VERIFIED_BOUNDED")
        smaller = _text_call("Unicode.ReplaceAll", x, _literal("é"), _literal("ab"))

        def size(term):
            return _text_call("Size", term, kind="Uint32")

        test = Expr("lte", (size(smaller), size(x)))
        self.assertEqual(self.compare(test, _literal(True, "Bool")).status, "VERIFIED_BOUNDED")
        for needle in (x, _literal("a")):
            longer = _text_call("Unicode.ReplaceAll", x, needle, _literal("é"))
            with self.assertRaisesRegex(SnapshotError, "non-growing"):
                self.compare(longer, x)
        with self.assertRaisesRegex(SnapshotError, "Utf8"):
            self.compare(_text_call("Unicode.GetLength", x, kind="Uint64"), _literal(0, "Uint64"), x_type="String")

    def test_ascii_case_preserves_length_but_operations_differ(self):
        x = Expr("column", column="x")
        lower = _text_call("String.AsciiToLower", x, kind="String")
        title = _text_call("String.AsciiToTitle", x, kind="String")

        def size(term):
            return _text_call("Size", term, kind="Uint32")

        self.assertEqual(self.compare(size(lower), size(x), x_type="String").status, "VERIFIED_BOUNDED")
        result = self.compare(lower, title, x_type="String")
        self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "function_independent"))
        raw = _literal("a\x00B ÄZ", "String")
        title = _text_call("String.AsciiToTitle", raw, kind="String")
        self.assertEqual(self.compare(title, _literal("A\x00b Äz", "String")).status, "VERIFIED_BOUNDED")

    def test_literal_facts_use_actual_bytes(self):
        full = _literal("東京\x00é")
        for expr, value in (
            (_text_call("Size", full, kind="Uint32"), _literal(9, "Uint32")),
            (_text_call("StartsWith", full, _literal("東"), kind="Bool"), _literal(True, "Bool")),
            (_text_call("EndsWith", full, _literal("e\u0301"), kind="Bool"), _literal(False, "Bool")),
            (_text_call("StringContains", full, _literal("京\x00"), kind="Bool"), _literal(True, "Bool")),
            (_text_call("Concat", _literal("東京"), _literal("\x00é")), full),
            (Expr("exists", (_text_call("ValidateUtf8", _literal("東", "String"), nullable=True),)),
             _literal(True, "Bool")),
        ):
            with self.subTest(expr=expr):
                self.assertEqual(self.compare(expr, value).status, "VERIFIED_BOUNDED")
        wrong = self.compare(_text_call("Size", full, kind="Uint32"), _literal(4, "Uint32"))
        self.assertEqual((wrong.status, wrong.witness_method), ("COUNTEREXAMPLE", "function_independent"))

    def test_concat_cancels_only_a_common_operand_and_preserves_nulls(self):
        x, y, z = (Expr("column", column=c) for c in "xyz")
        for prefix in (True, False):
            def joined(term):
                args = (x, term) if prefix else (term, x)
                return _text_call("Concat", *args, nullable=True)

            cmp = Expr("eq", (joined(y), joined(z)))
            self.assertEqual(self.compare(cmp, Expr("eq", (y, z))).status, "VERIFIED_BOUNDED")
        # A constraint on the result alone would incorrectly disallow this split.
        a = _text_call("Concat", _literal("ab"), _literal("c"))
        b = _text_call("Concat", _literal("a"), _literal("bc"))
        self.assertNotEqual(self.compare(a, b).status, "COUNTEREXAMPLE")
        same = Expr("eq", (a, b))
        gate = Expr("eq", (x, _literal("abc")))
        self.assertEqual(self.compare(same, _literal(True, "Bool"), gate=gate).status, "VERIFIED_BOUNDED")
        self.assertEqual(self.compare(same, _literal(False, "Bool"), gate=gate).status, "COUNTEREXAMPLE")

    def test_byte_predicates_are_total_only_for_total_arguments(self):
        y = Expr("column", column="y")
        empty = _literal("")
        joined = _text_call("Concat", y, _literal("a"), nullable=True)
        for name in ("StartsWith", "EndsWith", "StringContains"):
            with self.subTest(name=name):
                test = _text_call(name, y, empty, kind="Bool", nullable=True)
                self.assertTrue(_total_probe_expression(test))
                self.assertFalse(_total_probe_expression(replace(test, args=(joined, empty))))
                # A total predicate may still produce NULL.
                present = Expr("exists", (test,))
                self.assertEqual(self.compare(present, Expr("exists", (y,))).status, "VERIFIED_BOUNDED")

    def test_fixed_text_inputs_still_need_independent_confirmation(self):
        from unittest import mock
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import text_predicates, verify

        table = Table("T", (Column("x", "Utf8", False),), ())
        scan = Scan("s", "T", (ScanColumn("x", "x"),), None, None)
        starts = _text_call("StartsWith", Expr("column", column="x"), _literal("a"), kind="Bool")

        def plan(test):
            return Snapshot((table,), Plan((scan, Filter("f", "s", test)), "f", ("x",), ()))

        left, right = plan(starts), plan(_literal(False, "Bool"))

        def check(value):
            return verify.replay_transformation_input(
                left, right, 1, SOLVER, {"T": [{"x": value}]}, observation_snapshot=left, timeout_ms=5000)

        with mock.patch.object(smt_process, "query_obligation", wraps=smt_process.query_obligation) as calls:
            hit = check("a")
        self.assertEqual(hit.status, "COUNTEREXAMPLE")
        self.assertEqual(hit.witness, {"T": [{"x": "a"}]})
        queries = [call.args[4].name for call in calls.call_args_list]
        self.assertIn("restricted_input", queries)
        self.assertIn("agreement_on_candidate", queries)
        self.assertNotIn("literal_input", queries)
        self.assertEqual(check("").status, "WITNESS_NOT_REPRODUCED")
        # A supplied string can participate in the ordinary ground
        # evaluations even if neither plan contains that literal.
        self.assertEqual(check("not-a-literal").status, "WITNESS_NOT_REPRODUCED")
        self.assertEqual(check("a-new-value").status, "COUNTEREXAMPLE")
        # A supplied argument outranks shorter, unrelated literals.
        with mock.patch.object(text_predicates, "_MAX_SAMPLES", 1):
            self.assertEqual(check("not-a-literal").status, "WITNESS_NOT_REPRODUCED")
            self.assertEqual(check("a-new-value").status, "COUNTEREXAMPLE")
        # Having a rank still gives no answer for calls outside the
        # sampled alphabet. A favorable interpretation cannot suffice.
        with mock.patch.object(text_predicates, "_MAX_SAMPLES", 0):
            self.assertEqual(check("not-a-literal").status, "UNKNOWN")
            self.assertEqual(check("a-new-value").status, "UNKNOWN")

    def test_input_text_uses_literal_order_and_preserves_nulls(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import verify

        table = Table("T", (Column("x", "Utf8", True), Column("y", "Utf8", True)), ())
        scan = Scan("s", "T", tuple(ScanColumn(c, c) for c in ("x", "y")), None, None)

        def plan(test):
            return Snapshot((table,), Plan((scan, Filter("f", "s", test)), "f", ("x", "y"), ()))

        left = plan(Expr("lt", (Expr("column", column="x"), Expr("column", column="y"))))
        right = plan(_literal(False, "Bool"))
        for x, y in (("x", "x"), ("x", "a"), ("a", "x"), ("e\u0301", "é"), ("", "\0"), (None, "z"), ("", None)):
            with self.subTest(x=x, y=y):
                data = {"T": [{"x": x, "y": y}]}
                # The reference evaluator sees fresh column variables.
                # Add the supplied values only after building both plans.
                raw = verify.build_transformation_pair_problem(
                    left, right, 1, 5000, observation_snapshot=left, explicit_rows=True)
                reference = verify.replay_input(raw, SOLVER, data, timeout_ms=5000)
                fixed = verify.replay_transformation_input(
                    left, right, 1, SOLVER, data, observation_snapshot=left, timeout_ms=5000)
                self.assertEqual(fixed.status, reference.status)
                if x is not None and y is not None and x.encode() < y.encode():
                    self.assertEqual(fixed.status, "COUNTEREXAMPLE")
                    self.assertEqual(fixed.witness, data)
                else:
                    self.assertEqual(fixed.status, "WITNESS_NOT_REPRODUCED")

    def test_unknown_byte_content_cannot_witness_a_difference(self):
        x = Expr("column", column="x")
        # These agree for every input, including those outside the literal set.
        empty = _literal("")
        result = self.compare(_text_call("StartsWith", x, empty, kind="Bool"),
                              _text_call("StringContains", x, empty, kind="Bool"))
        self.assertNotEqual(result.status, "COUNTEREXAMPLE")
        # A one-byte input containing "x" also starts with it. An arbitrary
        # function value at a nonliteral rank cannot refute this fact.
        a = _text_call("StartsWith", x, _literal("x"), kind="Bool")
        b = _text_call("StringContains", x, _literal("x"), kind="Bool")
        size = _text_call("Size", x, kind="Uint32")
        result = self.compare(a, b, gate=Expr("eq", (size, _literal(1, "Uint32"))))
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIsNone(result.witness)
        # A generated literal is different. Its exact bytes are known.
        result = self.compare(a, b)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        sample = result.witness["T"][0]["x"]
        self.assertIn("x", sample)
        self.assertFalse(sample.startswith("x"))
        # This literal occurs in a predicate, so the UF on this input
        # really is constrained. Replay must preserve that predicate.
        result = self.compare(a, b, gate=Expr("eq", (x, _literal("ax"))))
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness["T"][0]["x"], "ax")

    def test_concat_replay_checks_outer_failure_and_keeps_inner_exclusions(self):
        x, y = Expr("column", column="x"), Expr("column", column="y")

        def name(sep):
            prefix = _text_call("Concat", x, _literal(sep))
            return _text_call("Concat", prefix, y, nullable=True)

        gate = Expr("and", (Expr("eq", (x, _literal("東京"))), Expr("eq", (y, _literal("x")))))
        result = self.compare(name(", "), name("! "), gate=gate)
        self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "function_independent"))
        self.assertEqual((result.witness["T"][0]["x"], result.witness["T"][0]["y"]), ("東京", "x"))
        # A two-byte separator can overflow the final result. Both
        # producers see the same inputs and fail on exactly the same rows.
        self.assertEqual(self.compare(name(", "), name(", ")).status, "VERIFIED_BOUNDED")
        # A failing argument is different. Reading the result alone
        # cannot establish when an argument was needed.
        nested = _text_call("Concat", name(", "), _literal(""), nullable=True)
        self.assertEqual(self.compare(nested, nested).status, "UNKNOWN")


@unittest.skipUnless(SOLVER, "requires Z3")
class ResultConcatTest(unittest.TestCase):
    x = Expr("column", column="x")
    keep = Expr("column", column="keep")
    mark = _text_call("Concat", x, _literal("é"), nullable=True)

    def snapshot(self, *, gate=None, expression=None, suffix=(), output="mark"):
        table = Table("T", (Column("x", "Utf8", True), Column("keep", "Bool", False)), ())
        scan = Scan("s", "T", tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
        source = (scan,) if gate is None else (scan, Filter("f", "s", gate))
        producer = Project("p", source[-1].id, (
            Projection("keep", self.keep), Projection("mark", expression or self.mark),
        ), False)
        nodes = (*source, producer, *suffix)
        return Snapshot((table,), Plan(nodes, nodes[-1].id, (output,), ()))

    def problem(self, before, after=None, **options):
        return build_transformation_pair_problem(
            before, after or before, 1, 5000, observation_snapshot=before, explicit_rows=True, **options)

    def test_error_uses_wide_byte_sum_and_only_present_non_null_rows(self):
        # Pin the byte length symbolically. No multi-gigabyte literal is needed.
        size = _text_call("Size", self.x, kind="Uint32", nullable=True)
        for length, failing_row, successful_row in (
            (None, "sat", "sat"),  # No filter, including rows with a NULL operand.
            (2**32 - 3, "unsat", "sat"),
            (2**32 - 2, "sat", "unsat"),
            (2**32 - 1, "sat", "unsat"),
        ):
            gate = None if length is None else Expr("eq", (size, _literal(length, "Uint32")))
            observed = {}
            problem = self.problem(self.snapshot(gate=gate), boundary_observer=observed.__setitem__)
            self.assertIsNone(problem.soundness_exclusion)
            self.assertTrue(problem.requires_replay)
            outcome, = observed["before"].outcomes
            error = outcome.error
            active = outcome.relation.rows[0].present
            row, = problem.witness["T"]
            for predicate, verdict in (
                (error, failing_row),
                (smt.and_(active, smt.not_(error)), successful_row),
                (smt.and_(error, smt.not_(row.present)), "unsat"),
                (smt.and_(error, row.cells["x"].is_null), "unsat"),
            ):
                result = subprocess.run([SOLVER, "-in"], input=problem.script.render_branch(predicate),
                                        text=True, capture_output=True, check=True, timeout=10)
                self.assertEqual(result.stdout.strip(), verdict, length)

    def test_only_a_replayable_input_can_witness_a_changed_expression(self):
        size = _text_call("Size", self.x, kind="Uint32", nullable=True)
        for gate, expected in (
            (Expr("eq", (size, _literal(2**32 - 1, "Uint32"))), "UNKNOWN"),
            (Expr("eq", (self.x, _literal("ok"))), "COUNTEREXAMPLE"),
        ):
            marked = self.snapshot(gate=gate)
            plain = self.snapshot(gate=gate, expression=self.x)
            for left, right in ((marked, plain), (plain, marked)):
                result = solve(self.problem(left, right), SOLVER, 1, 5000)
                self.assertEqual(result.status, expected)
                if expected == "UNKNOWN":
                    self.assertIsNone(result.witness)
                else:
                    self.assertEqual(result.witness["T"][0]["x"], "ok")

    def test_error_reaches_the_result_through_aliases_and_a_full_sort(self):
        sort = Sort("sorted", "p", (SortOrder("mark", True, True),), None, "undefined")
        alias = Project("a", "sorted", (Projection("out", Expr("column", column="mark")),), True)
        before = self.snapshot(gate=self.keep, suffix=(sort, alias), output="out")
        problem = self.problem(before)
        self.assertIsNone(problem.soundness_exclusion)
        self.assertEqual(solve(problem, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
        # A dropped row may have oversized operands even when the result is empty.
        never = self.snapshot(gate=_literal(False, "Bool"))
        changed = self.snapshot(gate=_literal(False, "Bool"), expression=self.x)
        self.assertEqual(solve(self.problem(never, changed), SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")

    def test_possible_skips_keep_the_exclusion(self):
        take = _literal(0, "Uint64")
        for plan in (
            self.snapshot(output="keep"),
            self.snapshot(suffix=(Filter("filter", "p", self.keep),)),
            self.snapshot(suffix=(Limit("limit", "p", take, None, "undefined"),)),
            self.snapshot(suffix=(Sort("sort", "p", (SortOrder("mark", True, True),), take, "undefined"),)),
            self.snapshot(expression=Expr("exists", (self.mark,))),
        ):
            with self.subTest(root=plan.plan.root, output=plan.plan.output):
                problem = self.problem(plan)
                self.assertEqual([b.name for b in problem.soundness_exclusions], ["text_result_size"])
                self.assertEqual(solve(problem, SOLVER, 1, 5000).status, "UNKNOWN")

    def test_positive_pages_must_fit_every_possible_input_slot(self):
        order = (SortOrder("mark", True, True),)
        take = _literal(1, "Uint64")
        for suffix, covers_one in (
            ((Limit("l", "p", take, None, "undefined"),), True),
            ((Sort("o", "p", order, take, "undefined"),), True),
            ((Limit("l", "p", take, take, "undefined"),), False),
            ((Sort("o", "p", order, take, "undefined"),
              Limit("l", "o", _literal(3, "Uint64"), None, "undefined")), True),
        ):
            plan = self.snapshot(suffix=suffix)
            for bound in (1, 2):
                with self.subTest(suffix=suffix, bound=bound):
                    problem = build_transformation_pair_problem(
                        plan, plan, bound, 5000, observation_snapshot=plan, explicit_rows=True)
                    required = covers_one and bound == 1
                    self.assertEqual(problem.soundness_exclusion is None, required)
                    self.assertEqual(solve(problem, SOLVER, bound, 5000).status,
                                     "VERIFIED_BOUNDED" if required else "UNKNOWN")

    def test_page_capacity_is_checked_after_the_join(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Join

        base = self.snapshot()
        scan, project = base.plan.nodes
        other = replace(scan, id="r", columns=(ScanColumn("x", "y"),))
        product = Join("j", scan.id, other.id, "cross", (), _literal(True, "Bool"))
        for capacity in (3, 4):
            page = Sort("o", project.id, (SortOrder("mark", True, True),), _literal(capacity, "Uint64"), "undefined")
            nodes = (scan, other, product, replace(project, input=product.id), page)
            plan = replace(base, plan=replace(base.plan, nodes=nodes, root=page.id))
            problem = build_transformation_pair_problem(
                plan, plan, 2, 5000, observation_snapshot=plan, explicit_rows=True)
            self.assertEqual(problem.soundness_exclusion is None, capacity == 4)
            if capacity == 4:
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
            else:
                self.assertEqual([b.name for b in problem.soundness_exclusions], ["text_result_size"])

    def test_endpoint_and_buffered_slots_keep_the_same_text_size_obligation(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bundle import build_bundle_problem
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Stage, StageGraph, StageOutput
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_problem

        before = self.snapshot(output="keep")
        after = replace(before, stage_graph=StageGraph("result", (
            Stage("source", ("s",), (), (StageOutput(0, "s"),), "row"),
            Stage("result", ("p",), ("s",), (StageOutput(0, "p"),), None),
        ), (StageEdge("edge", "source", "result", 0, 0, 0, "map"),)))
        restricted = TableRowBounds(1, {}, text_byte_limits={("T", "x"): 32})
        for bound, sites, status in ((1, ["text_result_size"], "UNKNOWN"), (restricted, [], "VERIFIED_BOUNDED")):
            for problem in (build_problem(before, after, bound),
                            build_bundle_problem(((before, after),), bound),
                            build_bundle_problem(((before, after),) * 2, bound)):
                self.assertEqual([b.name for b in problem.soundness_exclusions], sites)
                self.assertEqual(solve(problem, SOLVER, timeout_ms=5000).status, status)

    def test_observing_one_copy_does_not_discharge_a_hidden_copy(self):
        plan = self.snapshot()
        scan, producer = plan.plan.nodes
        columns = (*producer.columns, Projection("hidden", self.mark))
        shared = replace(plan, plan=replace(plan.plan, nodes=(scan, replace(producer, columns=columns))))
        observed = {}
        problem = self.problem(shared, boundary_observer=observed.__setitem__)
        self.assertNotEqual(observed["before"].outcomes[0].error, smt.FALSE)
        self.assertEqual([b.name for b in problem.soundness_exclusions], ["text_result_size"])
        self.assertEqual(solve(problem, SOLVER, 1, 5000).status, "UNKNOWN")


class TextInputLimitTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_scanned_length_limit_only_applies_to_present_non_null_cells(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import text_facts
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.database import WitnessRow, stored_text_value

        script = smt.Script()
        present = script.fresh_constant("present", smt.BOOL)
        missing = script.fresh_constant("missing", smt.BOOL)
        cell = Value("String", missing, script.fresh_constant("payload", smt.INT))
        functions = {}
        n = text_facts.length_function(script, functions)(cell.value)
        literals = text_facts.Literals()
        literals.record_storage(stored_text_value(cell, "column"))
        literals.constrain(script, functions, {"T": [WitnessRow(present, {"s": cell})]}, {})
        script.assert_obligation(smt.FALSE)
        for live, null, length, expected in (
                (True, False, 2**31 - 1, "sat"), (True, False, 2**31, "unsat"),
                (False, False, 2**31, "sat"), (True, True, 2**31, "sat")):
            branch = smt.and_(smt.eq(present, smt.bool_value(live)), smt.eq(missing, smt.bool_value(null)),
                              smt.eq(n, smt.int_value(length)))
            result = subprocess.run([SOLVER, "-in"], input=script.render_branch(branch), text=True,
                                    capture_output=True, check=True, timeout=10)
            self.assertEqual(result.stdout.strip(), expected, (live, null, length))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_limit_is_in_bytes_and_a_concrete_counterexample_must_fit(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Expr
        initial = _text_order_snapshot("Utf8", "Utf8", True, True)
        scan, where, sort = initial.plan.nodes
        key = Expr("column", column="t.key")

        def filtered(predicate):
            return replace(initial, plan=replace(initial.plan, nodes=(scan, replace(where, predicate=predicate), sort)))

        empty = filtered(Expr("literal", result_type="Bool", nullable=False, value=False))
        cases = (("eq", "é", 1, "VERIFIED_BOUNDED"), ("eq", "é", 2, "COUNTEREXAMPLE"),
                 ("eq", "", 0, "COUNTEREXAMPLE"), ("gt", "zzzz", 1, "UNKNOWN"),
                 ("gt", "zzzz", 0, "VERIFIED_BOUNDED"), ("missing", "", 0, "COUNTEREXAMPLE"))
        for kind, literal, width, expected in cases:
            predicate = (Expr("not", (Expr("exists", (key,)),)) if kind == "missing" else
                         Expr(kind, (key, Expr("literal", result_type="Utf8", nullable=False, value=literal))))
            bound = resolve_table_bounds(1, [], initial.tables, text_byte_limits=[f"T.key={width}"])
            problem = build_logical_kernel_problem_for_tests(filtered(predicate), empty, bound)
            with self.subTest(kind=kind, literal=literal, width=width):
                result = solve(problem, SOLVER, bound, 3000)
                self.assertEqual(result.status, expected)
                if expected == "COUNTEREXAMPLE":
                    self.assertEqual(result.witness["T"][0]["key"], None if kind == "missing" else literal)
        for arguments in (["T.key=-1"], ["T.key=4294967296"], ["T.missing=5"], ["T.key=0", "T.key=1"]):
            with self.assertRaises(ValueError):
                resolve_table_bounds(1, [], initial.tables, text_byte_limits=arguments)


class StringHashCorrelationTest(unittest.TestCase):
    def test_string_and_utf8_share_only_their_raw_byte_hash_contract(self):
        script = smt.Script()
        router = Router(script)
        is_null = script.fresh_constant("key_is_null", smt.BOOL)
        rank = script.fresh_constant("raw_byte_rank", smt.INT)

        def hash_term(value_type, version="HashV1"):
            row = Row(
                smt.TRUE,
                {"key": Value(value_type, is_null, rank)},
            )
            return router.hash_task(_hash_edge(version), row)

        # Both runtime HashV2 paths hash equal integer values by a size_t cast.
        # The storage-specific hash and older DQ route retain their identities.
        self.assertEqual(hash_term("Int32", "HashV2"), hash_term("Int64", "HashV2"))
        self.assertEqual(hash_term("Int32", "HashV2"), hash_term("Uint64", "HashV2"))
        self.assertNotEqual(hash_term("Int32", "ColumnShardHashV1"), hash_term("Int64", "ColumnShardHashV1"))
        string_hash = hash_term("String")
        utf8_hash = hash_term("Utf8")
        self.assertEqual(string_hash, utf8_hash)

        hash_v2 = hash_term("String", "HashV2")
        int64_hash = hash_term("Int64")
        uint64_hash = hash_term("Uint64")
        self.assertNotEqual(string_hash.operation, hash_v2.operation)
        self.assertNotEqual(string_hash.operation, int64_hash.operation)
        self.assertNotEqual(int64_hash.operation, uint64_hash.operation)


@unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3 for solver tests")
class StringOrderingSolverTest(unittest.TestCase):
    def test_filter_sort_commutation_and_direction_mutation(self):
        for value_type, literal_type in (("String", "Utf8"), ("Utf8", "String")):
            with self.subTest(value_type=value_type, literal_type=literal_type):
                before = _text_order_snapshot(
                    value_type,
                    literal_type,
                    filter_before_sort=True,
                    ascending=True,
                )
                after = _text_order_snapshot(
                    value_type,
                    literal_type,
                    filter_before_sort=False,
                    ascending=True,
                )
                equivalent = solve(
                    build_logical_kernel_problem_for_tests(before, after, 2, 10_000),
                    SOLVER,
                    2,
                    10_000,
                )
                self.assertEqual(equivalent.status, "VERIFIED_BOUNDED")

                descending = _text_order_snapshot(
                    value_type,
                    literal_type,
                    filter_before_sort=False,
                    ascending=False,
                )
                mutation = solve(
                    build_logical_kernel_problem_for_tests(
                        before,
                        descending,
                        2,
                        10_000,
                    ),
                    SOLVER,
                    2,
                    10_000,
                )
                self.assertEqual(mutation.status, "COUNTEREXAMPLE")
                self.assertEqual(len(mutation.witness["T"]), 2)


if __name__ == "__main__":
    unittest.main()
