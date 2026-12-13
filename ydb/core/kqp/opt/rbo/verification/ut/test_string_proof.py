import os
import unittest

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column, Expr, Filter, Plan, Project, Projection, Scan, ScanColumn, Snapshot, StageEdge, Table, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import Row
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.stages import Router
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_logical_kernel_problem_for_tests,
    build_transformation_pair_problem,
    solve,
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


@unittest.skipUnless(SOLVER, "requires Z3")
class TextFunctionTest(unittest.TestCase):
    def compare(self, left, right, *, gate=None):
        table = Table("T", (Column("x", "Utf8", False), Column("y", "Utf8", True), Column("z", "Utf8", True)), ())
        scan = Scan("s", "T", tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None, storage="column")
        source = (scan,) if gate is None else (scan, Filter("f", "s", gate))

        def plan(expr):
            output = Project("p", source[-1].id, (Projection("out", expr),), False)
            return Snapshot((table,), Plan((*source, output), output.id, ("out",), ()))

        a, b = plan(left), plan(right)
        p = build_transformation_pair_problem(a, b, 1, 5000, observation_snapshot=a, explicit_rows=True)
        return solve(p, SOLVER, 1, 5000)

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

    def test_unknown_byte_content_cannot_witness_a_difference(self):
        x = Expr("column", column="x")
        # These agree for every input, including those outside the literal set.
        empty = _literal("")
        result = self.compare(_text_call("StartsWith", x, empty, kind="Bool"),
                              _text_call("StringContains", x, empty, kind="Bool"))
        self.assertNotEqual(result.status, "COUNTEREXAMPLE")
        # An order representative can happen to contain "x". Its bytes
        # do not describe the other strings at that rank.
        a = _text_call("StartsWith", x, _literal("x"), kind="Bool")
        b = _text_call("StringContains", x, _literal("x"), kind="Bool")
        result = self.compare(a, b)
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIsNone(result.witness)
        # This literal occurs in a predicate, so the UF on this input
        # really is constrained. Replay must preserve that predicate.
        result = self.compare(a, b, gate=Expr("eq", (x, _literal("ax"))))
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness["T"][0]["x"], "ax")

    def test_concat_replay_keeps_the_overflow_exclusion(self):
        x, y = Expr("column", column="x"), Expr("column", column="y")
        def name(sep):
            prefix = _text_call("Concat", x, _literal(sep))
            return _text_call("Concat", prefix, y, nullable=True)

        gate = Expr("and", (Expr("eq", (x, _literal("東京"))), Expr("eq", (y, _literal("x")))))
        result = self.compare(name(", "), name("! "), gate=gate)
        self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "function_independent"))
        self.assertEqual((result.witness["T"][0]["x"], result.witness["T"][0]["y"]), ("東京", "x"))
        self.assertEqual(self.compare(name(", "), name(", ")).status, "UNKNOWN")


class TextInputLimitTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_limit_is_in_bytes_and_a_concrete_counterexample_must_fit(self):
        from dataclasses import replace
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
