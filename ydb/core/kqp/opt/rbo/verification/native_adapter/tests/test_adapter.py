"""Synthetic native structures: no claim these fixtures came from a compiler."""

import copy
import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest import mock

from native_adapter import AdapterError, NativeArchive, load_archive
from native_adapter.cli import main
from native_adapter.constant_context import proves_constant_context
from native_adapter.lower import DEFAULT_SCALAR_HANDLERS, Lowerer, lower
from rbo_verifier.ir import SnapshotError, ValueType, parse_snapshot
from rbo_verifier.verify import VerificationError, build_problem, build_transformation_pair_problem, solve


SOLVER = os.environ.get("RBO_Z3")


def hx(text):
    return text.encode().hex()


def data_type(name="Int32", nullable=False):
    if name == "Void" and not nullable:
        return {"kind": 11, "text": name, "flags": 0}
    value = {"kind": 6, "text": name, "flags": 0}
    return {"kind": 8, "text": f"Optional<{name}>", "flags": 0, "item": value} if nullable else value


def struct_type(columns):
    return {"kind": 3, "text": "Struct", "flags": 0,
            "items": [{"name_hex": hx(name), "type": data_type(*value)} for name, value in columns.items()]}


def row_type(columns):
    return {"kind": 5, "text": "List<Struct>", "flags": 0, "item": struct_type(columns)}


class Fixture:
    def __init__(self, nullable=False):
        self.scope = {"0": ("Int32", False), "1": ("Int32", nullable)}
        self.expressions = []
        self.raw = {
            "format": "ydb-rbo-native-structure", "version": 1, "observation": "diagnostic_only",
            "root": "o0", "catalog_complete": True, "logical_complete": True,
            "pg_syntax": False, "with_effects": False, "with_returning": False,
            "stage_graph_present": False, "stage_graph": {"complete": False, "stage_ids": [], "connections": []},
            "subplans": [], "expressions": self.expressions,
            "catalog": {"tables": [{"name": "T", "columns": [
                {"name": "k", "type": "Int32", "nullable": False},
                {"name": "x", "type": "Int32", "nullable": nullable}], "unique_keys": []}]},
            "registry": [{"id": "0", "alias_hex": hx("t"), "column_hex": hx("k")},
                         {"id": "1", "alias_hex": hx("t"), "column_hex": hx("x")},
                         {"id": "2", "alias_hex": hx("t"), "column_hex": hx("copy")}],
        }
        predicate = self.lambda_(lambda argument: self.call(
            ">", [self.member(argument, "1"), self.literal(10)], data_type("Bool", nullable)),
            result_type=data_type("Bool", nullable))
        self.raw["operators"] = [
            self.op("o0", "Root", ["o1"], None,
                    {"columns": [{"id": "0", "label_hex": hx("key")}, {"id": "1", "label_hex": hx("value")}],
                     "query_columns_hex": []}, [{"role": "source_root", "root": None}]),
            self.op("o1", "Filter", ["o2"], row_type(self.scope), {"partially_pushed_down": False},
                    [{"role": "predicate", "root": predicate}]),
            self.op("o2", "Read", [], row_type(self.scope),
                    {"storage_type": 1, "sort_direction": 0, "table_identity": "T", "has_range_info": False,
                     "columns": [{"id": "0", "column_hex": hx("k")}, {"id": "1", "column_hex": hx("x")}]},
                    [{"role": role, "root": None} for role in
                     ("table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range")]),
        ]

    @staticmethod
    def op(node_id, kind, children, annotation, fields, expressions):
        kinds = {"EmptySource": 0, "Read": 1, "Map": 2, "AddDependencies": 3, "Filter": 4, "Join": 5, "Aggregate": 7,
                 "DependentJoin": 6, "GroupingSets": 8, "Window": 9, "Limit": 10, "Sort": 11, "TopSort": 11,
                 "UnionAll": 12, "TableLookupJoin": 13, "IndexLookupJoin": 14,
                 "CBOTree": 15, "Root": 17, "Replicate": 18}
        return {"id": node_id, "kind": kind, "native_kind": kinds[kind],
                "complete": True, "type": annotation,
                "children": children, "fields": fields, "expressions": expressions,
                "stage_id": None, "physical_properties_present": False}

    def expr(self, kind, content="", children=(), annotation=None):
        node_id = f"e{len(self.expressions)}"
        node = {"id": node_id, "kind": kind, "content_hex": hx(content), "children": list(children),
                "type": annotation, "flags": 0, "state": 0, "has_result": False, "result": None,
                "position_aware": False, "has_side_effects": False, "cse_safe": True,
                "unordered_children": False, "dependency_scope": None,
                "constraints_available": False, "constraints_text_hex": []}
        if kind == "Argument":
            node.update(argument_index=0, used_in_depends_on=False)
        self.expressions.append(node)
        return node_id

    def call(self, name, children, annotation):
        return self.expr("Callable", name, children, annotation)

    def literal(self, value):
        return self.call("Int32", [self.expr("Atom", str(value))], data_type())

    def descriptor(self, name, optional=False):
        desc = self.call("DataType", [self.expr("Atom", name)], {"kind": 9, "text": f"Type<{name}>", "flags": 0})
        if optional:
            return self.call("OptionalType", [desc], {"kind": 9, "text": f"Type<{name}?>", "flags": 0})
        return desc

    def member(self, argument, name):
        return self.call("Member", [argument, self.expr("Atom", name)], data_type(*self.scope[name]))

    def lambda_(self, build_body, result_type):
        argument = self.expr("Argument", "row", annotation=struct_type(self.scope))
        arguments = self.expr("Arguments", children=[argument])
        return self.expr("Lambda", children=[arguments, build_body(argument)], annotation=result_type)

    def drop_filter(self):
        changed = copy.deepcopy(self.raw)
        changed["operators"][0]["children"] = ["o2"]
        changed["operators"].pop(1)
        return changed

    def wrap(self, kind, schema, fields, expressions=(), extra_inputs=()):
        root = self.raw["operators"][0]
        ids = {node["id"] for node in self.raw["operators"]}
        ordinal = len(ids)
        while f"o{ordinal}" in ids:
            ordinal += 1
        node_id = f"o{ordinal}"
        node = self.op(node_id, kind, root["children"] + list(extra_inputs), row_type(schema),
                       fields, list(expressions))
        self.raw["operators"].append(node)
        root["children"] = [node_id]
        return node


def conditional_scan(truth, *, present=True):
    """Match the extractor's full or empty range and a folded Optional<Bool>."""
    fixture = Fixture()
    read = fixture.raw["operators"][2]
    fixture.raw["logical_complete"] = False
    read["complete"] = False
    table = fixture.raw["catalog"]["tables"][0]
    table.update(primary_key=["k"], unique_keys=[{"columns": ["k"], "nulls_distinct": False}])
    read["fields"].update(storage_type=2, has_range_info=True, range_used_prefix_len=1,
                          range_key_columns_hex=[hx("k")], range_point_prefix_len=0, range_expected_max_ranges=1,
                          range_main_table_hex=hx("T"), range_point_prefixes=[])

    def call(op, *args):
        return fixture.call(op, list(args), None)

    def flag(value):
        return fixture.call("Bool", [fixture.expr("Atom", "true" if value else "false")], data_type("Bool"))

    value, fallback = flag(truth), flag(not truth)
    optional = (fixture.call("Just", [value], data_type("Bool", True)) if present
                else call("Nothing", fixture.descriptor("Bool", optional=True)))
    guard = call("Coalesce", optional, fallback)
    missing = call("Nothing", fixture.descriptor("Int32", optional=True))
    zero = fixture.expr("Atom", "0")
    end = fixture.expr("List", children=[missing, call("Int32", zero)])
    full = call("AsRange", fixture.expr("List", children=[end, end]))
    empty = call("RangeEmpty")
    choice = call("If", guard, full, empty)
    cap = call("Uint64", fixture.expr("Atom", "10000"))
    ranges = call("RangeFinalize", call("RangeMultiply", cap, call("RangeUnion", choice)))
    next(role for role in read["expressions"] if role["role"] == "ranges")["root"] = ranges
    nodes = {n["id"]: n for n in fixture.expressions}
    return fixture, {k: nodes[ref] for k, ref in {
        "choice": choice, "guard": guard, "zero": zero, "end": end, "empty": empty, "full": full,
        "missing": missing, "value": value, "fallback": fallback, "optional": optional,
    }.items()}


class DecimalRangeTest(unittest.TestCase):
    @staticmethod
    def read(storage, op, rhs, dtype="Decimal(10,0)", *, override=False):
        f = Fixture()
        read = f.raw["operators"][2]
        read["fields"].update(storage_type=storage, has_range_info=True, range_used_prefix_len=1,
                              range_key_columns_hex=[hx("k")], range_point_prefix_len=int(op == "==="),
                              range_expected_max_ranges=2 if op == "!=" else 1,
                              range_main_table_hex=hx("T"), range_point_prefixes=[])
        table = f.raw["catalog"]["tables"][0]
        table["primary_key"] = ["k"]
        table["columns"][0]["type"] = "Decimal(10,0)"
        scan = {"columns": [], "predicate_columns": [{"source": "k", "output": "private"}]}

        def descriptor(name, scale):
            atoms = [f.expr("Atom", s) for s in ("Decimal", "10", scale)]
            return f.call("DataType", atoms, {"kind": 9, "text": f"Type<{name}>", "flags": 0})

        scale = "1" if dtype == "Decimal(10,1)" else "0"
        if rhs == "$p":
            value = f.call("Parameter", [f.expr("Atom", rhs), descriptor(dtype, scale)], data_type(dtype))
        else:
            value = f.call("Decimal", [f.expr("Atom", s) for s in (rhs, "10", scale)], data_type(dtype))
        term = f.call("RangeFor", [f.expr("Atom", op), value, descriptor("Decimal(10,0)", "0")], None)
        union = f.call("RangeUnion", [term], None)
        cap = f.call("Uint64", [f.expr("Atom", "10000")], None)
        root = f.call("RangeFinalize", [f.call("RangeMultiply", [cap, union], None)], None)
        table_ref = f.call("KqpTable", [f.expr("Atom", s) for s in ("T", "1:2", "", "1")], data_type("Void"))
        next(role for role in read["expressions"] if role["role"] == "table")["root"] = table_ref
        next(role for role in read["expressions"] if role["role"] == "ranges")["root"] = root
        if override:
            pair = f.expr("List", children=[
                f.call("KqlKeyExc" if op == ">" else "KqlKeyInc", [] if op in {"<", "<="} else [value], None),
                f.call("KqlKeyExc" if op == "<" else "KqlKeyInc", [] if op in {">", ">="} else [value], None),
            ])
            next(role for role in read["expressions"] if role["role"] == "literal_range")["root"] = pair
        return Lowerer(NativeArchive(f.raw)), read, scan, table

    def test_literal_matches_decimal_range_fixture(self):
        from native_adapter.storage import storage_range
        from rbo_verifier import decimal, smt
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.scalar import Encoder, Value

        # Populated with Decimal(10,0) in this order. The source builder
        # consumes the literal pair on row storage only. A computed row
        # range instead uses the materialized NaN cap and point intersection.
        values = (-decimal.INF, -1, 0, 1, decimal.INF, decimal.NAN)
        examples = [
            # operator, operand, computed row, literal row, column
            ("===", "0", [3], [3], [3]),
            ("===", "inf", [5], [5], [5]),
            ("===", "-inf", [1], [1], [1]),
            ("===", "nan", [], [6], []),
            (">", "0", [4, 5], [4, 5, 6], [1, 4, 5]),
            (">=", "0", [3, 4, 5], [3, 4, 5, 6], [1, 3, 4, 5]),
            ("<", "0", [1, 2], [1, 2], []),
            ("<=", "0", [1, 2, 3], [1, 2, 3], [3]),
            (">", "nan", [], [], []),
            (">=", "nan", [], [6], []),
            ("<", "nan", [1, 2, 3, 4, 5], [1, 2, 3, 4, 5], [1, 3, 4, 5]),
            ("<=", "nan", [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6], [1, 3, 4, 5, 6]),
            ("!=", "0", [1, 2, 4, 5, 6], None, [1, 2, 4, 5, 6]),
            ("!=", "nan", [1, 2, 3, 4, 5, 6], None, [1, 2, 3, 4, 5, 6]),
        ]
        for op, rhs, row, literal, column in examples:
            for storage, override, expected in ((1, False, row), (1, True, literal), (2, False, column), (2, True, column)):
                if override and literal is None:
                    continue
                with self.subTest(storage=storage, op=op, rhs=rhs, literal=override):
                    raw = storage_range(*self.read(storage, op, rhs, override=override)).predicate
                    expr = parse_expression(raw, "predicate")
                    encoder = Encoder(smt.Script())
                    selected = []
                    for row_id, code in enumerate(values, 1):
                        key = Value("Decimal(10,0)", smt.FALSE, smt.int_value(code))
                        match = encoder.evaluate(expr, {"private": key})
                        self.assertEqual(match.is_null, smt.FALSE)
                        self.assertIn(match.value, (smt.TRUE, smt.FALSE))
                        if match.value == smt.TRUE:
                            selected.append(row_id)
                    self.assertEqual(selected, expected)

    def test_column_decimal_order_includes_all_sixteen_little_endian_bytes(self):
        from rbo_verifier import decimal, smt

        values = [-decimal.INF, -256, -1, 0, 1, 255, 256, 257, 65536, decimal.INF, decimal.NAN]
        values.extend(1 << (8 * i) for i in range(3, 16))
        for left in values:
            for right in values:
                expected = left.to_bytes(16, "little", signed=True) < right.to_bytes(16, "little", signed=True)
                encoded = decimal.column_key_less(smt.int_value(left), smt.int_value(right))
                self.assertEqual(encoded, smt.TRUE if expected else smt.FALSE, (left, right))

    def test_column_opening_failure_is_separate_from_row_membership(self):
        from native_adapter.storage import storage_range
        from rbo_verifier import smt
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.scalar import Encoder

        for op, value, fails in ((">", "-1", True), (">=", "255", True), (">=", "256", False),
                                 (">", "257", True), (">=", "nan", False)):
            with self.subTest(op=op, value=value):
                scan = {}
                bounds = storage_range(*self.read(2, op, value))
                self.assertEqual(bounds.bind(scan), bounds.predicate)
                error = parse_expression(scan["open_error"], "open_error")
                encoded = Encoder(smt.Script()).evaluate(error, {})
                self.assertEqual(encoded.value, smt.TRUE if fails else smt.FALSE)
                self.assertIsNone(storage_range(*self.read(1, op, value)).open_error)
        self.assertIsNone(storage_range(*self.read(2, "<", "$p")).open_error)

    def test_parameter_requires_identical_type_and_the_actual_source_range(self):
        from native_adapter.storage import storage_range

        for storage in (1, 2):
            args = self.read(storage, "<=", "$p")
            computed = storage_range(*args).predicate
            self.assertEqual(computed["arg"]["left"], {
                "kind": "parameter", "name": "$p", "type": "Decimal(10,0)", "nullable": False})
            with self.assertRaisesRegex(AdapterError, "exactly the key type"):
                storage_range(*self.read(storage, "<=", "$p", "Decimal(10,1)"))
            read = args[1]
            roles = {e["role"]: e for e in read["expressions"]}
            roles["literal_range"]["root"] = roles["ranges"]["root"]
            if storage == 1:
                with self.assertRaisesRegex(AdapterError, "literal override"):
                    storage_range(*args)
            else:
                self.assertEqual(storage_range(*args).predicate, computed)
            override = self.read(storage, "<=", "$p", override=True)
            self.assertEqual(storage_range(*override).predicate, computed)
            with self.assertRaisesRegex(AdapterError, "match its required key type|exactly the key type"):
                storage_range(*self.read(storage, "<=", "$p", "Decimal(10,1)", override=True))
            roles["literal_range"]["root"] = None
            args[3]["columns"][0]["nullable"] = True
            with self.assertRaisesRegex(AdapterError, "supported required type"):
                storage_range(*args)


class LiteralRowRangeTest(unittest.TestCase):
    def test_old_inline_exclusive_point_requires_recapture(self):
        from native_adapter.storage import check_inline_row_range

        key = {"kind": "column", "column": "a"}
        p = {"kind": "parameter", "name": "$p", "type": "Int32", "nullable": False}
        lo = {"kind": "gt", "left": key, "right": p}
        hi = {**lo, "kind": "lt"}
        check_inline_row_range({"kind": "eq", "left": key, "right": p})
        check_inline_row_range({"kind": "and", "args": [lo, {**hi, "kind": "lte"}]})
        check_inline_row_range({"kind": "and", "args": [lo, {**hi, "right": {**p, "name": "$q"}}]})
        with self.assertRaisesRegex(AdapterError, "recapture"):
            check_inline_row_range({"kind": "and", "args": [lo, hi]})

    @staticmethod
    def read(lower, upper, *, inclusive=True, view=""):
        from native_adapter.storage import storage_range

        f = Fixture()
        read = f.raw["operators"][2]
        read["fields"].update(has_range_info=True, range_used_prefix_len=len(lower),
                              range_key_columns_hex=[hx("k"), hx("x")], range_point_prefix_len=len(lower) - 1,
                              range_expected_max_ranges=1, range_main_table_hex=hx("T"), range_point_prefixes=[])
        table = f.raw["catalog"]["tables"][0]
        table["primary_key"] = ["k", "x"]

        def boundary(values):
            cells = [f.call("Int32", [f.expr("Atom", str(v))], data_type()) for v in values]
            return f.call("KqlKeyInc" if inclusive else "KqlKeyExc", cells, None)

        roots = {
            "table": f.call("KqpTable", [f.expr("Atom", s) for s in ("T", "1:2", view, "1")], data_type("Void")),
            "literal_range": f.expr("List", children=[boundary(lower), boundary(upper)]),
            # A row source consumes the literal pair even when a distinct
            # computation was retained for another access path.
            "ranges": f.call("UnusedRange", [], None),
        }
        for role in read["expressions"]:
            role["root"] = roots.get(role["role"])
        scan = {"columns": [{"source": "k", "output": "a"}], "predicate_columns": [{"source": "x", "output": "b"}]}
        return storage_range(Lowerer(NativeArchive(f.raw)), read, scan, table).predicate

    def test_prefix_and_complete_key_membership(self):
        from rbo_verifier import smt
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.scalar import Encoder, Value

        rows = [(41, 0), (42, -1), (42, 0), (42, 1), (43, 0)]
        for lower, upper, inclusive, expected in (
            ([42], [42], True, rows[1:4]), ([42], [42], False, []),
            ([42, 0], [42, 0], True, rows[2:3]), ([42, 0], [42, 0], False, rows[2:3]),
            ([42, -1], [42, 1], False, rows[2:3]), ([43], [41], True, []),
        ):
            with self.subTest(lower=lower, upper=upper, inclusive=inclusive):
                expr = parse_expression(self.read(lower, upper, inclusive=inclusive), "range")
                encoder = Encoder(smt.Script())
                selected = []
                for row in rows:
                    bindings = {k: Value("Int32", smt.FALSE, smt.int_value(v)) for k, v in zip("ab", row)}
                    test = encoder.evaluate(expr, bindings)
                    self.assertEqual(test.is_null, smt.FALSE)
                    self.assertIn(test.value, (smt.TRUE, smt.FALSE))
                    if test.value == smt.TRUE:
                        selected.append(row)
                self.assertEqual(selected, expected)

    def test_unreviewed_ranges_fail_closed(self):
        with self.assertRaisesRegex(AdapterError, "point prefix"):
            self.read([41, 1], [42, 1])
        with self.assertRaisesRegex(AdapterError, "boundary shape"):
            self.read([42], [42, 1])
        with self.assertRaisesRegex(AdapterError, "system view"):
            self.read([42], [42], view="view")


class ConditionalRangeTest(unittest.TestCase):
    def test_row_range_requires_a_folded_constant(self):
        for truth in (True, False):
            f, nodes = conditional_scan(truth)
            read = f.raw["operators"][2]
            read["fields"]["storage_type"] = 1
            table = f.call("KqpTable", [f.expr("Atom", s) for s in ("T", "1:2", "", "1")], data_type("Void"))
            next(role for role in read["expressions"] if role["role"] == "table")["root"] = table
            with self.assertRaisesRegex(AdapterError, "expected a folded constant"):
                lower(f.raw)
            nodes["choice"]["children"][0] = nodes["value"]["id"]
            predicate = parse_snapshot(lower(f.raw)).plan.nodes[0].predicate
            self.assertEqual(predicate.kind, "literal")
            self.assertIs(predicate.value, truth)

    def test_bad_arms_metadata_and_condition_are_rejected_even_on_a_dead_branch(self):
        for fault in ("flag", "annotated", "unsafe", "swap", "wrong_type", "arity", "nullable", "input", "integer"):
            with self.subTest(fault=fault):
                fixture, nodes = conditional_scan(False)
                if fault == "flag":
                    nodes["zero"]["content_hex"] = hx("1")
                elif fault == "annotated":
                    nodes["end"]["type"] = data_type()
                elif fault == "unsafe":
                    nodes["full"]["has_side_effects"] = True
                elif fault == "swap":
                    nodes["choice"]["children"][1:] = [nodes["empty"]["id"], nodes["full"]["id"]]
                elif fault == "wrong_type":
                    nodes["missing"]["children"] = [fixture.descriptor("Uint32", optional=True)]
                elif fault == "arity":
                    nodes["empty"]["children"] = [fixture.descriptor("Int32")]
                elif fault == "nullable":
                    nodes["choice"]["children"][0] = nodes["optional"]["id"]
                elif fault == "input":
                    nodes["choice"]["children"][0] = fixture.expr("Argument", "free", annotation=data_type("Bool"))
                elif fault == "integer":
                    nodes["choice"]["children"][0] = fixture.literal(1)
                with self.assertRaises(AdapterError):
                    lower(fixture.raw)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_range_membership_equals_the_condition_with_or_without_a_value(self):
        for truth in (True, False):
            for present in (True, False):
                with self.subTest(truth=truth, present=present):
                    fixture, _ = conditional_scan(truth, present=present)
                    limited = parse_snapshot(lower(fixture.raw))
                    # Compare to the same scan with no range. If the range
                    # is empty, a row passing the residual filter witnesses it.
                    read = fixture.raw["operators"][2]
                    read["fields"] = Fixture().raw["operators"][2]["fields"]
                    read["fields"]["storage_type"] = 2
                    read["expressions"] = Fixture().raw["operators"][2]["expressions"]
                    read["complete"] = fixture.raw["logical_complete"] = True
                    original = parse_snapshot(lower(fixture.raw))
                    problem = build_transformation_pair_problem(original, limited, 1, 5000,
                                                                observation_snapshot=original, explicit_rows=True)
                    expected = "VERIFIED_BOUNDED" if truth == present else "COUNTEREXAMPLE"
                    self.assertEqual(solve(problem, SOLVER, 1, 5000).status, expected)


class LogicalSumTest(unittest.TestCase):
    @staticmethod
    def grouped_sum(source, nullable, *, keyed=True):
        f = Fixture(nullable)
        f.raw = f.drop_filter()
        root, scan = f.raw["operators"]
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = source
        f.scope["1"] = (source, nullable)
        scan["type"] = row_type(f.scope)
        join = f.wrap("Join", f.scope, {"join_kind": "LeftSemi", "preserve_input_order": False, "predicates": [],
                      "keys": [{"left": "0", "right": "0", "equal_nulls": False}]}, extra_inputs=[scan["id"]])
        group = f.wrap("Aggregate", {}, {"phase": "Undefined", "keys": ["0"] if keyed else [],
                       "pushed_to_olap": False, "distinct_all": False, "traits": [
                           {"input": "1", "output": "2", "function": "sum", "distinct": False, "unwrap": False}]})
        group["type"] = None
        root["fields"]["columns"] = [{"id": "2", "label_hex": hx("total")}]
        return f, join, group

    def test_inference_preserves_widening_and_empty_groups(self):
        for source, target in (("Int16", "Int64"), ("Uint32", "Uint64"), ("Decimal(9,3)", "Decimal(35,3)")):
            for keyed in (False, True):
                for nullable in (False, True):
                    with self.subTest(source=source, keyed=keyed, nullable=nullable):
                        f, _, group = self.grouped_sum(source, nullable, keyed=keyed)
                        inferred = lower(f.raw)
                        columns = {"0": f.scope["0"]} if keyed else {}
                        group["type"] = row_type(columns | {"2": (target, nullable or not keyed)})
                        self.assertEqual(inferred, lower(f.raw))
                        group["type"] = row_type(columns | {"2": (target, not (nullable or not keyed))})
                        with self.assertRaisesRegex(ValueError, "nullability"):
                            lower(f.raw)

    def test_logical_double_inference_with_and_without_distinct(self):
        for operation in ("sum", "min", "max", "avg"):
            for keyed in (False, True):
                for nullable in (False, True):
                    f, _, group = self.grouped_sum("Double", nullable, keyed=keyed)
                    trait, = group["fields"]["traits"]
                    trait["function"] = operation
                    plan = parse_snapshot(lower(f.raw))
                    result, = plan.plan.node_map()[group["id"]].aggregates
                    self.assertTrue(result.floating_reduction)
                    self.assertEqual((result.output_type, result.output_nullable), ("Double", nullable or not keyed))
                    trait["distinct"] = True
                    changed, = parse_snapshot(lower(f.raw)).plan.node_map()[group["id"]].aggregates
                    self.assertTrue(changed.distinct)
                    self.assertEqual(changed.state, result.state)

    def test_inference_excludes_unknown_states_and_carriers(self):
        for source, phase, unwrap in (("Bool", "Undefined", False), ("Int64", "Final", False),
                                      ("Int64", "Intermediate", False), ("Int64", "Undefined", True)):
            with self.subTest(source=source, phase=phase, unwrap=unwrap):
                f, _, group = self.grouped_sum(source, False)
                group["fields"]["phase"] = phase
                group["fields"]["traits"][0]["unwrap"] = unwrap
                with self.assertRaisesRegex(AdapterError, "untyped sum"):
                    lower(f.raw)

    def test_only_integer_totals_are_admitted_across_a_join_assignment(self):
        for source in ("Int64", "Uint8", "Decimal(9,3)"):
            f, join, group = self.grouped_sum(source, True)
            sort = f.wrap("Sort", {}, {"phase": "Undefined", "order": [
                {"column": "0", "ascending": True, "nulls_first": True}]}, [{"role": "limit", "root": None}])
            sort["type"] = None
            before = lower(f.raw)
            f.raw["logical_complete"] = False
            join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
            if source == "Decimal(9,3)":
                with self.assertRaisesRegex(AdapterError, "scalar carrier"):
                    lower(f.raw)
                continue
            self.assertEqual(before, lower(f.raw))
            # SOME on the same bag can depend on which row was visited first.
            group["fields"]["traits"][0]["function"] = "some"
            group["type"] = row_type({"0": f.scope["0"], "2": f.scope["1"]})
            with self.assertRaisesRegex(AdapterError, "unreviewed evaluation"):
                lower(f.raw)


def empty_result():
    f = Fixture()
    rows = f.call("KqpOpMap", [], row_type({}))
    fields = f.expr("List")
    annotation = {**row_type({}), "text": "List<Struct<>>"}
    result = f.call("KqpOpRoot", [rows, fields], annotation)
    root = f.raw["operators"][0]
    root["fields"]["columns"] = []
    root["expressions"][0]["root"] = result
    return f


class AdapterTest(unittest.TestCase):
    def test_empty_struct_result_needs_an_explicit_empty_root(self):
        f = empty_result()
        projected = lower(f.raw)["plan"]
        self.assertEqual(projected["output"], ["unit[]"])
        root, = (node for node in projected["nodes"] if node["id"] == projected["root"])
        column, = root["columns"]
        self.assertEqual(column["expression"], {"kind": "literal", "type": "Bool", "value": True})
        for case in ("missing", "hint", "label", "value", "type", "call"):
            with self.subTest(case=case), self.assertRaises(AdapterError):
                bad = copy.deepcopy(f.raw)
                root = bad["operators"][0]
                result = bad["expressions"][-1]
                if case == "missing":
                    root["expressions"][0]["root"] = None
                elif case == "hint":
                    root["fields"]["query_columns_hex"] = [hx("k")]
                elif case == "label":
                    bad["expressions"][-2]["children"] = [result["children"][0]]
                elif case == "value":
                    result["type"]["item"] = struct_type(f.scope)
                elif case == "type":
                    result["type"]["text"] = "List<Struct<x:Int32>>"
                else:
                    result["content_hex"] = hx("Unrelated")
                lower(bad)


    def test_logical_average_of_stored_double_preserves_the_payload_input(self):
        for nullable in (False, True):
            f = Fixture(nullable=nullable)
            f.raw = f.drop_filter()
            f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Double"
            read, = (op for op in f.raw["operators"] if op["kind"] == "Read")
            read["type"] = row_type(f.scope | {"1": ("Double", nullable)})
            trait = {"input": "1", "output": "2", "function": "avg", "distinct": False, "unwrap": False}
            node = f.wrap("Aggregate", {"2": ("Double", True)}, {
                "phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False, "traits": [trait]})
            f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("mean")}]
            reduction, = parse_snapshot(lower(f.raw)).plan.node_map()[node["id"]].aggregates
            self.assertEqual((reduction.input, reduction.state.kind), ("1", "binary64_average_v1"))
            self.assertEqual((reduction.state.source_type, reduction.state.nullable), ("Double", nullable))
            self.assertIsNone(reduction.state.exact_when_count_at_most)
            node["fields"]["traits"] = [trait | {"distinct": True}]
            changed, = parse_snapshot(lower(f.raw)).plan.node_map()[node["id"]].aggregates
            self.assertTrue(changed.distinct)
            self.assertEqual(changed.state, reduction.state)
            node["fields"]["traits"] = [trait | {"unwrap": True}]
            with self.assertRaisesRegex(AdapterError, "complete logical AVG"):
                lower(f.raw)

    def test_logical_distinct_deviation_keeps_the_integer_input(self):
        for nullable in (False, True):
            f = Fixture(nullable=nullable)
            f.raw = f.drop_filter()
            trait = {"input": "1", "output": "2", "function": "variance_1_1", "distinct": True, "unwrap": False}
            node = f.wrap("Aggregate", {"2": ("Double", True)}, {
                "phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False, "traits": [trait]})
            f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("sd")}]
            reduction, = parse_snapshot(lower(f.raw)).plan.node_map()[node["id"]].aggregates
            self.assertEqual((reduction.input, reduction.function, reduction.distinct), ("1", "stddev_samp", True))
            self.assertEqual((reduction.state.source_type, reduction.state.nullable), ("Int32", nullable))
            node["fields"]["phase"] = "Intermediate"
            with self.assertRaisesRegex(AdapterError, "DISTINCT variance"):
                lower(f.raw)

    def test_logical_avg_converts_each_integer_once(self):
        for nullable in (False, True):
            f = Fixture(nullable=nullable)
            f.raw = f.drop_filter()
            f.expressions = f.raw["expressions"]
            f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("mean")})
            field_type = data_type("Double", nullable)
            cast = f.lambda_(lambda row: f.call("Convert", [f.member(row, "1"), f.expr("Atom", "Double")],
                                                field_type), field_type)
            f.wrap("Map", f.scope | {"2": ("Double", nullable)}, {
                "need_to_push": False, "definitions": [{"output": "2", "expression": cast}]})
            trait = {"input": "2", "output": "3", "function": "avg", "distinct": False, "unwrap": False}
            f.wrap("Aggregate", {"3": ("Double", True)}, {"phase": "Undefined", "keys": [],
                   "pushed_to_olap": False, "distinct_all": False, "traits": [trait]})
            f.raw["operators"][0]["fields"]["columns"] = [{"id": "3", "label_hex": hx("mean")}]
            mapped = lower(f.raw)
            trait["input"] = "1"
            self.assertEqual(mapped, lower(f.raw))
            trait.update(input="2", distinct=True)
            # DISTINCT observes collisions after conversion. Never move it
            # to the integer source when recovering the AVG argument.
            cast_plan = parse_snapshot(lower(f.raw))
            result, = (t for n in cast_plan.plan.nodes for t in getattr(n, "aggregates", ()))
            self.assertEqual((result.input, result.state.source_type, result.distinct), ("2", "Double", True))
            trait["input"] = "1"
            self.assertNotEqual(cast_plan, parse_snapshot(lower(f.raw)))

    def test_explicit_rows_cannot_erase_a_required_native_context(self):
        snapshot = parse_snapshot(lower(Fixture().raw))
        context = mock.Mock(return_value="native_archive_identity")
        with self.assertRaisesRegex(VerificationError, "requires a contextual proof"):
            build_transformation_pair_problem(snapshot, snapshot, 2, observation_snapshot=snapshot,
                                              native_context_prover=context, required_native_context="retained choice",
                                              explicit_rows=True)
        context.assert_not_called()
        with self.assertRaisesRegex(VerificationError, "structural-only"):
            build_transformation_pair_problem(snapshot, snapshot, 2, observation_snapshot=snapshot,
                                              structural_only=True, explicit_rows=True)

    def test_constant_fold_preserves_its_native_evaluation_context(self):
        def fixture(*, folded, value=10):
            f = Fixture()
            threshold = next(n for n in f.expressions if n["content_hex"] == hx(">"))
            threshold["children"][1] = (f.literal(value) if folded else
                                        f.call("+", [f.literal(7), f.literal(3)], data_type()))
            return f

        before, after = fixture(folded=False), fixture(folded=True)
        lower(before.raw)
        lower(after.raw)
        self.assertTrue(proves_constant_context(NativeArchive(before.raw), NativeArchive(after.raw)))

        def rejects(mutator):
            changed = copy.deepcopy(after.raw)
            mutator(changed)
            self.assertFalse(proves_constant_context(NativeArchive(before.raw), NativeArchive(changed)))

        self.assertFalse(proves_constant_context(NativeArchive(before.raw), NativeArchive(fixture(folded=True, value=9).raw)))
        rejects(lambda raw: raw["operators"][0].update(children=["o2"]))
        rejects(lambda raw: raw["operators"][1].update(physical_properties_present=True))
        rejects(lambda raw: raw["expressions"][-1].update(has_side_effects=True))
        rejects(lambda raw: raw["expressions"][-1].update(position_aware=True))
        rejects(lambda raw: next(n for n in raw["expressions"] if n["kind"] == "Argument").update(
            dependency_scope={"outer": None, "inner": raw["operators"][1]["expressions"][0]["root"]}))
        # The original translation is provenance. Sharing its nodes with
        # an executable expression does not make it an additional consumer.
        for f in (before, after):
            f.raw["operators"][0]["expressions"][0]["root"] = f.raw["operators"][1]["expressions"][0]["root"]
        self.assertTrue(proves_constant_context(NativeArchive(before.raw), NativeArchive(after.raw)))
        # A non-value operand may also share that node. Its syntax is checked.
        for f in (before, after):
            f.raw["operators"][2]["expressions"][0]["root"] = f.raw["operators"][1]["expressions"][0]["root"]
        self.assertFalse(proves_constant_context(NativeArchive(before.raw), NativeArchive(after.raw)))

    def test_constant_fold_checks_each_map_definition_and_its_output(self):
        def fixture(folded):
            f = Fixture()
            def body(arg):
                return f.literal(3) if folded else f.call("+", [f.literal(1), f.literal(2)], data_type())
            expr = f.lambda_(body, data_type())
            node = f.wrap("Map", f.scope | {"2": ("Int32", False)},
                          {"definitions": [{"expression": expr, "output": "2"}], "need_to_push": False})
            return f, node

        before, _ = fixture(False)
        after, project = fixture(True)
        lower(before.raw)
        lower(after.raw)
        self.assertTrue(proves_constant_context(NativeArchive(before.raw), NativeArchive(after.raw)))
        project["fields"]["definitions"][0]["output"] = "1"
        self.assertFalse(proves_constant_context(NativeArchive(before.raw), NativeArchive(after.raw)))

    def test_native_congruence_rechecks_row_and_lambda_types(self):
        before = Fixture()
        after = copy.deepcopy(before.raw)
        # A filter transports both input fields, even if a type pass has
        # only recorded the one used by the predicate.
        before.raw["operators"][1]["type"] = row_type({"1": ("Int32", False)})
        nodes = {n["id"]: n for n in before.expressions}
        predicate = nodes[before.raw["operators"][1]["expressions"][0]["root"]]
        args, comparison = (nodes[k] for k in predicate["children"])
        arg = nodes[args["children"][0]]
        for node in (predicate, comparison, nodes[comparison["children"][0]], arg):
            node["type"] = None
        arg["argument_index"] = 65535
        for node in after["expressions"]:
            node["state"] = 3 if node["type"] else node["state"]
        def proof(candidate):
            return proves_constant_context(NativeArchive(before.raw), NativeArchive(candidate))
        self.assertTrue(proof(after))
        self.assertTrue(proves_constant_context(NativeArchive(after), NativeArchive(before.raw)))
        for key in (predicate["id"], comparison["id"], comparison["children"][0]):
            changed = copy.deepcopy(after)
            next(n for n in changed["expressions"] if n["id"] == key)["type"] = data_type("Utf8")
            self.assertFalse(proof(changed), key)
        changed = copy.deepcopy(after)
        changed["operators"][1]["type"] = row_type(before.scope | {"1": ("Int32", True)})
        self.assertFalse(proof(changed))
        changed = copy.deepcopy(after)
        next(n for n in changed["expressions"] if n["id"] == arg["id"])["argument_index"] = 1
        self.assertFalse(proof(changed))
        changed = copy.deepcopy(after)
        next(n for n in changed["expressions"] if n["id"] == comparison["id"])["state"] = 11
        self.assertFalse(proof(changed))
        # The same expression is also referenced as storage configuration.
        for raw in (before.raw, after):
            raw["operators"][2]["expressions"][0]["root"] = predicate["id"]
        self.assertFalse(proof(after))

    def test_closed_binary64_fold_requires_exact_result_bits(self):
        def plan(a, b=None):
            f = Fixture()
            def double(value):
                return f.call("Double", [f.expr("Atom", value)], data_type("Double"))
            def body(arg):
                return double(a) if b is None else f.call("/", [double(a), double(b)], data_type("Double"))
            definition = f.lambda_(body, data_type("Double"))
            f.wrap("Map", f.scope | {"2": ("Double", False)},
                   {"definitions": [{"expression": definition, "output": "2"}], "need_to_push": False})
            return NativeArchive(f.raw)
        quotient = plan("2", "3")
        self.assertTrue(proves_constant_context(quotient, plan("0.6666666666666666")))
        self.assertFalse(proves_constant_context(quotient, plan("0.6666666666666667")))
        self.assertFalse(proves_constant_context(plan("-0.0"), plan("0.0")))
        self.assertFalse(proves_constant_context(plan("1e-310", "2"), plan("5e-311")))
        self.assertFalse(proves_constant_context(plan("1", "0"), plan("0")))

    def test_constant_fold_in_sql_in_keeps_lookup_and_options(self):
        def fixture(folded):
            f = Fixture()
            def body(row):
                item = f.literal(3) if folded else f.call("+", [f.literal(1), f.literal(2)], data_type())
                items = f.expr("List", children=[item], annotation={"kind": 2, "text": "Tuple<Int32>", "flags": 0})
                f.expressions[-1].update(state=3 if folded else 6, constraints_available=not folded,
                                         dependency_scope=None if folded else {"inner": None, "outer": None})
                return f.call("SqlIn", [items, f.member(row, "1"), f.expr("List")], data_type("Bool"))
            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(body, data_type("Bool"))
            return f

        before, after = fixture(False), fixture(True)
        lower(before.raw)
        lower(after.raw)
        self.assertTrue(proves_constant_context(NativeArchive(before.raw), NativeArchive(after.raw)))
        other = copy.deepcopy(after.raw)
        target = next(n for n in other["expressions"] if n["type"] and n["type"]["text"] == "Tuple<Int32>")
        target["state"] = 11  # Execution error
        self.assertFalse(proves_constant_context(NativeArchive(before.raw), NativeArchive(other)))
        other = fixture(True)
        call = next(n for n in other.expressions if n["content_hex"] == hx("SqlIn"))
        call["children"][2] = other.expr("List", children=[other.expr("List", children=[other.expr("Atom", "ansi")])])
        self.assertFalse(proves_constant_context(NativeArchive(before.raw), NativeArchive(other.raw)))
        member = next(n for n in reversed(after.expressions) if n["content_hex"] == hx("Member"))
        member["children"][1] = after.expr("Atom", "0")
        self.assertFalse(proves_constant_context(NativeArchive(before.raw), NativeArchive(after.raw)))

    def test_pruned_row_fields_must_be_unobservable(self):
        f = Fixture()
        expected = lower(f.raw)
        arg = next(node for node in f.expressions if node["kind"] == "Argument")
        # A retired field and a stale type on a retained field are both unused.
        arg["type"] = struct_type(f.scope | {"0": ("Int64", False), "2": ("Int32", True)})
        self.assertEqual(lower(f.raw), expected)
        member = next(node for node in f.expressions if node["content_hex"] == hx("Member"))
        member["children"][1] = f.expr("Atom", "0")
        with self.assertRaisesRegex(AdapterError, "referenced input"):
            lower(f.raw)
        member["children"][1] = f.expr("Atom", "2")
        with self.assertRaisesRegex(AdapterError, "referenced input"):
            lower(f.raw)
        member["content_hex"] = hx("Exists")
        member["children"] = [arg["id"]]
        with self.assertRaisesRegex(AdapterError, "whole-row"):
            lower(f.raw)

    def test_untyped_union_requires_matching_nullability(self):
        f = Fixture(nullable=True)
        node = f.wrap("UnionAll", f.scope, {"columns": [{"output": "0", "inputs": ["0", "1"]}],
                                           "ordered": False}, extra_inputs=["o1"])
        node["type"] = None
        with self.assertRaisesRegex(AdapterError, "nullability"):
            lower(f.raw)

    def test_typed_union_cannot_invent_a_missing_integer_cast(self):
        f = Fixture(nullable=True)
        f.scope["1"] = "Int64", True
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Int64"
        f.raw = f.drop_filter()
        f.raw["operators"][1]["type"] = row_type(f.scope)
        columns = [{"output": "0", "inputs": ["0", "1"]}]
        f.wrap("UnionAll", {"0": ("Int32", True)}, {"columns": columns, "ordered": False}, extra_inputs=["o2"])
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "0", "label_hex": hx("key")}]
        with self.assertRaisesRegex(SnapshotError, "input 1 is Int32, input 2 is Int64"):
            lower(f.raw)

    def test_terminal_observation_preserves_parameters_and_result_types(self):
        f = Fixture(nullable=True)
        param = f.call("Parameter", [f.expr("Atom", "$p"), f.descriptor("Bool")], data_type("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(lambda _: param, data_type("Bool"))
        sort = f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [
            {"column": "1", "ascending": True, "nulls_first": True}]}, [{"role": "limit", "root": None}])
        desc = f.call("ListType", [f.descriptor("String", True)], {"kind": 9, "text": "Type<List<String?>>", "flags": 0})
        f.call("Parameter", [f.expr("Atom", "$items"), desc],
               {"kind": 5, "text": "List<String?>", "flags": 0, "item": data_type("String", True)})
        interface = Lowerer(f.raw).sorted_observation()
        self.assertEqual(interface.parameters, {"$p": ValueType("Bool", False), "$items": ValueType("List<Optional<String>>", False)})
        self.assertEqual(interface.output, parse_snapshot(lower(f.raw)).output_schema())
        self.assertTrue(interface.ordered)
        changed = Fixture(nullable=True)
        nullable = changed.call("Parameter", [changed.expr("Atom", "$p"), changed.descriptor("Bool", True)], data_type("Bool", True))
        changed.raw["operators"][1]["expressions"][0]["root"] = changed.lambda_(lambda _: nullable, data_type("Bool", True))
        middle = parse_snapshot(lower(changed.raw))
        without_parameter = parse_snapshot(lower(Fixture(nullable=True).raw))
        with self.assertRaisesRegex(VerificationError, "inconsistent declared types"):
            build_transformation_pair_problem(without_parameter, middle, 2, observation_snapshot=interface)
        f.raw["unordered_result"] = True
        self.assertFalse(Lowerer(f.raw).sorted_observation().ordered)
        sort["fields"]["phase"] = "Intermediate"
        with self.assertRaisesRegex(AdapterError, "local sort"):
            Lowerer(f.raw).sorted_observation()
        sort["fields"]["phase"] = "Undefined"
        sort["fields"]["order"][0]["column"] = "absent"
        with self.assertRaisesRegex(AdapterError, "sort column is absent"):
            Lowerer(f.raw).sorted_observation()

    def test_check_avg_group_reads_compact_runs_and_reports_numeric_variation(self):
        for data, admitted, varies in (("[0,999999999999999998]\n[1,1]\n[9007199254740992,1]\n", True, False),
                                      ("[1,2]\n[9007199254740992,1]\n", False, True)):
            with mock.patch("sys.stdin", io.StringIO(data)), redirect_stdout(io.StringIO()) as out:
                status = main(["check-avg-group", "--type", "Int64", "--compare-reductions"])
            result = json.loads(out.getvalue())
            self.assertEqual((status, result["admitted"], result["reductions"]["different_means"]),
                             (0 if admitted else 2, admitted, varies))
        data = "[-8,1]\n[5,1]\n[9007199254740992,1]\n[0,999997]\n"
        with mock.patch("sys.stdin", io.StringIO(data)), redirect_stdout(io.StringIO()) as out:
            self.assertEqual(main(["check-avg-group", "--type", "Int64", "--compare-reductions"]), 2)
        result = json.loads(out.getvalue())
        self.assertEqual(result["input_condition"], "integral_avg_final_mean_v2")
        self.assertFalse(result["reductions"]["different_means"])
        self.assertNotEqual(result["attainable_extrema"]["min_mean_hex"], result["attainable_extrema"]["max_mean_hex"])
        with mock.patch("sys.stdin", io.StringIO('{"value":1,"count":3}\n')), redirect_stderr(io.StringIO()):
            self.assertEqual(main(["check-avg-group", "--type", "Int64"]), 2)

    def test_group_proof_requires_an_explicit_valid_premise(self):
        with redirect_stdout(io.StringIO()) as output:
            rc = main(["verify-group-bound", "--capture", "missing.json", "--max-group-rows", "-1"])
        report = json.loads(output.getvalue())
        self.assertEqual((rc, report["status"], report["max_initial_group_rows"]), (2, "UNKNOWN", -1))
        self.assertIn("nonnegative", report["reason"])

    def test_native_endpoint_requires_complete_routing_and_storage_evidence(self):
        f = Fixture()
        f.raw["operators"][2]["fields"]["storage_type"] = 2
        scan = lower(f.raw)["plan"]["nodes"][0]
        f.raw["stage_graph_present"] = True
        f.raw["logical_complete"] = False
        f.raw["stage_graph"]["stage_ids"] = [5]
        for op in f.raw["operators"]:
            op["complete"] = False
            if op["kind"] != "Root":
                op["stage_id"] = 5
        with self.assertRaisesRegex(AdapterError, "stage descriptors cannot be erased"):
            lower(f.raw)
        stage = {"id": "s0", "inputs": [], "nodes": ["o2", "o1", "o0"],
                 "outputs": [{"index": 0, "node": "o0"}], "source_storage": "column"}
        f.raw["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
        self.assertEqual(parse_snapshot(lower(f.raw)).stage_graph.root_stage, "s0")
        for invalid in (True, 1.0, 2.0):
            with self.subTest(storage=repr(invalid)), self.assertRaises(AdapterError):
                bad = copy.deepcopy(f.raw)
                storage = "column" if invalid == 2 else "row"
                bad["operators"][2]["fields"]["storage_type"] = invalid
                bad["execution"]["reads"]["o2"]["storage"] = storage
                bad["execution"]["graph"]["stages"][0]["source_storage"] = storage
                lower(bad)
        for key, value in (("error_on_nonempty", True), ("open_error", {"kind": "literal", "type": "Bool", "value": True})):
            with self.subTest(key=key), self.assertRaises(AdapterError):
                bad = copy.deepcopy(f.raw)
                bad["execution"]["reads"]["o2"][key] = value
                lower(bad)
        scan["storage"] = "wrong"
        with self.assertRaisesRegex(AdapterError, "captured storage"):
            lower(f.raw)
        scan["storage"] = "column"
        stage["nodes"].remove("o1")
        with self.assertRaisesRegex(AdapterError, "incomplete routed stage"):
            lower(f.raw)

    def test_stream_lookup_join_keeps_probe_nulls_and_checks_the_physical_pair(self):
        for kind in ("Left", "Inner"):
            f = Fixture(nullable=True)
            root, _, read = f.raw["operators"]
            scan = lower(f.raw)["plan"]["nodes"][0]
            table = f.expr("Atom", "U")
            setting = f.expr("List", children=[
                f.expr("List", children=[f.expr("Atom", name), f.expr("Atom", value)])
                for name, value in (("Strategy", "LookupJoinRows"), ("AllowNullKeysPrefixSize", "0"))])
            f.raw["registry"][2]["column_hex"] = hx("k")
            f.raw["catalog"]["tables"].append({
                "name": "U", "columns": [{"name": "k", "type": "Int32", "nullable": False}],
                "primary_key": ["k"], "unique_keys": [{"columns": ["k"], "nulls_distinct": False}]})
            pair = "Tuple<Struct<'0':Int32,'1':Int32?>,Struct<'2':Int32>?,Uint64>"
            signature = {"kind": 5, "text": f"List<{pair}>", "flags": 0, "item": {"kind": 2, "text": pair, "flags": 0}}
            fields = {"table_identity": "U", "sys_view_hex": "", "columns": ["2"], "strategy": 1,
                      "prefix": None, "source_read": None, "allow_null_keys": False, "keys_from_input_lookup": False,
                      "join_kind": kind, "residual_keys": [], "keys": [{"input": "1", "column_hex": hx("k")}]}
            target = f.op("o3", "TableLookupJoin", ["o2"], signature, fields,
                          [{"role": "table", "root": table}, {"role": "filter", "root": None}])
            output = row_type({**f.scope, "2": ("Int32", kind == "Left")})
            join = f.op("o1", "IndexLookupJoin", ["o3"], output,
                        {"join_kind": kind, "keys": [{"left": "1", "right": "2", "equal_nulls": False}]}, [])
            root["fields"]["columns"].append({"id": "2", "label_hex": hx("matched")})
            read["stage_id"], target["stage_id"], join["stage_id"] = 0, 1, 1
            f.raw.update(operators=[root, join, read, target], stage_graph_present=True, logical_complete=False)
            link = {"from": 0, "to": 1, "output_index": 0, "kind": "StreamLookup", "used_ids": [],
                    "table": table, "columns": None, "input_type": None, "settings": setting}
            f.raw["stage_graph"].update(stage_ids=[0, 1], connections=[link])
            stages = [{"id": "s0", "inputs": [], "nodes": ["o2"], "source_storage": "row",
                       "outputs": [{"index": 0, "node": "o2"}]},
                      {"id": "s1", "inputs": ["o2"], "nodes": ["o3", "o1", "o0"], "source_storage": None,
                       "outputs": [{"index": 0, "node": "o0"}]}]
            edge = {"id": "e0", "producer": "s0", "producer_output": 0, "consumer": "s1", "consumer_input": 0,
                    "occurrence": 0, "kind": "stream_lookup"}
            f.raw["execution"] = {"reads": {"o2": scan}, "graph": {
                "assumptions": [], "root_stage": "s1", "stages": stages, "edges": [edge]}}
            parsed = parse_snapshot(lower(f.raw))
            self.assertEqual(["map", "broadcast"], [e.kind for e in parsed.stage_graph.edges])
            self.assertEqual(kind.lower(), parsed.plan.node_map()["o1"].kind)
            self.assertFalse(parsed.plan.node_map()["o1"].keys[0].equal_nulls)
            for record, key, wrong in (
                (fields, "allow_null_keys", True), (fields, "strategy", 0), (fields, "keys", []),
                (fields, "join_kind", "LeftSemi"), (fields, "prefix", {}), (fields, "residual_keys", [{}]),
                (link, "input_type", table), (link, "table", setting), (link, "settings", table),
                (join["fields"]["keys"][0], "equal_nulls", True), (join["fields"]["keys"][0], "left", "0"),
                (join, "stage_id", 0), (signature["item"], "text", "Tuple<>"), (edge, "kind", "map"),
            ):
                with self.subTest(field=key, kind=kind), mock.patch.dict(record, {key: wrong}):
                    with self.assertRaises((AdapterError, SnapshotError)):
                        lower(f.raw)

    def test_ordered_row_limit_preserves_the_full_count_and_the_physical_key(self):
        f = Fixture()
        _, select, read = f.raw["operators"]
        scan = lower(f.raw)["plan"]["nodes"][0]
        table = f.raw["catalog"]["tables"][0]
        table.update(primary_key=["k"], unique_keys=[{"columns": ["k"], "nulls_distinct": False}])
        count = 2 ** 32 + 3
        bound = f.call("Uint64", [f.expr("Atom", str(count))], data_type("Uint64"))
        next(r for r in read["expressions"] if r["role"] == "limit")["root"] = bound
        read["fields"]["sort_direction"] = 1
        scan.update(native_sort_direction=1, pushed_limit={"kind": "literal", "type": "Uint64", "value": count})
        read["stage_id"], select["stage_id"] = 0, 1
        f.raw.update(stage_graph_present=True, logical_complete=False)
        f.raw["stage_graph"].update(stage_ids=[0, 1], connections=[
            {"from": 0, "to": 1, "output_index": 0, "kind": "Merge", "used_ids": ["0"]}])
        stages = [{"id": "s0", "inputs": [], "nodes": ["o2"], "source_storage": "row",
                   "outputs": [{"index": 0, "node": "o2"}]},
                  {"id": "s1", "inputs": ["o2"], "nodes": ["o1", "o0"], "source_storage": None,
                   "outputs": [{"index": 0, "node": "o0"}]}]
        key = {"column": "0", "ascending": True, "nulls_first": True}
        edge = {"id": "e0", "producer": "s0", "producer_output": 0, "consumer": "s1", "consumer_input": 0,
                "occurrence": 0, "kind": "merge", "order": [key]}
        f.raw["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s1", "stages": stages, "edges": [edge]}}
        nodes = parse_snapshot(lower(f.raw)).plan.node_map()
        self.assertIsNone(nodes[nodes["o2"].input].pushed_limit)
        self.assertEqual(nodes["o2"].limit.value, count)
        key["ascending"] = False
        with self.assertRaisesRegex(AdapterError, "row sort direction"):
            lower(f.raw)
        key.update(ascending=True, column="1")
        with self.assertRaisesRegex(AdapterError, "complete required integer primary key"):
            lower(f.raw)
        key["column"] = "0"
        table.update(primary_key=["k", "x"], unique_keys=[{"columns": ["k", "x"], "nulls_distinct": False}])
        nodes = parse_snapshot(lower(f.raw)).plan.node_map()
        self.assertEqual([o.column for o in nodes["o2"].order], ["0", "1"])
        self.assertEqual(nodes["o2"].limit.value, count)
        # A local Map appends columns in read order and stays above the cap.
        project = copy.deepcopy(f.raw)
        expression = f.lambda_(lambda arg: f.member(arg, "1"), result_type=data_type())
        mapped = Fixture.op("o3", "Map", ["o2"], row_type({**f.scope, "2": ("Int32", False)}),
                            {"definitions": [{"output": "2", "expression": expression}], "need_to_push": False}, [])
        mapped["stage_id"] = 0
        project["expressions"] = f.raw["expressions"]
        project["operators"].append(mapped)
        project["operators"][1]["children"] = ["o3"]
        project["operators"][1]["type"] = mapped["type"]
        source, target = project["execution"]["graph"]["stages"]
        source["nodes"].append("o3")
        source["outputs"][0]["node"] = "o3"
        target["inputs"] = ["o3"]
        mapped_nodes = parse_snapshot(lower(project)).plan.node_map()
        self.assertEqual(mapped_nodes["o3"].input, "o2")
        self.assertTrue(mapped_nodes["o3"].ordered)
        self.assertEqual(mapped_nodes["o2"].limit.value, count)
        mapped["fields"]["definitions"][0]["output"] = "1"
        with self.assertRaisesRegex(AdapterError, "key-preserving Map"):
            lower(project)
        scan["pushed_limit"]["value"] = 3
        with self.assertRaisesRegex(AdapterError, "limit differs"):
            lower(f.raw)

    def _ordered_shard_top(self):
        f = Fixture()
        root, _, read = f.raw["operators"]
        read["fields"]["storage_type"] = 2
        scan = lower(f.raw)["plan"]["nodes"][0]
        table = f.raw["catalog"]["tables"][0]
        table.update(primary_key=["k", "x"], unique_keys=[{"columns": ["k", "x"], "nulls_distinct": False}])
        order = [{"column": iu, "ascending": True, "nulls_first": True} for iu in f.scope]
        count = f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", "3")], data_type("Uint64")), data_type("Uint64"))
        sort = f.op("o1", "TopSort", ["o2"], row_type(f.scope), {"phase": "Intermediate", "order": order},
                    [{"role": "limit", "root": count}])
        f.raw["operators"] = [root, sort, read]
        read["fields"]["sort_direction"] = 1
        scan["native_sort_direction"] = 1
        sort["stage_id"] = read["stage_id"] = 5
        f.raw.update(stage_graph_present=True, logical_complete=False)
        f.raw["stage_graph"]["stage_ids"] = [5]
        stage = {"id": "s0", "inputs": [], "nodes": ["o2", "o1", "o0"],
                 "outputs": [{"index": 0, "node": "o0"}], "source_storage": "column"}
        f.raw["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}

        def prefix(n):
            root = f.call("Uint64", [f.expr("Atom", str(n))], data_type("Uint64"))
            next(r for r in read["expressions"] if r["role"] == "limit")["root"] = root
            scan["pushed_limit"] = {"kind": "literal", "type": "Uint64", "value": n}

        return f, sort, read, scan, order, prefix

    def test_ordered_shard_prefix_and_local_top_must_agree(self):
        f, _, read, scan, order, prefix = self._ordered_shard_top()
        for n in (3, 5, 2**32, 2**32 + 1, 2**32 + 2, 2**64 - 1):
            prefix(n)
            lowered = parse_snapshot(lower(f.raw)).plan.node_map()
            self.assertIsNone(lowered["o2"].pushed_limit)
            self.assertEqual(lowered["o1"].limit.value, 3)
            self.assertEqual(scan["pushed_limit"]["value"], n)
        from dataclasses import replace
        from native_adapter.storage import check_ordered_reads
        from rbo_verifier.ir import Expr

        def check_default(default):
            snapshot = parse_snapshot(lower(f.raw))
            key = Expr("column", column="0")
            positive = Expr("gt", (key, Expr("literal", result_type="Int32", value=0)))
            guarded = Expr("if_present", (positive, Expr("bound", depth=0), default), result_type="Bool", nullable=False)
            nodes = tuple(replace(n, predicate=guarded) if n.id == "o2" else n for n in snapshot.plan.nodes)
            check_ordered_reads(replace(snapshot, plan=replace(snapshot.plan, nodes=nodes)), {"o2": 1})

        check_default(Expr("literal", result_type="Bool", value=False))
        with self.assertRaisesRegex(AdapterError, "ordered read predicate may fail"):
            check_default(Expr("opaque", result_type="Bool", nullable=False, fingerprint="unaudited"))
        for n in (1, 2):
            prefix(n)
            with self.assertRaisesRegex(AdapterError, "smaller than"):
                lower(f.raw)
        prefix(3)
        read["fields"]["sort_direction"] = 2
        with self.assertRaisesRegex(AdapterError, "direction differs"):
            lower(f.raw)
        scan["native_sort_direction"] = 2
        with self.assertRaisesRegex(AdapterError, "complete required integer primary key"):
            lower(f.raw)
        for field in order:
            field.update(ascending=False, nulls_first=False)
        self.assertIsNone(parse_snapshot(lower(f.raw)).plan.node_map()["o2"].pushed_limit)

    def test_large_ordered_limits_disable_only_the_storage_cap(self):
        f, sort, _, scan, _, prefix = self._ordered_shard_top()
        for request in (2**32, 2**32 + 1, 2**32 + 3, 2**64 - 2):
            prefix(request)
            sort["expressions"][0]["root"] = f.lambda_(
                lambda _: f.call("Uint64", [f.expr("Atom", str(request))], data_type("Uint64")),
                data_type("Uint64"))
            nodes = parse_snapshot(lower(f.raw)).plan.node_map()
            self.assertEqual(nodes["o1"].limit.value, request)
            self.assertIsNone(nodes["o2"].pushed_limit)
            self.assertEqual(scan["pushed_limit"]["value"], request)

    def test_storage_full_key_breaks_ties_before_local_prefix(self):
        f, sort, read, scan, order, prefix = self._ordered_shard_top()
        read["fields"]["sort_direction"] = 2
        scan["native_sort_direction"] = 2
        for field in order:
            field.update(ascending=False, nulls_first=False)
        order.pop()
        for request, effective in ((2, 2), (3, 3), (2**32, None), (2**32 + 3, None)):
            # Storage can break ties before the local TopSort observes a
            # shorter order. Even an insufficient storage cap is observable.
            prefix(request)
            nodes = parse_snapshot(lower(f.raw)).plan.node_map()
            self.assertIsNone(nodes[nodes["o2"].input].pushed_limit)
            self.assertEqual([o.column for o in nodes["o2"].order], ["0", "1"])
            self.assertFalse(any(o.ascending for o in nodes["o2"].order))
            self.assertEqual([o.column for o in nodes["o1"].order], ["0"])
            self.assertEqual(nodes["o1"].limit.value, 3)
            limit = nodes["o2"].limit
            self.assertEqual(limit.value if limit else None, effective)
        for change in ({"column": "1"}, {"ascending": True}):
            previous = order[0].copy()
            order[0].update(change)
            with self.assertRaisesRegex(AdapterError, "complete required integer primary key"):
                lower(f.raw)
            order[0] = previous
        sort["fields"]["phase"] = "Final"
        with self.assertRaisesRegex(AdapterError, "private task-local TopSort"):
            lower(f.raw)
        sort["fields"]["phase"] = "Intermediate"
        scan["pushed_limit"]["value"] = 10
        with self.assertRaisesRegex(AdapterError, "limit differs"):
            lower(f.raw)
        del scan["native_sort_direction"]
        with self.assertRaisesRegex(AdapterError, "direction differs"):
            lower(f.raw)

    def test_storage_and_yql_string_predicates_have_the_same_interpretation(self):
        from native_adapter.storage import storage_predicate
        args = [{"kind": "column", "column": "a"}, {"kind": "literal", "type": "String", "value": "xy"}]
        for name, native in (("string_contains", "StringContains"), ("ends_with", "EndsWith")):
            for nullable in (False, True):
                pushed = {"kind": "opaque", "fingerprint": "yql-string-predicate-v1:" + name,
                          "type": "Bool", "nullable": nullable, "args": args}
                logical = {"kind": "text_call", "name": native, "type": "Bool", "nullable": nullable, "args": args}
                self.assertEqual(storage_predicate({"kind": "not", "arg": pushed}), {"kind": "not", "arg": logical})
                other = {**pushed, "fingerprint": "other:" + name}
                self.assertEqual(storage_predicate(other), other)

    def test_simple_ilike_checks_both_yql_and_olap_arguments(self):
        from native_adapter.storage import olap_filter

        f = Fixture(nullable=True)
        read = f.raw["operators"][2]
        f.scope["1"] = "Utf8", True
        read["type"] = row_type(f.scope)
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Utf8"
        members = [f.expr("List", children=[f.expr("Atom", key), f.descriptor(*kind)]) for key, kind in f.scope.items()]
        struct = f.call("StructType", members, {"kind": 9, "text": "Type<Struct>", "flags": 0})
        source = f.call("KqpOlapApplyColumnArg", [struct, f.expr("Atom", "1")], None)
        pattern = f.expr("Atom", "FoO")
        literal = f.call("String", [pattern], data_type("String"))
        args = f.expr("List", children=[source, literal])
        name = f.expr("Atom", "String._yql_AsciiContainsIgnoreCase")
        flag = f.descriptor("Bool")
        udf = f.call("KqpOlapUdf", [args, name, flag], None)
        flow = f.expr("Argument", "flow")
        body = f.call("KqpOlapFilter", [flow, f.call("KqpOlapNot", [udf], None)], None)
        process = f.expr("Lambda", children=[f.expr("Arguments", children=[flow]), body])
        next(r for r in read["expressions"] if r["role"] == "olap_filter")["root"] = process
        row = f.expr("Argument", "row", annotation=struct_type(f.scope))
        value = f.member(row, "1")
        logical = f.call("StringContainsIgnoreCase", [value, literal], data_type("Bool"))
        reader = Lowerer(f.raw)
        expected = reader.scalar(logical, row, f.scope)
        self.assertEqual(expected.signature, ("Bool", False))
        self.assertEqual(expected.expression["args"][1]["value"], "foo")
        for module in ("String", "OlapKernels"):
            reader.archive.expressions[name]["content_hex"] = hx(module + "._yql_AsciiContainsIgnoreCase")
            self.assertEqual(olap_filter(reader, read, f.scope), {"kind": "not", "arg": expected.expression})

        # Only the named column survives in the duplicated read.
        pruned = Lowerer(copy.deepcopy(f.raw))
        pruned.archive.expressions[struct]["type"]["text"] = "Type<Struct<'0':Int32,'1':Utf8?>>"
        kept = {"1": f.scope["1"]}
        self.assertEqual(olap_filter(pruned, read, kept), {"kind": "not", "arg": expected.expression})
        with self.assertRaisesRegex(AdapterError, "differs from the read schema"):
            olap_filter(pruned, read, {"1": ("Utf8", False)})
        with self.assertRaisesRegex(AdapterError, "unsupported OLAP kernel column"):
            olap_filter(pruned, read, {"0": f.scope["0"]})
        pruned.archive.expressions[struct]["type"]["text"] = "Type<Struct<'1':Utf8?>>"
        with self.assertRaisesRegex(AdapterError, "differs from the read type"):
            olap_filter(pruned, read, kept)

        for node, change, error in (
                (name, {"content_hex": hx("Unknown._yql_AsciiContainsIgnoreCase")}, "unsupported OLAP UDF"),
                (udf, {"children": [args, name, f.descriptor("Bool", True)]}, "required Boolean"),
                (args, {"children": [source, source]}, "expected OLAP kernel String"),
                (source, {"children": [struct, f.expr("Atom", "0")]}, "text and a literal"),
                (pattern, {"content_hex": hx("é")}, "ASCII pattern"),
                (pattern, {"content_hex": hx("f\0o")}, "ASCII pattern")):
            with self.subTest(change=change), self.assertRaisesRegex(AdapterError, error):
                changed = Lowerer(copy.deepcopy(f.raw))
                changed.archive.expressions[node].update(change)
                olap_filter(changed, read, f.scope)
        reader.archive.expressions[logical]["children"] = [value, value]
        with self.assertRaisesRegex(AdapterError, "direct text literal"):
            reader.scalar(logical, row, f.scope)

    def test_pushed_kernel_uses_positional_arguments_and_keeps_residual_predicate(self):
        f, _ = conditional_scan(False)
        read = f.raw["operators"][2]
        read["fields"]["storage_type"] = 2
        scan = lower(f.raw)["plan"]["nodes"][0]

        def args(*params):
            return f.expr("Arguments", children=params)

        flow = f.expr("Argument", "flow")
        left, right = (f.expr("Argument", name) for name in ("left", "right"))
        f.expressions[-1]["argument_index"] = 1
        members = [f.expr("List", children=[f.expr("Atom", name), f.descriptor("Int32")]) for name in f.scope]
        struct = f.call("StructType", members, {"kind": 9, "text": "Type<Struct>", "flags": 0})
        sources = [f.call("KqpOlapApplyColumnArg", [struct, f.expr("Atom", name)], None) for name in ("1", "0")]
        formals = args(left, right)
        body = f.call("<", [left, right], None)
        function = f.expr("Lambda", children=[formals, body])
        kernel_name = f.expr("Atom", "")
        call = f.call("KqpOlapApply", [function, f.expr("List", children=sources), kernel_name], None)
        both = f.call("KqpOlapAnd", [call, call], None)
        process = f.expr("Lambda", children=[args(flow), f.call("KqpOlapFilter", [flow, both], None)])
        next(r for r in read["expressions"] if r["role"] == "olap_filter")["root"] = process
        residual = {"kind": "literal", "type": "Bool", "value": False}
        scan.update(native_olap_filter=True, predicate=residual)
        f.raw.update(stage_graph_present=True, logical_complete=False)
        f.raw["stage_graph"]["stage_ids"] = [5]
        for op in f.raw["operators"]:
            op["complete"] = False
            if op["kind"] != "Root":
                op["stage_id"] = 5
        stage = {"id": "s0", "inputs": [], "nodes": ["o2", "o1", "o0"],
                 "outputs": [{"index": 0, "node": "o0"}], "source_storage": "column"}
        f.raw["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
        comparison = {"kind": "lt", "left": {"kind": "column", "column": "1"}, "right": {"kind": "column", "column": "0"}}
        expected = {"kind": "and", "args": [residual, {"kind": "and", "args": [comparison, comparison]}]}
        self.assertEqual(lower(f.raw)["plan"]["nodes"][0]["predicate"], expected)
        # A dropped range or OLAP predicate must not turn into a full read.
        bad = copy.deepcopy(f.raw)
        bad["execution"]["reads"]["o2"]["predicate"] = None
        with self.assertRaisesRegex(AdapterError, "predicate"):
            lower(bad)
        bad = copy.deepcopy(f.raw)
        bad_read = bad["operators"][2]
        bad_read["fields"]["has_range_info"] = False
        bad_read["expressions"] = [{**e, "root": None} if e["role"] == "ranges" else e for e in bad_read["expressions"]]
        bad["execution"]["reads"]["o2"].pop("native_olap_filter")
        bad["execution"]["reads"]["o2"]["predicate"] = None
        with self.assertRaisesRegex(AdapterError, "predicate"):
            lower(bad)
        for node, change, error in (
                (kernel_name, {"content_hex": hx("custom")}, "named OLAP"),
                (body, {"children": [flow, right]}, "free argument"),
                (formals, {"children": [left, left]}, "invalid OLAP kernel parameters"),
                (right, {"argument_index": 0}, "argument index"),
                (struct, {"children": members[1:]}, "differs from the read schema"),
                (both, {"has_side_effects": True}, "unsafe scalar")):
            with self.subTest(change=change):
                raw = copy.deepcopy(f.raw)
                next(n for n in raw["expressions"] if n["id"] == node).update(change)
                with self.assertRaisesRegex(AdapterError, error):
                    lower(raw)

    def test_unstaged_column_filter_uses_the_storage_program(self):
        f = Fixture(nullable=True)
        read = f.raw["operators"][2]
        read.update(complete=False)
        read["fields"]["storage_type"] = 2
        f.raw["logical_complete"] = False
        outer_filter = f.raw["operators"][1]
        outer_filter["fields"]["partially_pushed_down"] = True
        roles = {r["role"]: r for r in read["expressions"]}
        roles["original_predicate"]["root"] = outer_filter["expressions"][0]["root"]
        row = f.expr("Argument", "row")
        args = f.expr("Arguments", children=[row])
        comparison = f.expr("List", children=[f.expr("Atom", "eq"), f.expr("Atom", "1"), f.literal(7),
                                               f.call("OptionalType", [f.descriptor("Bool")], None)])
        fallback = f.call("Bool", [f.expr("Atom", "false")], data_type("Bool"))
        predicate = f.expr("List", children=[f.expr("Atom", "??"), comparison, fallback, f.descriptor("Bool")])
        body = f.call("KqpOlapFilter", [row, predicate], None)
        roles["olap_filter"]["root"] = f.expr("Lambda", children=[args, body])
        scan = next(n for n in lower(f.raw)["plan"]["nodes"] if n["op"] == "scan")
        self.assertEqual(scan["predicate"]["kind"], "if_present")
        self.assertEqual(scan["predicate"]["optional"]["left"], {"kind": "column", "column": "1"})
        self.assertEqual(scan["predicate"]["optional"]["right"]["value"], 7)
        for field in ("physical_properties_present", "stage_id"):
            changed = copy.deepcopy(f.raw)
            changed["operators"][2][field] = True if field == "physical_properties_present" else 1
            with self.assertRaises(AdapterError):
                lower(changed)
        next(n for n in f.expressions if n["id"] == comparison)["children"][-1] = f.descriptor("Bool")
        with self.assertRaisesRegex(AdapterError, "result descriptor"):
            lower(f.raw)

    def test_storage_null_checks_use_the_physical_operator_and_column(self):
        f = Fixture(nullable=True)
        read = f.raw["operators"][2]
        read.update(complete=False)
        read["fields"]["storage_type"] = 2
        f.raw["logical_complete"] = False
        roles = {r["role"]: r for r in read["expressions"]}
        roles["original_predicate"]["root"] = f.raw["operators"][1]["expressions"][0]["root"]
        row = f.expr("Argument", "row")
        args = f.expr("Arguments", children=[row])
        op, column = f.expr("Atom", "exists"), f.expr("Atom", "1")
        body = f.call("KqpOlapFilter", [row, f.expr("List", children=[op, column])], None)
        roles["olap_filter"]["root"] = f.expr("Lambda", children=[args, body])
        exists = {"kind": "exists", "arg": {"kind": "column", "column": "1"}}
        def predicate():
            return next(n for n in lower(f.raw)["plan"]["nodes"] if n["op"] == "scan")["predicate"]
        self.assertEqual(predicate(), exists)
        expressions = {n["id"]: n for n in f.expressions}
        expressions[op]["content_hex"] = hx("empty")
        self.assertEqual(predicate(), {"kind": "not", "arg": exists})
        expressions[column]["content_hex"] = hx("missing")
        with self.assertRaisesRegex(AdapterError, "OLAP unary"):
            predicate()

    def test_native_column_range_interpreter_uses_the_captured_key_and_every_arm(self):
        from native_adapter.lower import Lowerer
        from native_adapter.storage import storage_range
        f = Fixture()
        read = f.raw["operators"][2]
        read["fields"].update(storage_type=2, has_range_info=True, range_used_prefix_len=1,
                              range_key_columns_hex=[hx("k")], range_point_prefix_len=0, range_expected_max_ranges=2,
                              range_main_table_hex=hx("T"), range_point_prefixes=[])
        table = f.raw["catalog"]["tables"][0]
        table["primary_key"] = ["k"]
        scan = {"columns": [{"source": "x", "output": "1"}], "predicate_columns": [{"source": "k", "output": "private"}]}

        def leaf(op, value):
            return f.call("RangeFor", [f.expr("Atom", op), f.literal(value), f.descriptor("Int32")], None)

        low, high, point = leaf(">=", 1), leaf("<", 3), leaf("===", 10)
        interval = f.call("RangeIntersect", [low, high], None)
        union = f.call("RangeUnion", [interval, point], None)
        cap = f.call("Uint64", [f.expr("Atom", "10000")], None)
        nested = f.call("RangeIntersect", [union], None)
        root = f.call("RangeFinalize", [f.call("RangeMultiply", [cap, nested], None)], None)
        next(role for role in read["expressions"] if role["role"] == "ranges")["root"] = root
        unassigned = copy.deepcopy(f.raw)
        unassigned["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
        unassigned["logical_complete"] = False
        unassigned["operators"][2]["complete"] = False
        typed = lower(unassigned)
        self.assertEqual(typed["plan"]["nodes"][0]["predicate"]["kind"], "or")
        # A pruned key stays private to the scan's range even when the lambda
        # and root transport only the other column.
        unassigned["operators"][2]["fields"]["columns"].pop(0)
        unassigned["operators"][2]["type"] = row_type({"1": f.scope["1"]})
        unassigned["operators"][1]["type"] = row_type({"1": f.scope["1"]})
        unassigned["operators"][0]["fields"]["columns"].pop(0)
        hidden = lower(unassigned)["plan"]["nodes"][0]
        self.assertEqual(hidden["predicate_columns"], [{"source": "k", "output": "$rbo_scan_predicate_0"}])
        self.assertEqual(hidden["predicate"]["args"][1]["left"]["column"], "$rbo_scan_predicate_0")
        reader = Lowerer(NativeArchive(f.raw))
        value = storage_range(reader, read, scan, table).predicate
        self.assertEqual(value["kind"], "or")
        both, last = value["args"]
        self.assertEqual(both["kind"], "and")
        terms = [*both["args"], last]
        self.assertEqual([(t["kind"], t["right"]["value"]) for t in terms], [("gte", 1), ("lt", 3), ("eq", 10)])
        self.assertEqual([t["left"]["column"] for t in terms], ["private"] * 3)
        # RangeFor casts its operand to the key type. Out-of-domain
        # integers select the entire required key domain or none of it.
        original = list(reader.archive.expressions[point]["children"])
        for op, kind, n, expected in (("==", "Uint64", 7, None), ("<", "Uint64", 2**31, True),
                                      (">=", "Uint64", 2**31, False), ("===", "Uint64", 2**31, False),
                                      (">", "Int64", -2**31 - 1, True), ("<=", "Int64", -2**31 - 1, False),
                                      ("!=", "Uint64", 2**31, True), ("!=", "Int64", -2**31 - 1, True)):
            operand = f.call(kind, [f.expr("Atom", str(n))], data_type(kind))
            changed = Lowerer(NativeArchive(copy.deepcopy(f.raw)))
            term = changed.archive.expressions[point]
            changed.archive.expressions[term["children"][0]]["content_hex"] = hx(op)
            term["children"] = [original[0], operand, original[2]]
            result = storage_range(changed, read, scan, table).predicate["args"][1]
            if expected is None:
                self.assertEqual((result["kind"], result["right"]["type"], result["right"]["value"]), ("eq", "Int32", 7))
            else:
                self.assertEqual(result, {"kind": "literal", "type": "Bool", "value": expected})
        table["primary_key"] = ["x"]
        with self.assertRaisesRegex(AdapterError, "physical range key"):
            storage_range(reader, read, scan, table)
        table["primary_key"] = ["k"]
        reader.archive.expressions[point]["has_side_effects"] = True
        with self.assertRaisesRegex(AdapterError, "unsafe scalar"):
            storage_range(reader, read, scan, table)

    def test_range_excludes_one_key_and_preserves_every_suffix(self):
        from native_adapter.lower import Lowerer
        from native_adapter.storage import storage_range

        for kind, value in (("Int32", -(2**31)), ("Utf8", "кот"), ("String", "skip")):
            with self.subTest(kind=kind):
                f = Fixture()
                read = f.raw["operators"][2]
                table = {"primary_key": ["k", "x"],
                         "columns": [{"name": n, "type": kind, "nullable": False} for n in ("k", "x")]}
                scan = {"columns": [{"source": "k", "output": "key"}]}
                read["fields"].update(storage_type=2, has_range_info=True, range_used_prefix_len=1,
                                      range_key_columns_hex=[hx("k"), hx("x")], range_point_prefix_len=0,
                                      range_expected_max_ranges=2, range_main_table_hex=hx("T"), range_point_prefixes=[])

                def call(name, *args):
                    return f.call(name, args, None)

                cap = call("Uint64", f.expr("Atom", "10000"))
                literal = f.call(kind, [f.expr("Atom", str(value))], data_type(kind))
                point = call("RangeFor", f.expr("Atom", "!="), literal, f.descriptor(kind))
                null = call("Nothing", f.descriptor(kind, optional=True))
                endpoint = f.expr("List", children=[null, call("Int32", f.expr("Atom", "0"))])
                suffix = call("AsRange", f.expr("List", children=[endpoint, endpoint]))
                first = call("RangeUnion", call("RangeMultiply", cap, point, suffix))
                root = call("RangeFinalize", call("RangeMultiply", cap, first))
                next(r for r in read["expressions"] if r["role"] == "ranges")["root"] = root
                reader = Lowerer(NativeArchive(f.raw))
                equal = {"kind": "eq", "left": {"kind": "column", "column": "key"},
                         "right": {"kind": "literal", "type": kind, "value": value}}
                self.assertEqual(storage_range(reader, read, scan, table).predicate, {"kind": "not", "arg": equal})
                table["columns"][0]["nullable"] = True
                with self.assertRaisesRegex(AdapterError, "required type"):
                    storage_range(reader, read, scan, table)

    def test_closed_composite_range_uses_only_the_point_prefix_and_first_interval(self):
        from native_adapter.lower import Lowerer
        from native_adapter.storage import storage_range

        f = Fixture()
        names = ["k", "day", "t"]
        kinds = ["Int32", "Date", "Timestamp"]
        table = {"primary_key": names, "columns": [{"name": n, "type": t, "nullable": False}
                                                   for n, t in zip(names, kinds)]}
        scan = {"columns": [{"source": n, "output": n} for n in names]}
        read = f.raw["operators"][2]
        read["fields"].update(storage_type=2, has_range_info=True, range_used_prefix_len=3,
                              range_key_columns_hex=list(map(hx, names)), range_point_prefix_len=1,
                              range_expected_max_ranges=1, range_main_table_hex=hx("T"), range_point_prefixes=[])

        def call(name, *args):
            return f.call(name, args, None)

        def leaf(kind, op, n):
            literal = f.call(kind, [f.expr("Atom", str(n))], data_type(kind))
            return call("RangeFor", f.expr("Atom", op), literal, f.descriptor(kind))

        cap = call("Uint64", f.expr("Atom", "10000"))
        point = leaf("Int32", "==", 1)
        wide_point = leaf("Int32", "===", 1)
        day = leaf("Date", "==", 1)
        span = call("RangeIntersect", leaf("Date", ">=", 2), leaf("Date", "<=", 3))
        time = leaf("Timestamp", "===", 5)
        empty = call("RangeIntersect", leaf("Timestamp", ">=", 6), leaf("Timestamp", "<=", 5))

        def decode(first, second, third):
            suffix = call("RangeMultiply", cap, second, third)
            body = call("RangeUnion", call("RangeMultiply", cap, first, suffix))
            root = call("RangeFinalize", call("RangeMultiply", cap, body))
            next(r for r in read["expressions"] if r["role"] == "ranges")["root"] = root
            return storage_range(Lowerer(NativeArchive(f.raw)), read, scan, table).predicate

        def fields(predicate):
            return [(t["left"]["column"], t["kind"], t["right"]["value"]) for t in predicate["args"]]

        self.assertEqual(fields(decode(point, span, time)), [("k", "eq", 1), ("day", "gte", 2), ("day", "lte", 3)])
        self.assertEqual(fields(decode(point, day, time)), [("k", "eq", 1), ("day", "eq", 1), ("t", "eq", 5)])
        self.assertEqual(decode(point, span, empty), {"kind": "literal", "type": "Bool", "value": False})
        with self.assertRaisesRegex(AdapterError, "same-type literal"):
            decode(point, span, leaf("Int32", "==", 5))
        with self.assertRaisesRegex(AdapterError, "same-type literal"):
            decode(wide_point, day, time)

    def test_range_point_collection_validates_lambda_bindings_and_cap(self):
        from native_adapter.lower import Lowerer
        from native_adapter.storage import storage_range

        f = Fixture()
        def call(name, *args):
            return f.call(name, list(args), None)
        def number(name, n):
            return call(name, f.expr("Atom", str(n)))
        def sequence(*parts):
            return f.expr("List", children=list(parts))
        def handler(body, label):
            arg = f.expr("Argument", label)
            return f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), body(arg)])

        read = f.raw["operators"][2]
        read["fields"].update(storage_type=2, has_range_info=True, range_used_prefix_len=1,
                              range_key_columns_hex=[hx("k")], range_point_prefix_len=1, range_expected_max_ranges=3,
                              range_main_table_hex=hx("T"), range_point_prefixes=[])
        table = f.raw["catalog"]["tables"][0]
        table["primary_key"] = ["k"]
        desc = f.descriptor("Int32")
        cap = number("Uint64", 10000)
        nth = f.expr("Atom", "0")
        def select(item):
            return call("AsList", call("Nth", item, nth), call("Nth", item, f.expr("Atom", "1")))
        pair = f.expr("List", children=[f.literal(6), f.literal(9)],
                      annotation={"kind": 2, "text": "Tuple<Int32,Int32>", "flags": 0})
        data = call("Map", call("Just", pair), handler(select, "tuple"))
        bound = handler(lambda item: call("RangeMultiply", cap, call("RangeFor", f.expr("Atom", "==="), item, desc)), "key")
        endpoint = sequence(call("Nothing", f.descriptor("Int32", optional=True)), number("Int32", 0))
        def present(items):
            points = call("Collect", call("Take", call("FlatMap", items, bound), number("Uint64", 10001)))
            return call("IfStrict", call(">", call("Length", points), cap),
                        call("AsRange", sequence(endpoint, endpoint)), call("RangeUnion", points))
        points = call("IfPresent", data, handler(present, "collection"), call("RangeEmpty", desc))
        root = call("RangeFinalize", call("RangeMultiply", cap, call("RangeUnion", points)))
        next(role for role in read["expressions"] if role["role"] == "ranges")["root"] = root
        reader = Lowerer(NativeArchive(f.raw))
        scan = {"columns": [{"source": "k", "output": "key"}]}
        result = storage_range(reader, read, scan, table).predicate
        self.assertEqual(result["lookup"], {"kind": "column", "column": "key"})
        self.assertEqual([entry["value"] for entry in result["items"]], [6, 9])
        composite_table = {**table, "primary_key": ["k", "x", "z"],
                           "columns": [*table["columns"], {"name": "z", "type": "Int64", "nullable": False}]}
        composite = copy.deepcopy(read)
        composite["fields"]["range_key_columns_hex"] = list(map(hx, composite_table["primary_key"]))
        empty32, empty64 = (call("Nothing", f.descriptor(t, optional=True)) for t in ("Int32", "Int64"))
        flag = number("Int32", 0)
        low, high = (sequence(empty32, empty64, flag) for _ in range(2))
        suffix = call("AsRange", sequence(low, high))
        product = call("RangeMultiply", cap, points, suffix)
        composite_root = call("RangeFinalize", call("RangeMultiply", cap, call("RangeUnion", product)))
        next(role for role in composite["expressions"] if role["role"] == "ranges")["root"] = composite_root
        prefix_reader = Lowerer(NativeArchive(f.raw))
        self.assertEqual(storage_range(prefix_reader, composite, scan, composite_table).predicate, result)
        end = prefix_reader.archive.expressions[high]
        for bad in ([empty64, empty32, flag], [empty32, flag], [empty32, empty64, cap]):
            with self.subTest(suffix=bad), self.assertRaises(AdapterError):
                end["children"] = bad
                storage_range(prefix_reader, composite, scan, composite_table)
        end["children"] = [empty32, empty64, flag]
        # A non-point first component crosses the full suffix with its
        # strict lower and inclusive upper endpoint flags intact.
        interval = call("RangeIntersect", call("RangeFor", f.expr("Atom", ">"), f.literal(3), desc),
                        call("RangeFor", f.expr("Atom", "<="), f.literal(9), desc))
        ranged = copy.deepcopy(composite)
        ranged["fields"]["range_point_prefix_len"] = 0
        root = call("RangeFinalize", call("RangeMultiply", cap, call("RangeUnion", call("RangeMultiply", cap, interval, suffix))))
        next(role for role in ranged["expressions"] if role["role"] == "ranges")["root"] = root
        selected = storage_range(Lowerer(NativeArchive(f.raw)), ranged, scan, composite_table).predicate
        self.assertEqual([(t["kind"], t["right"]["value"]) for t in selected["args"]], [("gt", 3), ("lte", 9)])
        optional = next(e for e in f.expressions if e["content_hex"] == hx("OptionalType"))
        optional["type"] = None
        self.assertEqual(storage_range(reader, read, scan, table).predicate, result)
        element = reader.archive.expressions[optional["children"][0]]
        element_type = element["type"]
        element["type"] = None
        with self.assertRaisesRegex(AdapterError, "descriptor"):
            storage_range(reader, read, scan, table)
        element["type"] = element_type
        reader.archive.expressions[nth]["content_hex"] = hx("1")
        with self.assertRaisesRegex(AdapterError, "tuple projection"):
            storage_range(reader, read, scan, table)
        reader.archive.expressions[nth]["content_hex"] = hx("0")
        guard = next(e for e in f.expressions if e["content_hex"] == hx("Take"))
        guard["children"][1] = cap
        with self.assertRaisesRegex(AdapterError, "range limit"):
            storage_range(reader, read, scan, table)

    def test_nullable_unwrap_checks_its_message_and_retains_totality(self):
        for kind in ("Utf8", "Int64", "Uint32", "Decimal(9,3)"):
            f = Fixture(nullable=True)
            f.scope["1"] = kind, True
            f.raw["catalog"]["tables"][0]["columns"][1]["type"] = kind
            f.raw = f.drop_filter()
            f.expressions = f.raw["expressions"]
            f.raw["operators"][1]["type"] = row_type(f.scope)
            result = {**f.scope, "2": (kind, False)}
            msg = f.call("String", [f.expr("Atom", "missing name")], data_type("String"))
            def unwrap(row):
                return f.call("Unwrap", [f.member(row, "1"), msg], data_type(kind))
            definition = f.lambda_(unwrap, data_type(kind))
            f.wrap("Map", result, {"definitions": [{"output": "2", "expression": definition}], "need_to_push": False})
            col = next(n for n in lower(f.raw)["plan"]["nodes"] if n["op"] == "project" and
                       any(c.get("require_total") for c in n["columns"]))["columns"][-1]
            self.assertEqual(col, {"output": "2", "expression": {"kind": "column", "column": "1"},
                                   "error_on_null": True, "require_total": True})
            next(n for n in f.expressions if n["id"] == msg)["type"] = data_type("Utf8")
            with self.assertRaises(AdapterError):
                lower(f.raw)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_computed_unwrap_keeps_the_concat_and_checks_returned_nulls(self):
        f = Fixture(nullable=True)
        f.scope["1"] = "Utf8", True
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Utf8"
        f.raw = f.drop_filter()
        f.expressions = f.raw["expressions"]
        f.raw["operators"][1]["type"] = row_type(f.scope)
        suffix = f.call("Utf8", [f.expr("Atom", "!")], data_type("Utf8"))

        def unwrap(row):
            concat = f.call("Concat", [f.member(row, "1"), suffix], data_type("Utf8", True))
            return f.call("Unwrap", [concat], data_type("Utf8"))

        definition = f.lambda_(unwrap, data_type("Utf8"))
        definitions = [{"output": "2", "expression": definition}]
        node = f.wrap("Map", f.scope | {"2": ("Utf8", False)}, {"definitions": definitions, "need_to_push": False})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("checked")}]
        adapter = Lowerer(f.raw)
        raw = adapter.run()
        nodes = {n["id"]: n for n in raw["plan"]["nodes"]}
        check = nodes[node["id"]]
        self.assertEqual(adapter.stage_expansions[node["id"]], [check["input"]])
        computed = nodes[check["input"]]
        self.assertEqual(computed["input"], node["children"][0])
        self.assertEqual(computed["columns"][-1]["expression"]["name"], "Concat")
        self.assertTrue(computed["columns"][-1]["expression"]["nullable"])
        self.assertEqual(check["columns"][-1], {"output": "2", "expression": {"kind": "column", "column": "2"},
                                                "error_on_null": True, "require_total": True})
        snapshot = parse_snapshot(raw)
        self.assertFalse(snapshot.output_schema()[0].nullable)
        problem = build_transformation_pair_problem(snapshot, snapshot, 2, 5000,
                                                    observation_snapshot=snapshot, explicit_rows=True)
        # A returned check fails identically on the same input. Hiding
        # it again makes execution of that check depend on evaluation time.
        self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "0", "label_hex": hx("key")}]
        hidden = parse_snapshot(lower(f.raw))
        problem = build_transformation_pair_problem(hidden, hidden, 2, 5000,
                                                    observation_snapshot=hidden, explicit_rows=True)
        result = solve(problem, SOLVER, 2, 5000)
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIn("unwrap may receive NULL", result.reason)

    def test_null_safe_comparisons_reject_unmodeled_type_pairs(self):
        from native_adapter.scalars import Scalar

        for name in ("IsDistinctFrom", "IsNotDistinctFrom"):
            for types in (("Double", "Date"), ("Int64", "Utf8"), ("Decimal(9,3)", "Double"), ("Float", "Bool")):
                args = [Scalar({"kind": "column", "column": str(i)}, t, True) for i, t in enumerate(types)]
                with self.assertRaises(AdapterError):
                    DEFAULT_SCALAR_HANDLERS[name](name, args)

    def test_abs_retains_the_exact_decimal_signature(self):
        from native_adapter.scalars import Scalar

        absolute = DEFAULT_SCALAR_HANDLERS["Abs"]
        for dtype in ("Decimal(1,0)", "Decimal(19,19)", "Decimal(34,2)", "Decimal(35,0)", "Int32"):
            for nullable in (False, True):
                source = Scalar({"kind": "column", "column": "v"}, dtype, nullable)
                result = absolute("Abs", [source])
                self.assertEqual(result.signature, source.signature)
                self.assertEqual(result.expression, {
                    "kind": "integer_abs" if dtype == "Int32" else "decimal_abs",
                    "type": dtype, "nullable": nullable, "arg": source.expression,
                })
        for args in ([], [source, source], [Scalar(source.expression, "Decimal(36,2)", True)],
                     [Scalar(source.expression, "Utf8", False)]):
            with self.assertRaises(AdapterError):
                absolute("Abs", args)

    def test_scalar_extrema_match_native_splits_after_common_type_conversion(self):
        from native_adapter.scalars import Scalar
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.ir import Column, SnapshotError

        def column(name, dtype="Int32", nullable=True):
            return Scalar({"kind": "column", "column": name}, dtype, nullable)

        for name, kind in (("Min", "least"), ("Max", "greatest")):
            op = DEFAULT_SCALAR_HANDLERS[name]
            args = [column(c) for c in "abcde"]
            expr = op(name, args).expression
            self.assertEqual(expr["kind"], kind)
            self.assertEqual(expr["left"], op(name, args[:2]).expression)
            self.assertEqual(expr["right"]["left"], args[2].expression)
            self.assertEqual(expr["right"]["right"], op(name, args[3:]).expression)
            columns = {c: Column(c, "Int32", True) for c in "abcde"}
            infer_expression(parse_expression(expr, name), columns, name)
            for change in ({"type": "Int64"}, {"nullable": False}):
                with self.assertRaises(SnapshotError):
                    infer_expression(parse_expression({**expr, **change}, name), columns, name)
            for invalid in ([], args[:1], [args[0], column("b", "Int64")],
                            [args[0], column("b", nullable=False)], [column("a", "Json")] * 2):
                with self.assertRaises(AdapterError):
                    op(name, invalid)

    def test_bit_operations_require_registered_unsigned_overloads(self):
        from native_adapter.scalars import Scalar
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.ir import Column, SnapshotError
        from rbo_verifier.scalar import Encoder, Value
        from rbo_verifier import smt

        def operand(name, kind, nullable):
            return Scalar({"kind": "column", "column": name}, kind, nullable)

        x = operand("x", "Uint16", True)
        narrow = operand("n", "Uint8", False)
        wide = operand("w", "Uint64", False)
        columns = {s.expression["column"]: Column(s.expression["column"], *s.signature) for s in (x, narrow, wide)}
        for name in ("BitOr", "BitXor", "BitAnd", "BitNot", "ShiftLeft", "ShiftRight", "RotLeft", "RotRight"):
            binary_mask = name in ("BitOr", "BitXor", "BitAnd")
            other = wide if binary_mask else narrow
            args = [x] if name == "BitNot" else [x, other]
            lowered = DEFAULT_SCALAR_HANDLERS[name](name, args)
            self.assertEqual(lowered.signature, ("Uint64" if binary_mask else "Uint16", True))
            expr = parse_expression(lowered.expression, name)
            infer_expression(expr, columns, name)
            for missing in (smt.FALSE, smt.TRUE):
                row = {key: Value(c.type, missing if key == "x" else smt.FALSE, smt.ONE) for key, c in columns.items()}
                self.assertEqual(Encoder(smt.Script()).evaluate(expr, row).is_null, missing)
            for change in ({"type": "Uint8"}, {"nullable": False}):
                with self.assertRaises(SnapshotError):
                    infer_expression(parse_expression({**lowered.expression, **change}, name), columns, name)
            with self.assertRaises(AdapterError):
                DEFAULT_SCALAR_HANDLERS[name](name, [operand("x", "Int16", True), *args[1:]])
            if name.startswith(("Shift", "Rot")):
                for bad in (wide, operand("n", "Uint8", True)):
                    with self.assertRaises(AdapterError):
                        DEFAULT_SCALAR_HANDLERS[name](name, [x, bad])

    def test_signed_shift_input_conversion_differs_from_checked_cast(self):
        from native_adapter.scalars import Scalar, numeric_cast
        from rbo_verifier import smt
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.ir import Column
        from rbo_verifier.scalar import Encoder, Value

        for width in (8, 16, 32, 64):
            src = Scalar({"kind": "column", "column": "x"}, f"Int{width}", True)
            row = {"x": Value(src.type, smt.FALSE, smt.int_value(-1))}
            for call in ("Convert", "SafeCast"):
                value = numeric_cast(call, src, (f"Uint{width}", True))
                expr = parse_expression(value.expression, call)
                infer_expression(expr, {"x": Column("x", *src.signature)}, call)
                payload = Encoder(smt.Script()).evaluate(expr, row)
                self.assertEqual(payload.is_null, smt.bool_value(call == "SafeCast"))
                if call == "Convert":
                    self.assertEqual(payload.value, smt.int_value((1 << width) - 1))

    def test_integer_text_cast_signatures_are_checked_again_in_the_ir(self):
        from native_adapter.scalars import Scalar, numeric_cast
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.ir import Column, SnapshotError

        for nullable in (False, True):
            for kind in ("String", "Utf8"):
                for src, dst in (("Uint64", kind), (kind, "Int8")):
                    arg = Scalar({"kind": "column", "column": "x"}, src, nullable)
                    columns = {"x": Column("x", src, nullable)}
                    optional = nullable or src == kind
                    result = numeric_cast("SafeCast", arg, (dst, optional))
                    expr = parse_expression(result.expression, "cast")
                    inferred = infer_expression(expr, columns, "cast")
                    self.assertEqual((inferred.name, inferred.nullable), (dst, optional))
                    for changes in ({"type": "Double"}, {"nullable": not optional}, {"args": []}):
                        with self.assertRaises(SnapshotError):
                            infer_expression(parse_expression({**result.expression, **changes}, "cast"), columns, "cast")
                    with self.assertRaises(AdapterError):
                        numeric_cast("SafeCast", arg, (dst, not optional))
                    with self.assertRaises(AdapterError):
                        numeric_cast("Convert", arg, (dst, optional))
                    if dst == "String":
                        self.assertEqual(numeric_cast("ToString", arg, (dst, optional)), result)

    def test_native_sign_operations_preserve_width_and_decimal_special_values(self):
        from native_adapter.scalars import Scalar
        from rbo_verifier import decimal, smt
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.ir import Column
        from rbo_verifier.scalar import Encoder, Value

        kind = "Decimal(12,2)"
        cases = [(kind, x, -x) for x in (123, -decimal.INF, decimal.INF)]
        cases.append((kind, decimal.NAN, decimal.NAN))
        for width in (8, 16, 32, 64):
            low, high = -(1 << (width - 1)), (1 << width) - 1
            cases.extend([(f"Int{width}", low, low), (f"Uint{width}", high, 1)])
        for dtype, operand, expected in cases:
            src = Scalar({"kind": "column", "column": "x"}, dtype, True)
            self.assertEqual(DEFAULT_SCALAR_HANDLERS["Plus"]("Plus", [src]), src)
            minus = DEFAULT_SCALAR_HANDLERS["Minus"]("Minus", [src])
            self.assertEqual(minus.signature, src.signature)
            expr = parse_expression(minus.expression, "minus")
            infer_expression(expr, {"x": Column("x", dtype, True)}, "minus")
            for missing in (smt.FALSE, smt.TRUE):
                row = {"x": Value(dtype, missing, smt.int_value(operand))}
                value = Encoder(smt.Script()).evaluate(expr, row)
                self.assertEqual(value.is_null, missing)
                if missing == smt.FALSE:
                    self.assertEqual(value.value, smt.int_value(expected))

    def test_nullable_xor_truth_table(self):
        from native_adapter.scalars import Scalar
        from rbo_verifier import smt
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.scalar import Encoder, Value

        for left in (None, False, True):
            for right in (None, False, True):
                inputs = {"x": left, "y": right}
                args = [Scalar({"kind": "column", "column": key}, "Bool", v is None) for key, v in inputs.items()]
                xor = DEFAULT_SCALAR_HANDLERS["Xor"]("Xor", args)
                self.assertEqual(xor.signature, ("Bool", None in inputs.values()))
                row = {key: Value("Bool", smt.bool_value(v is None), smt.bool_value(bool(v))) for key, v in inputs.items()}
                value = Encoder(smt.Script()).evaluate(parse_expression(xor.expression, "xor"), row)
                self.assertEqual(value.is_null, smt.bool_value(xor.nullable))
                if not xor.nullable:
                    self.assertEqual(value.value, smt.bool_value(left != right))

    def test_flat_xor_preserves_nulls_and_parity(self):
        from native_adapter.scalars import Scalar
        from rbo_verifier import smt
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.scalar import Encoder

        yes = Scalar({"kind": "literal", "type": "Bool", "value": True}, "Bool", False)
        missing = Scalar({"kind": "null", "type": "Bool"}, "Bool", True)
        xor = DEFAULT_SCALAR_HANDLERS["Xor"]
        for n in (1, 3, 5, 64):
            for term in (yes, missing):
                args = [yes] * n
                args[n // 2] = term
                result = xor("Xor", args)
                value = Encoder(smt.Script()).evaluate(parse_expression(result.expression, "xor"), {})
                self.assertEqual(value.is_null, smt.bool_value(term.nullable))
                if not term.nullable:
                    self.assertEqual(value.value, smt.bool_value(bool(n % 2)))
        for args in ([], [yes] * 65, [yes, Scalar({}, "Int64", False), yes]):
            with self.assertRaisesRegex(AdapterError, "Xor"):
                xor("Xor", args)

    def test_registered_integer_arithmetic_slots_and_wrap(self):
        from rbo_verifier import smt
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.ir import Column
        from rbo_verifier.scalar import Encoder, Value
        from native_adapter.scalars import Scalar

        # Native overload order, low to high. Signed wins ties of equal width.
        types = ("Uint8", "Int8", "Uint16", "Int16", "Uint32", "Int32", "Uint64", "Int64")
        for i, left in enumerate(types):
            for j, right in enumerate(types):
                result = types[max(i, j)]
                args = [Scalar({"kind": "column", "column": k}, t, True) for k, t in (("x", left), ("y", right))]
                columns = {"x": Column("x", left, True), "y": Column("y", right, True)}
                for op in ("+", "-", "*", "/", "%"):
                    value = DEFAULT_SCALAR_HANDLERS[op](op, args)
                    self.assertEqual(value.signature, (result, True), (op, left, right))
                    infer_expression(parse_expression(value.expression, "expr"), columns, "expr")

        for left, x, right, y, op, expected in (
            ("Uint8", 249, "Int8", 3, "%", -1),
            ("Uint8", 128, "Int8", -1, "%", None),
            ("Int8", -128, "Uint8", 255, "/", None),
            ("Int8", -2, "Uint16", 7, "%", 65534 % 7),
            ("Int8", 7, "Uint8", 254, "/", -3),
            ("Int8", -2, "Uint16", 7, "/", 65534 // 7),
            ("Uint64", 2**64 - 1, "Int64", -3, "*", 3),
        ):
            args = [Scalar({"kind": "column", "column": k}, t, False) for k, t in (("x", left), ("y", right))]
            expr = parse_expression(DEFAULT_SCALAR_HANDLERS[op](op, args).expression, "expr")
            value = Encoder(smt.Script()).evaluate(expr, {
                "x": Value(left, smt.FALSE, smt.int_value(x)), "y": Value(right, smt.FALSE, smt.int_value(y))})
            self.assertEqual(value.is_null, smt.bool_value(expected is None))
            self.assertEqual(value.value, smt.int_value(expected or 0))
        for dtype in ("Decimal(12,2)", "Bool"):
            operand = Scalar({"kind": "column", "column": "a"}, dtype, False)
            with self.assertRaisesRegex(AdapterError, "unsupported arithmetic operand type"):
                DEFAULT_SCALAR_HANDLERS["%"]("%", [operand, operand])

    def test_native_remainder_uses_the_captured_overload(self):
        from native_adapter.scalars import Scalar

        def call(name, left, right):
            operands = [Scalar({"kind": "column", "column": k}, t, nullable)
                        for k, t, nullable in (("x", left, True), ("y", right, False))]
            return DEFAULT_SCALAR_HANDLERS[name](name, operands)

        for other in ("Decimal(12,2)", "Int32", "Uint64"):
            result = call("DecimalMod", "Decimal(12,2)", other)
            self.assertEqual(result.signature, ("Decimal(12,2)", True))
            self.assertEqual(result.expression["kind"], "rem")
        for other in ("Decimal(7,2)", "Double"):
            with self.assertRaisesRegex(AdapterError, "invalid Decimal arithmetic"):
                call("DecimalMod", "Decimal(12,2)", other)
        result = call("%", "Int64", "Double")
        self.assertEqual(result.signature, ("Double", True))
        self.assertEqual(result.expression["left"]["kind"], "cast_double")

    def test_closed_scalar_arithmetic_keeps_date_domain_and_binary64_rounding(self):
        from native_adapter.scalars import Scalar, DEFAULT_SCALAR_HANDLERS, _normal_double_quotient
        from rbo_verifier.types import MAX_DATE, MICROS_PER_UNIT
        def literal(name, value):
            return Scalar({"kind": "literal", "type": name, "value": value}, name, False)
        day = literal("Date", MAX_DATE - 1)
        interval = literal("Interval", MICROS_PER_UNIT["Date"])
        self.assertEqual(DEFAULT_SCALAR_HANDLERS["+"]("+", [day, interval]).expression, {"kind": "null", "type": "Date"})
        self.assertEqual(DEFAULT_SCALAR_HANDLERS["-"]("-", [day, interval]).guaranteed_value["value"], MAX_DATE - 2)
        self.assertEqual(DEFAULT_SCALAR_HANDLERS["+"]("+", [day, literal("Interval", 1)]).expression["kind"], "add")
        for a, b, expected in (("4000000000000000", "4008000000000000", "3fe5555555555555"),
                               ("c008000000000000", "4000000000000000", "bff8000000000000"),
                               ("0000000000000001", "4000000000000000", None),
                               ("3ff0000000000000", "0000000000000000", None),
                               ("7fefffffffffffff", "0010000000000000", None)):
            output = _normal_double_quotient({"bits": a}, {"bits": b})
            self.assertEqual(output, {"bits": expected} if expected else None)

    def test_storage_date_preserves_nullable_parse_and_scope(self):
        from native_adapter.storage import storage_predicate
        col = {"kind": "column", "column": "day"}
        body = {"kind": "opaque", "fingerprint": "yql-string-date-safe-cast-v1", "type": "Date",
                "nullable": True, "args": [{"kind": "bound", "depth": 0}]}
        guarded = {"kind": "if_present", "optional": col, "present": body, "missing": {"kind": "null", "type": "Date"},
                   "type": "Date", "nullable": True}
        expected = {"kind": "text_call", "name": "ParseDate", "args": [col], "type": "Date", "nullable": True}
        for call in (body, {**expected, "args": body["args"]}):
            guarded["present"] = call
            self.assertEqual(storage_predicate(guarded, {"day": ("Utf8", True)}), expected)
            self.assertEqual(storage_predicate({**call, "args": [col]}, {"day": ("String", False)}), expected)
            for changed in (
                {**guarded, "missing": {"kind": "literal", "type": "Date", "value": 0}},
                {**guarded, "present": {**call, "args": [{"kind": "bound", "depth": 1}]}},
            ):
                self.assertEqual(storage_predicate(changed, {"day": ("Utf8", True)}), changed)

    def test_native_final_capture_requires_complete_result_mapping(self):
        from native_adapter.endpoints import load_capture
        from rbo_verifier.ir import SnapshotError
        with tempfile.TemporaryDirectory() as directory:
            report = Path(directory) / "attempt.json"
            boundaries = []
            for side, role in enumerate(("Initial", "Final")):
                for root in range(2):
                    boundaries.append({"boundary": role, "root_ordinal": root, "result_ordinal": 1 - root,
                                       "root_count": 2, "result_count": 2, "native_structure_error": "",
                                       "native_structure": f"native-structure-{side * 2 + root}.json"})
            record = {"requested_boundary": "Final", "preparation_succeeded": True, "boundaries": boundaries}
            def read(rows):
                report.write_text(json.dumps({**record, "boundaries": rows}))
                return load_capture(report, lambda path: (path.name, path.stem))
            pairs, hashes = read(list(reversed(boundaries)))
            self.assertEqual(pairs, (("native-structure-1.json", "native-structure-3.json"),
                                     ("native-structure-0.json", "native-structure-2.json")))
            self.assertEqual(hashes["native_capture_sha256"], hashlib.sha256(report.read_bytes()).hexdigest())
            self.assertEqual(len(hashes["native_structure_sha256"]), 2)
            for change in ({"root_ordinal": True}, {"result_ordinal": 0}, {"root_count": 3},
                           {"native_structure": "../native-structure-0.json"}, {"native_structure_error": "missing"}):
                with self.subTest(change=change), self.assertRaises(SnapshotError):
                    read([{**boundaries[0], **change}, *boundaries[1:]])
            with self.assertRaisesRegex(SnapshotError, "root/result mapping"):
                read([*boundaries[:2], {**boundaries[2], "root_ordinal": 1}, {**boundaries[3], "root_ordinal": 0}])
            with self.assertRaises(SnapshotError):
                read(boundaries[:-1])

    def test_storage_like_checks_pattern_identity_and_null_handling(self):
        from native_adapter.storage import storage_predicate
        col = {"kind": "column", "column": "x"}
        identity = "format:34:yql-re2-pattern-from-like-match-v1;pattern:4:a%b_;escape:4:none;case_sensitive:4:true;"
        body = {"kind": "opaque", "fingerprint": identity, "type": "Bool", "nullable": False,
                "args": [{"kind": "bound", "depth": 0}]}
        guarded = {"kind": "if_present", "optional": col, "present": body, "type": "Bool", "nullable": False,
                   "missing": {"kind": "literal", "type": "Bool", "value": False}}
        columns = {"x": ("Utf8", True)}
        result = storage_predicate(guarded, columns)
        self.assertEqual(result["name"], "Like")
        self.assertEqual(result["args"][0], {"kind": "utf8_bytes", "arg": col, "nullable": True, "type": "String"})
        self.assertEqual(result["args"][1]["value"], "a%b_")
        for changed in (identity.replace("pattern:4:", "pattern:3:"), identity.replace("4:true", "5:false")):
            other = {**guarded, "present": {**body, "fingerprint": changed}}
            self.assertEqual(storage_predicate(other, columns), other)
        other = {**guarded, "missing": {"kind": "literal", "type": "Bool", "value": True}}
        self.assertEqual(storage_predicate(other, columns), other)

    def test_static_dictionary_membership_validates_selectors_and_settings(self):
        f = Fixture()
        annotation = data_type()
        desc = f.call("DataType", [f.expr("Atom", "Int32")], {"kind": 9, "text": "Type<Int32>", "flags": 0})
        list_desc = f.call("ListType", [desc], {"kind": 9, "text": "Type<List<Int32>>", "flags": 0})
        literals = f.call("List", [list_desc, f.literal(1), f.literal(1)],
                          {"kind": 5, "text": "List<Int32>", "flags": 0, "item": annotation})
        def selector(void):
            arg = f.expr("Argument", "item", annotation=annotation)
            body = f.call("Void", [], data_type("Void")) if void else arg
            return f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), body],
                          annotation=data_type("Void") if void else annotation)
        key = selector(False)
        settings = f.expr("List", children=[f.expr("Atom", "One"), f.expr("Atom", "Auto")])
        dictionary = f.call("ToDict", [literals, key, selector(True), settings], {"kind": 10, "text": "Set<Int32>", "flags": 0})
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(
            lambda row: f.call("Contains", [dictionary, f.member(row, "0")], data_type("Bool")), data_type("Bool"))
        self.assertEqual(next(n for n in lower(f.raw)["plan"]["nodes"] if n["op"] == "filter")["predicate"]["kind"], "in")
        by_id = {n["id"]: n for n in f.expressions}
        by_id[settings]["children"].reverse()
        with self.assertRaisesRegex(AdapterError, "dictionary settings"):
            lower(f.raw)
        by_id[settings]["children"].reverse()
        by_id[key]["children"][1] = f.literal(2)
        with self.assertRaisesRegex(AdapterError, "key selector"):
            lower(f.raw)

    def test_endpoint_command_requires_native_snapshot_pair(self):
        with redirect_stderr(io.StringIO()) as output:
            self.assertEqual(main(["verify-endpoint", "--bundle", "manifest.json"]), 2)
        self.assertEqual(json.loads(output.getvalue())["status"], "INVALID_ARGUMENT")

    def test_capture_bound_sweep_reuses_only_universal_proofs(self):
        from rbo_verifier import cli, driver
        hashes = {"native_capture_sha256": "capture", "native_structure_sha256": [{"before": "a", "after": "b"}]}
        loader = mock.Mock(return_value=(((object(), object()),), hashes))
        problem = mock.Mock(observation_kind=None, method=None, proof_method=None, solver_row_bound=None,
                            soundness_exclusions=(), evidence=None)
        def build(before, after, bound, timeout, **kwargs):
            if bound == 5:
                raise VerificationError("model too large")
            return problem
        def check(problem, solver, bound, timeout):
            status = {4: "COUNTEREXAMPLE", 3: "UNKNOWN", 2: "VERIFIED_BOUNDED"}[bound]
            result = mock.Mock(status=status)
            result.to_json.return_value = {"status": status, "row_bound": bound, "task_bound": 2}
            return result
        with (mock.patch.object(driver, "build_problem", side_effect=build) as builder,
              mock.patch.object(driver, "solve", side_effect=check),
              redirect_stdout(io.StringIO()) as output):
            rc = cli.main(["--capture", "attempt.json", "--solver", "z3", "--row-bounds", "0", "4", "3", "2", "5", "2"],
                          native_loader=object(), native_capture_loader=loader)
        self.assertEqual(rc, 2)
        loader.assert_called_once_with(Path("attempt.json"))
        self.assertEqual([call.args[2] for call in builder.call_args_list], [5, 4, 3, 2])
        rows = json.loads(output.getvalue())["results"]
        self.assertEqual([v["row_bound"] for v in rows], [0, 4, 3, 2, 5])
        self.assertEqual([v["status"] for v in rows], ["VERIFIED_BOUNDED", "COUNTEREXAMPLE", "UNKNOWN", "VERIFIED_BOUNDED", "UNSUPPORTED"])
        self.assertEqual(rows[0]["implied_by_row_bound"], 2)
        self.assertEqual(rows[0]["native_capture_sha256"], "capture")
        self.assertTrue(all("implied_by_row_bound" not in v for v in rows[1:]))

    def test_pair_memory_exhaustion_preserves_bound_and_digests_without_claiming_a_proof(self):
        from rbo_verifier import cli, driver
        args = ["before", "after", "--observation", "anchor", "--diagnostic-transformation-pair",
                "--solver", "z3", "--rows", "10", "--construction-timeout-ms", "60000"]
        snapshot = parse_snapshot(lower(Fixture().raw))
        loader = mock.Mock(side_effect=lambda path: (snapshot, str(path)))
        from rbo_verifier.methods import Method
        problem = mock.Mock(observation_kind="bag", method=Method.SINGLE_ROW_BAG, evidence=None,
                            proof_method="single_row_bag_smt", solver_row_bound=1)
        for stage in ("build", "solve"):
            with (self.subTest(stage=stage),
                  mock.patch.object(driver, "build_transformation_pair_problem", return_value=problem,
                                    side_effect=MemoryError if stage == "build" else None),
                  mock.patch.object(driver, "solve", side_effect=MemoryError),
                  redirect_stdout(io.StringIO()) as output):
                rc = cli.main(args, native_loader=loader)
                self.assertEqual(rc, 2)
                verdict = json.loads(output.getvalue())
                self.assertEqual(verdict["status"], "UNKNOWN")
                self.assertEqual(verdict["phase"], "memory")
                self.assertIn("memory", verdict["reason"])
                self.assertEqual((verdict["row_bound"], verdict["task_bound"]), (10, 2))
                self.assertEqual(verdict["native_structure_sha256"],
                                 {"before": "before", "after": "after", "observation": "anchor"})
                for key in ("construction_timeout_ms", "proof_method", "solver_row_bound", "witness"):
                    self.assertNotIn(key, verdict)

    def test_pair_bound_sweep_pins_plans_observation_and_domain(self):
        from rbo_verifier import cli, driver
        from rbo_verifier.deadline import ConstructionTimeout
        args = ["before", "after", "--observation", "anchor", "--diagnostic-transformation-pair",
                "--solver", "z3", "--row-bounds", "0", "100", "4", "1", "4"]
        snapshot = parse_snapshot(lower(Fixture().raw))
        loader = mock.Mock(side_effect=lambda path: (snapshot, str(path)))
        anchor = mock.Mock(return_value=(object(), "original"))
        prover = mock.Mock(return_value=None)
        problem = mock.Mock(observation_kind="bag", method=None, proof_method=None, solver_row_bound=None, evidence=None)
        def build(before, after, bound, timeout, **kwargs):
            self.assertIsNone(kwargs["native_context_prover"]())
            if bound == 100:
                raise VerificationError("model too large")
            return problem
        def solve_bound(problem, solver, bound, timeout):
            status = "COUNTEREXAMPLE" if bound == 4 else "VERIFIED_BOUNDED"
            result = mock.Mock(status=status)
            result.to_json.return_value = {"status": status, "row_bound": bound, "task_bound": 2}
            if bound == 4:
                result.to_json.return_value["witness"] = {"T": [{"k": 3}]}
            return result
        with (mock.patch.object(driver, "build_transformation_pair_problem", side_effect=build) as builder,
              mock.patch.object(driver, "solve", side_effect=solve_bound), redirect_stdout(io.StringIO()) as output):
            rc = cli.main(args, native_loader=loader, native_observation_loader=anchor, native_context_prover=prover)
        self.assertEqual(rc, 1)
        self.assertEqual(loader.call_count, 2)
        anchor.assert_called_once_with(Path("anchor"))
        hashes = {"before": "before", "after": "after", "observation": "original"}
        prover.assert_called_once_with(Path("before"), Path("after"), hashes)
        self.assertEqual([call.args[2] for call in builder.call_args_list], [100, 4, 1])
        zero, large, four, one = json.loads(output.getvalue())["results"]
        self.assertTrue(all(r["native_structure_sha256"] == hashes for r in (zero, large, four, one)))
        self.assertEqual((zero["implied_by_row_bound"], large["witness_row_bound"]), (1, 4))
        self.assertEqual(large["witness"], four["witness"])

        # A deadline before the anchor was loaded leaves no admitted pair for
        # that attempt. Never apply a later witness to it.
        anchor.side_effect = [ConstructionTimeout("loading expired"), (object(), "original")]
        with (mock.patch.object(driver, "build_transformation_pair_problem", side_effect=build),
              mock.patch.object(driver, "solve", side_effect=solve_bound), redirect_stdout(io.StringIO()) as output):
            rc = cli.main(args, native_loader=loader, native_observation_loader=anchor, native_context_prover=prover)
        self.assertEqual(rc, 2)
        large = json.loads(output.getvalue())["results"][1]
        self.assertEqual(large["status"], "UNKNOWN")
        self.assertNotIn("witness_row_bound", large)

    def test_in_result_type_agrees_with_the_registry_and_legacy_consumer(self):
        f = Fixture(nullable=True)
        scan = copy.deepcopy(f.raw["operators"][2])
        scan["id"] = "sub"
        f.raw["operators"].append(scan)
        entry = {"binding": "2", "root": "sub", "kind": 1, "tuple": ["1"], "dependencies": [], "result": "1"}
        f.raw["subplans"] = [entry]
        f.scope["2"] = ("Bool", True)
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(lambda row: f.member(row, "2"), data_type("Bool", True))
        for declared in (False, True):
            if declared:
                entry["optional_result"] = True
            self.assertTrue(parse_snapshot(lower(f.raw)).plan.subplans[0].nullable)
        entry["optional_result"] = False
        with self.assertRaisesRegex(AdapterError, "binding annotation differs"):
            lower(f.raw)

    def test_nested_xor_keeps_linear_operand_count(self):
        fixture = Fixture()
        def chain(arg):
            term = fixture.call(">", [fixture.member(arg, "0"), fixture.literal(0)], data_type("Bool"))
            for _ in range(24):
                literal = fixture.call("Bool", [fixture.expr("Atom", "true")], data_type("Bool"))
                term = fixture.call("Xor", [term, literal], data_type("Bool"))
            return term
        fixture.raw["operators"][1]["expressions"][0]["root"] = fixture.lambda_(chain, data_type("Bool"))
        predicate = lower(fixture.raw)["plan"]["nodes"][1]["predicate"]
        self.assertEqual(json.dumps(predicate).count('"literal"'), 25)

    def test_size_counts_utf8_bytes_and_preserves_input_nullability(self):
        from native_adapter.scalars import Scalar

        size = DEFAULT_SCALAR_HANDLERS["Size"]
        literal = Scalar({"kind": "literal", "type": "Utf8", "value": "é"}, "Utf8", False)
        self.assertEqual(size("Size", [literal]).expression, {"kind": "literal", "type": "Uint32", "value": 2})
        optional = Scalar({"kind": "column", "column": "x"}, "String", True)
        self.assertEqual(size("Size", [optional]).signature, ("Uint32", True))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_optional_output_diagnostic_keeps_schema_failure_and_checks_rows(self):
        initial = Fixture()
        expr = initial.lambda_(
            lambda row: initial.call("Just", [initial.member(row, "1")], data_type(nullable=True)),
            data_type(nullable=True))
        initial.wrap("Map", initial.scope | {"2": ("Int32", True)},
                     {"need_to_push": False, "definitions": [{"output": "2", "expression": expr}]})
        initial.raw["operators"][0]["fields"]["columns"][1]["id"] = "2"
        same = Fixture()
        renamed = copy.deepcopy(same.raw)
        renamed["operators"][0]["fields"]["columns"][1]["label_hex"] = hx("renamed")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name, plan in (("original", initial.raw), ("narrow", same.raw),
                               ("broken", same.drop_filter()), ("renamed", renamed)):
                (root / name).write_text(json.dumps(plan))

            def compare(before, after, anchor="original", code=1):
                with redirect_stdout(io.StringIO()) as out, redirect_stderr(out):
                    rc = main(["verify", str(root / before), str(root / after), "--observation", str(root / anchor),
                               "--solver", SOLVER, "--rows", "2"])
                self.assertEqual(rc, code, out.getvalue())
                result = json.loads(out.getvalue())
                self.assertEqual(result["status"], "SCHEMA_MISMATCH" if code == 1 else "UNSUPPORTED")
                self.assertNotIn("proof_method", result)
                self.assertNotIn("witness", result)
                return result.get("after_optional_lift")

            lifted = compare("original", "narrow")
            self.assertEqual(lifted["status"], "VERIFIED_BOUNDED")
            self.assertEqual(lifted["lifted_columns"], {"before": [], "after": ["result[1]:value"]})
            self.assertEqual(lifted["row_bound"], 2)
            self.assertTrue(lifted["proof_method"])
            changed = compare("original", "broken")
            self.assertEqual(changed["status"], "COUNTEREXAMPLE")
            self.assertTrue(changed["witness"]["T"])
            prior = compare("narrow", "narrow", code=2)
            self.assertEqual(prior["status"], "VERIFIED_BOUNDED")
            self.assertEqual(prior["lifted_columns"]["before"], ["result[1]:value"])
            self.assertIsNone(compare("original", "renamed"))
            self.assertIsNone(compare("narrow", "original", anchor="narrow"))

    def test_outer_join_must_widen_nullability_on_the_missing_side(self):
        fixture = Fixture()
        right = copy.deepcopy(fixture.raw["operators"][2])
        right["id"] = "right"
        right["type"] = row_type({"2": ("Int32", False)})
        right["fields"]["columns"] = [{"id": "2", "column_hex": hx("k")}]
        fixture.raw["registry"][2]["column_hex"] = hx("k")
        fixture.raw["operators"].append(right)
        join = fixture.wrap("Join", {**fixture.scope, "2": ("Int32", True)},
                            {"keys": [{"left": "1", "right": "2", "equal_nulls": False}], "predicates": [],
                             "join_kind": "Left", "preserve_input_order": False}, extra_inputs=["right"])
        lower(fixture.raw)
        join["type"] = row_type({**fixture.scope, "2": ("Int32", False)})
        with self.assertRaisesRegex(AdapterError, "differs from semantic operator output"):
            lower(fixture.raw)

    def test_duplicate_group_keys_require_identical_live_fields(self):
        f = Fixture(nullable=True)
        group = f.wrap("Aggregate", f.scope, {"keys": ["0", "1", "1"], "traits": [], "phase": "Undefined",
                                              "pushed_to_olap": False, "distinct_all": False})
        items = group["type"]["item"]["items"]
        items.append(copy.deepcopy(items[-1]))
        nodes = lower(f.raw)["plan"]["nodes"]
        self.assertEqual(next(n for n in nodes if n["op"] == "aggregate")["keys"], ["0", "1"])
        group["fields"]["keys"].pop()
        with self.assertRaisesRegex(AdapterError, "duplicate columns"):
            lower(f.raw)
        group["fields"]["keys"].append("1")
        items[-1]["type"] = data_type()
        with self.assertRaisesRegex(AdapterError, "duplicate columns"):
            lower(f.raw)

    def test_split_group_keeps_both_aliases_and_the_exact_shuffle(self):
        f = Fixture(nullable=True)
        f.raw = f.drop_filter()
        root, read = f.raw["operators"]
        read["fields"]["storage_type"] = 2
        scan = lower(f.raw)["plan"]["nodes"][0]
        root["fields"]["columns"][0]["id"] = "1"
        groups = []
        for phase in ("Intermediate", "Final"):
            fields = {"keys": ["1", "1"], "traits": [], "phase": phase,
                      "pushed_to_olap": False, "distinct_all": False}
            group = f.wrap("Aggregate", {"1": f.scope["1"]}, fields)
            items = group["type"]["item"]["items"]
            items.append(copy.deepcopy(items[0]))
            groups.append(group)
        partial, final = groups
        read["stage_id"] = partial["stage_id"] = 0
        final["stage_id"] = 1
        f.raw.update(stage_graph_present=True, logical_complete=False)
        f.raw["stage_graph"].update(stage_ids=[0, 1], connections=[{
            "from": 0, "to": 1, "output_index": 0, "kind": "HashShuffle", "hash_function": 2,
            "keys": ["1"], "used_ids": ["1"], "use_spilling": False}])
        for node in f.raw["operators"]:
            node.update(complete=False, physical_properties_present=node is not root)
        stages = [
            {"id": "s0", "inputs": [], "nodes": [read["id"], partial["id"]], "source_storage": "column",
             "outputs": [{"index": 0, "node": partial["id"]}]},
            {"id": "s1", "inputs": [partial["id"]], "nodes": [final["id"], root["id"]], "source_storage": None,
             "outputs": [{"index": 0, "node": root["id"]}]}]
        edge = {"id": "e0", "producer": "s0", "consumer": "s1", "producer_output": 0, "consumer_input": 0,
                "occurrence": 0, "kind": "hash_shuffle", "keys": ["1"], "hash_function": "HashV2", "use_spilling": False}
        f.raw["execution"] = {"reads": {read["id"]: scan}, "graph": {
            "assumptions": [], "root_stage": "s1", "stages": stages, "edges": [edge]}}
        snapshot = parse_snapshot(lower(f.raw))
        nodes = snapshot.plan.node_map()
        for group in groups:
            self.assertEqual(nodes[group["id"]].keys, ("1",))
        result = nodes[root["id"]].columns
        self.assertEqual([p.expression.column for p in result], ["1", "1"])
        self.assertNotEqual(result[0].output, result[1].output)
        edge["keys"].append("1")
        with self.assertRaisesRegex(AdapterError, "routing|connections"):
            lower(f.raw)
        edge["keys"].pop()
        items[1]["type"] = data_type("Int32", False)
        with self.assertRaisesRegex(AdapterError, "duplicate columns"):
            lower(f.raw)

    def test_stale_join_field_requires_parent_map_and_consistent_live_fields(self):
        f = Fixture()
        right = copy.deepcopy(f.raw["operators"][2])
        right.update(id="right", type=row_type({"2": ("Int32", False)}))
        right["fields"]["columns"] = [{"id": "2", "column_hex": hx("k")}]
        f.raw["registry"][2]["column_hex"] = hx("k")
        f.raw["operators"].append(right)
        f.raw["registry"].append({"id": "3", "alias_hex": hx("t"), "column_hex": hx("moved")})
        schema = {**f.scope, "2": ("Int32", True), "3": ("Int32", False)}
        join = f.wrap("Join", schema, {"keys": [{"left": "1", "right": "2", "equal_nulls": False}],
                                       "predicates": [], "join_kind": "Left", "preserve_input_order": False},
                      extra_inputs=["right"])
        with self.assertRaisesRegex(AdapterError, "unexplained stale"):
            lower(f.raw)
        f.scope["2"] = schema["2"]
        value = f.lambda_(lambda row: f.literal(1), data_type())
        f.wrap("Map", schema, {"definitions": [{"output": "3", "expression": value}], "need_to_push": False})
        lower(f.raw)
        join["type"] = row_type({**schema, "2": ("Int32", False)})
        with self.assertRaisesRegex(AdapterError, "live fields"):
            lower(f.raw)

    def test_inventory_is_diagnostic_and_preserves_unknown_callable(self):
        fixture = Fixture()
        next(n for n in fixture.expressions if n["kind"] == "Callable" and n["content_hex"] == hx(">"))["content_hex"] = hx("NewApi")
        report = NativeArchive(fixture.raw).inspect()
        self.assertEqual(report["status"], "DIAGNOSTIC_ONLY")
        self.assertEqual(report["callables"]["NewApi"], 1)
        with self.assertRaisesRegex(AdapterError, "unsupported callable"):
            lower(fixture.raw)

    def test_nullable_filter_and_repeated_result_positions(self):
        raw = Fixture(nullable=True).raw
        raw["operators"][0]["fields"]["columns"] += [{"id": "1", "label_hex": hx("value")}]
        snapshot = lower(raw)
        self.assertEqual(snapshot["plan"]["output"], ["result[0]:key", "result[1]:value", "result[2]:value"])
        self.assertEqual([c.nullable for c in parse_snapshot(snapshot).output_schema()], [False, True, True])

    def test_partial_strict_integer_cast_needs_nullable_result(self):
        for nullable in (False, True):
            f = Fixture(nullable)
            arg = f.expr("Argument", "row", annotation=struct_type(f.scope))

            def evaluate(target):
                cast = f.call("StrictCast", [f.member(arg, "1"), f.descriptor(target, nullable)],
                              data_type(target, nullable))
                return Lowerer(f.raw).scalar(cast, arg, f.scope)
            self.assertEqual(evaluate("Int64").signature, ("Int64", nullable))
            for narrow in ("Uint64", "Int16"):
                if nullable:
                    self.assertEqual(evaluate(narrow).expression["kind"], "cast_integral")
                else:
                    with self.assertRaisesRegex(AdapterError, "entire input range"):
                        evaluate(narrow)

    def test_strict_integral_to_decimal_uses_yql_width(self):
        from native_adapter.scalars import Scalar, numeric_cast

        for bits, digits in ((8, 3), (16, 5), (32, 10), (64, 20)):
            for prefix in ("Int", "Uint"):
                for optional in (False, True):
                    key = Scalar({"kind": "column", "column": "k"}, f"{prefix}{bits}", optional)
                    for scale in (0, 2, 35 - digits):
                        target = f"Decimal({digits + scale},{scale})"
                        self.assertEqual(numeric_cast("StrictCast", key, (target, optional)),
                                         numeric_cast("SafeCast", key, (target, optional)))
                        self.assertEqual(numeric_cast("StrictCast", key, (target, True)).signature, (target, True))
                        if optional:
                            with self.assertRaisesRegex(AdapterError, "remove NULL"):
                                numeric_cast("StrictCast", key, (target, False))
                        narrow = f"Decimal({digits + scale - 1},{scale})"
                        if optional:
                            self.assertEqual(numeric_cast("StrictCast", key, (narrow, True)).expression["kind"], "if")
                        else:
                            with self.assertRaisesRegex(AdapterError, "entire input range"):
                                numeric_cast("StrictCast", key, (narrow, False))

    def test_strict_decimal_join_keys_require_exact_widening(self):
        from native_adapter.scalars import Scalar, numeric_cast
        for nullable in (False, True):
            key = Scalar({"kind": "column", "column": "k"}, "Decimal(10,2)", nullable)
            for target in ("Decimal(10,2)", "Decimal(11,3)", "Decimal(35,2)"):
                self.assertEqual(numeric_cast("StrictCast", key, (target, nullable)),
                                 numeric_cast("SafeCast", key, (target, nullable)))
                self.assertEqual(numeric_cast("StrictCast", key, (target, True)).signature, (target, True))
            if nullable:
                with self.assertRaisesRegex(AdapterError, "remove NULL"):
                    numeric_cast("StrictCast", key, ("Decimal(11,3)", False))
            else:
                for invalid in ("Decimal(11,1)", "Decimal(11,4)", "Decimal(9,2)", "Int32"):
                    with self.assertRaisesRegex(AdapterError, "StrictCast"):
                        numeric_cast("StrictCast", key, (invalid, False))

    def test_narrow_decimal_join_key_filters_the_result_of_safe_cast(self):
        from native_adapter.scalars import Scalar, numeric_cast
        from rbo_verifier import decimal, smt
        from rbo_verifier.expression_types import infer_expression
        from rbo_verifier.snapshot_reader import parse_expression
        from rbo_verifier.ir import Column
        from rbo_verifier.scalar import Encoder, Value

        samples = ((-10, -1), (12, None), (15, None), (20, 2), (10**11, None),
                   (decimal.INF, decimal.INF), (-decimal.INF, -decimal.INF), (decimal.NAN, None))
        for nullable in (False, True):
            key = Scalar({"kind": "column", "column": "k"}, "Decimal(12,1)", nullable)
            cast = numeric_cast("StrictCast", key, ("Decimal(10,0)", True))
            expr = parse_expression(cast.expression, "key")
            infer_expression(expr, {"k": Column("k", *key.signature)}, "key")
            cases = (*samples, (None, None)) if nullable else samples
            for raw, expected in cases:
                row = {"k": Value(key.type, smt.bool_value(raw is None), smt.int_value(raw or 0))}
                result = Encoder(smt.Script()).evaluate(expr, row)
                self.assertEqual(result.is_null, smt.bool_value(expected is None), raw)
                if expected is not None:
                    self.assertEqual(result.value, smt.int_value(expected))

    def test_only_a_dead_named_member_and_its_plain_aliases_can_be_erased(self):
        f = Fixture()
        f.raw["registry"].append({"id": "3", "alias_hex": hx("t"), "column_hex": hx("again")})
        old = f.expr("Argument", "old", annotation=struct_type({"t.k": ("Int32", False)}))
        stale = f.lambda_(lambda _: f.call("Member", [old, f.expr("Atom", "t.k")], data_type()), data_type())
        f.scope["2"] = ("Int32", False)
        f.wrap("Map", f.scope, {"need_to_push": False, "definitions": [{"output": "2", "expression": stale}]})
        copy_field = f.lambda_(lambda arg: f.member(arg, "2"), data_type())
        alias = f.wrap("Map", {**f.scope, "3": ("Int32", False)},
                       {"need_to_push": False, "definitions": [{"output": "3", "expression": copy_field}]})
        with self.assertRaisesRegex(AdapterError, "discarded by an explicit aggregate"):
            lower(f.raw)
        fields = {"distinct_all": False, "keys": ["0"], "phase": "Undefined", "pushed_to_olap": False, "traits": []}
        f.wrap("Aggregate", {"0": ("Int32", False)}, fields)
        f.raw["operators"][0]["fields"]["columns"].pop()
        mapped = [n for n in lower(f.raw)["plan"]["nodes"] if n["op"] == "project" and n["id"] == alias["id"]]
        self.assertEqual([c["output"] for c in mapped[0]["columns"]], ["0", "1"])
        for name in ("2", "3"):
            fields["keys"] = [name]
            with self.assertRaisesRegex(AdapterError, "discarded by an explicit aggregate"):
                lower(f.raw)
        fields["keys"] = ["0"]
        fields["traits"] = [{"input": "3", "output": "1", "function": "max", "distinct": False, "unwrap": False}]
        with self.assertRaisesRegex(AdapterError, "discarded by an explicit aggregate"):
            lower(f.raw)
        fields["traits"] = []
        alias["fields"]["definitions"][0]["expression"] = f.lambda_(
            lambda arg: f.call("+", [f.member(arg, "2"), f.literal(1)], data_type()), data_type())
        with self.assertRaisesRegex(AdapterError, "referenced input"):
            lower(f.raw)

    def test_map_appends_without_losing_input_columns(self):
        fixture = Fixture()
        expression = fixture.lambda_(lambda arg: fixture.member(arg, "1"), result_type=data_type())
        map_node = Fixture.op("o3", "Map", ["o1"], row_type({**fixture.scope, "2": ("Int32", False)}),
                              {"definitions": [{"output": "2", "expression": expression}], "need_to_push": False}, [])
        fixture.raw["operators"].append(map_node)
        fixture.raw["operators"][0]["children"] = ["o3"]
        fixture.raw["operators"][0]["fields"]["columns"].append({"id": "2", "label_hex": hx("copy")})
        snapshot = lower(fixture.raw)
        mapped = next(node for node in snapshot["plan"]["nodes"] if node["id"] == "o3")
        self.assertEqual([c["output"] for c in mapped["columns"]], ["0", "1", "2"])

    def test_python_only_handler_addition_reuses_identical_archive_bytes(self):
        fixture = Fixture()
        predicate = fixture.lambda_(lambda arg: fixture.call("Xor", [
            fixture.call(">", [fixture.member(arg, "1"), fixture.literal(10)], data_type("Bool")),
            fixture.call(">", [fixture.member(arg, "0"), fixture.literal(10)], data_type("Bool")),
        ], data_type("Bool")), result_type=data_type("Bool"))
        fixture.raw["operators"][1]["expressions"][0]["root"] = predicate
        captured = json.dumps(fixture.raw, sort_keys=True)
        old_handlers = {key: value for key, value in DEFAULT_SCALAR_HANDLERS.items() if key != "Xor"}
        with self.assertRaisesRegex(AdapterError, "unsupported callable 'Xor'"):
            lower(fixture.raw, scalar_handlers=old_handlers)
        lowered = lower(fixture.raw)
        self.assertEqual(next(n for n in lowered["plan"]["nodes"] if n["id"] == "o1")["predicate"]["kind"], "not")
        self.assertEqual(json.dumps(fixture.raw, sort_keys=True), captured)

    def test_cycle_dangling_duplicate_and_unknown_fields_rejected(self):
        mutations = [
            lambda raw: raw.update(unknown="ignored"),
            lambda raw: raw["operators"][1]["children"].append("missing"),
            lambda raw: raw["operators"][1]["children"].__setitem__(0, "o0"),
            lambda raw: raw["operators"].append(copy.deepcopy(raw["operators"][0])),
            lambda raw: raw["expressions"][-1]["children"].append(raw["expressions"][-1]["id"]),
            lambda raw: raw["expressions"][-1].update(has_result=True, result=raw["expressions"][-1]["id"]),
            lambda raw: raw["expressions"][-1].update(unknown=1),
            lambda raw: raw["expressions"][0].update(content_hex="ABC"),
        ]
        for change in mutations:
            with self.subTest(change=change):
                raw = Fixture().raw
                change(raw)
                with self.assertRaises(AdapterError):
                    NativeArchive(raw)

    def test_leaf_first_serialization_does_not_bypass_depth_limit(self):
        fixture = Fixture()
        child = fixture.literal(0)
        for _ in range(140):
            child = fixture.call("Unreviewed", [child], data_type())
        with self.assertRaisesRegex(AdapterError, "depth budget"):
            NativeArchive(fixture.raw)

    def test_graph_limits_count_shared_edges_and_longest_paths_in_any_order(self):
        from native_adapter.archive import _GraphCheck

        # A completed path can reappear under a deeper prefix. Its
        # incoming references count separately, its outgoing ones once.
        edges = {"leaf": [], "shared": ["leaf"], "left": ["shared", "shared"],
                 "root": ["left", "shared"]}
        for order in (list(edges), list(reversed(edges))):
            nodes = {k: {"kind": "List", "children": edges[k]} for k in order}
            with self.subTest(order=order), mock.patch("native_adapter.archive.MAX_DEPTH", 3), \
                    mock.patch("native_adapter.archive.MAX_REFERENCES", 5):
                _GraphCheck(nodes).run()
                with mock.patch("native_adapter.archive.MAX_DEPTH", 2), self.assertRaisesRegex(AdapterError, "depth"):
                    _GraphCheck(nodes).run()
                with mock.patch("native_adapter.archive.MAX_REFERENCES", 4), self.assertRaisesRegex(AdapterError, "reference"):
                    _GraphCheck(nodes).run()

    def test_lowering_releases_archive_without_cyclic_collection(self):
        import gc
        import weakref

        enabled = gc.isenabled()
        try:
            gc.disable()
            reader = Lowerer(Fixture().raw)
            archive = weakref.ref(reader.archive)
            plan = reader.run(parsed=True)
            del reader
            self.assertIsNone(archive())
            self.assertTrue(plan.plan.nodes)
        finally:
            if enabled:
                gc.enable()

    def test_shared_lambda_type_keeps_scope_and_duplicate_checks_local(self):
        fixture = Fixture()
        reader = Lowerer(fixture.raw)
        argument = next(n for n in fixture.expressions if n["kind"] == "Argument")
        annotation = argument["type"]
        first = reader._argument_columns(annotation)
        first.clear()
        self.assertEqual(reader._argument_columns(dict(annotation)), fixture.scope)
        reader.prepare()
        predicate = fixture.raw["operators"][1]["expressions"][0]["root"]
        with self.assertRaisesRegex(AdapterError, "referenced input"):
            reader.expression(predicate, {"0": fixture.scope["0"]})
        duplicate = copy.deepcopy(annotation)
        duplicate["items"].append(duplicate["items"][0])
        reader.repeated_keys = {"0"}
        self.assertEqual(reader._argument_columns(duplicate), fixture.scope)
        reader.repeated_keys.clear()
        with self.assertRaisesRegex(AdapterError, "duplicate columns"):
            reader._argument_columns(duplicate)

    def test_expression_scope_and_type_changes_rejected(self):
        for mutation in ("member_type", "predicate_type", "row_type", "foreign_row", "map_output_type"):
            raw = Fixture().raw
            members = [n for n in raw["expressions"] if n["content_hex"] == hx("Member")]
            if mutation == "member_type":
                members[0]["type"] = data_type("Uint32")
            elif mutation == "predicate_type":
                next(n for n in raw["expressions"] if n["content_hex"] == hx(">"))["type"] = data_type("Bool", True)
            elif mutation == "row_type":
                raw["expressions"][0]["type"]["items"].pop()
            elif mutation == "foreign_row":
                members[0]["children"][0] = members[0]["children"][1]
            else:
                raw["operators"][1]["type"]["item"]["items"][0]["type"] = data_type("Uint32")
            with self.subTest(mutation=mutation), self.assertRaises(AdapterError):
                lower(raw)

    def test_physical_partial_effect_and_unhandled_properties_rejected(self):
        mutations = [
            lambda raw: raw.update(logical_complete=False),
            lambda raw: raw.update(catalog_complete=False),
            lambda raw: raw.update(with_effects=True),
            lambda raw: raw.update(with_returning=True),
            lambda raw: raw.update(pg_syntax=True),
            lambda raw: raw.update(stage_graph_present=True),
            lambda raw: raw["stage_graph"]["stage_ids"].append(1),
            lambda raw: raw["subplans"].append({}),
            lambda raw: raw["operators"][1].update(complete=False),
            lambda raw: raw["operators"][1].update(physical_properties_present=True),
            lambda raw: raw["operators"][1].update(native_kind=2),
            lambda raw: raw["operators"][1].update(stage_id=0),
            lambda raw: raw["operators"][1]["fields"].update(partially_pushed_down=True),
            lambda raw: raw["operators"][1]["fields"].update(unknown=False),
            lambda raw: raw["operators"][2]["fields"].update(has_range_info=True),
            lambda raw: raw["operators"][2]["fields"].update(sort_direction=1),
        ]
        for mutation in mutations:
            raw = Fixture().raw
            mutation(raw)
            with self.subTest(mutation=mutation), self.assertRaises(AdapterError):
                lower(raw)

    def test_exists_keeps_observable_projection_errors(self):
        from native_adapter.subplans import Subplans
        plans = Subplans(NativeArchive(Fixture().raw), None)
        plans.descriptors["z"] = {"kind": "exists", "dependencies": ["k"], "root": "p", "consumers": ["c"]}
        nodes = {"c": {"op": "filter", "input": "outer"}, "p": {"id": "p", "op": "project", "input": "f",
                 "columns": [{"expression": {"kind": "column", "column": "x"}, "output": "v", "error_on_null": True}]}}
        with self.assertRaisesRegex(AdapterError, "cannot discard"):
            plans.close_boolean(nodes, {"outer": {}})

    def test_correlated_exists_can_drop_only_existence_preserving_wrappers(self):
        from native_adapter.subplans import Subplans
        literal = lambda n: {"kind": "literal", "type": "Uint64", "value": n}
        base = {"c": {"op": "filter", "input": "outer"}, "filter": {"op": "filter", "id": "filter",
                "input": "bind", "predicate": {"kind": "column", "column": "local"}},
                "bind": {"op": "outer_bind", "id": "bind", "input": "s", "dependency": "x",
                         "output": "local", "type": "Bool", "nullable": False}, "s": {"op": "scan", "id": "s"}}
        schemas = {"outer": {"x": ("Bool", False)}, "s": {"k": ("Int32", True)}}
        schemas["filter"] = schemas["s"] | {"local": ("Bool", False)}
        group = {"op": "aggregate", "keys": ["k"], "aggregates": [], "distinct_all": False}
        sort = {"op": "sort", "order": [{"column": "k"}], "limit": None}
        limit = {"op": "limit", "count": literal(1), "offset": None}
        for wrapper, admitted in ((group, True), (sort, True), (limit, True), (dict(sort, limit=literal(1)), True),
                                  (dict(group, keys=[]), False), (dict(group, aggregates=[{}]), False),
                                  (dict(sort, limit=literal(0)), False), (dict(limit, count=literal(0)), False),
                                  (dict(limit, offset=literal(1)), False)):
            with self.subTest(wrapper=wrapper):
                plans = Subplans(NativeArchive(Fixture().raw), None)
                plans.descriptors["z"] = {"kind": "exists", "dependencies": ["x"], "root": "w", "consumers": ["c"]}
                nodes = {**base, "w": dict(wrapper, id="w", input="filter", phase="undefined")}
                if admitted:
                    self.assertEqual(plans.close_boolean(nodes, schemas | {"w": schemas["s"]}), {"w", "filter", "bind"})
                    self.assertEqual(plans.descriptors["z"]["root"], "s")
                else:
                    self.assertEqual(plans.close_boolean(nodes, schemas | {"w": schemas["s"]}), set())
                    self.assertEqual(plans.descriptors["z"]["root"], "w")
                    self.assertTrue(plans.descriptors["z"]["bound_body"])

    def test_scalar_metadata_is_not_erased(self):
        for field, value in (("position_aware", True), ("has_side_effects", True),
                             ("cse_safe", False), ("unordered_children", True)):
            raw = Fixture().raw
            next(n for n in raw["expressions"] if n["content_hex"] == hx(">"))[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(AdapterError, "unsafe scalar metadata"):
                lower(raw)

    def test_default_endpoint_verification_refuses_lowered_logical_after(self):
        parsed = parse_snapshot(lower(Fixture().raw))
        with self.assertRaises(VerificationError):
            build_problem(parsed, parsed, 2)

    def test_reader_bounds_allocation_and_rejects_length_changes(self):
        from native_adapter.archive import load_json_artifact
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "input.json"
            path.write_bytes(b"{}")
            for content in (b"{}", b"{} ", b"{} extra bytes", b"{"):
                opened = mock.mock_open(read_data=content)
                with self.subTest(content=content), mock.patch.object(Path, "open", opened):
                    if content == b"{}":
                        self.assertEqual(load_json_artifact(path), ({}, hashlib.sha256(content).hexdigest()))
                    else:
                        with self.assertRaisesRegex(AdapterError, "length changed"):
                            load_json_artifact(path)
                    opened.return_value.read.assert_called_once_with(3)
            with mock.patch("native_adapter.archive.MAX_BYTES", 1), self.assertRaisesRegex(AdapterError, "byte budget"):
                load_json_artifact(path)

    def test_duplicate_json_keys_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "input.json"
            for name, text in (("format", '{"format": "a", "format": "b"}'),
                               ("flags", r'{"type": {"flags": 0, "fl\u0061gs": 0}}')):
                path.write_text(text)
                with self.subTest(name=name), self.assertRaisesRegex(AdapterError, f"duplicate JSON key: {name}"):
                    load_archive(path)

    def test_readonly_struct_sharing_preserves_bytes_and_every_type_visit(self):
        raw = Fixture(nullable=True).raw
        data = json.dumps(raw, sort_keys=True, separators=(",", ":")).encode()
        with tempfile.TemporaryDirectory() as temporary, mock.patch("native_adapter.archive._SHARE_TYPES_FROM", 0):
            path = Path(temporary) / "native.json"
            path.write_bytes(data)
            editable = load_archive(path)
            shared, digest = load_archive(path, with_digest=True, share_types=True)
            self.assertEqual(digest, hashlib.sha256(data).hexdigest())
            self.assertEqual(shared.raw, editable.raw)
            self.assertEqual(shared._type_nodes, editable._type_nodes)
            self.assertEqual(lower(shared), lower(editable))

            def members(archive):
                return [op["type"]["item"]["items"] for op in archive.raw["operators"][1:3]]

            self.assertIsNot(*members(editable))
            self.assertIs(*members(shared))
            # A change in one occurrence must still be validated, even
            # when Python equality would identify an integer with a bool.
            raw["operators"][2]["type"]["item"]["items"][0]["type"]["flags"] = False
            path.write_text(json.dumps(raw, sort_keys=True, separators=(",", ":")))
            with self.assertRaisesRegex(AdapterError, "nonnegative integer"):
                load_archive(path, share_types=True)

    def test_shared_members_do_not_bypass_depth_or_node_budgets(self):
        raw = Fixture().raw
        for node in raw["operators"] + raw["expressions"]:
            node["type"] = None
        row = struct_type({str(i): ("Int32", False) for i in range(20)})
        first, second = raw["operators"][:2]
        first["type"] = second["type"] = row
        self.assertEqual(NativeArchive(raw)._type_nodes, 42)
        with mock.patch("native_adapter.archive.MAX_REFERENCES", 41), self.assertRaisesRegex(
                AdapterError, "type depth/node budget"):
            NativeArchive(raw)
        for _ in range(64):
            second["type"] = {"kind": 5, "text": "List", "flags": 0, "item": second["type"]}
        with self.assertRaisesRegex(AdapterError, "type depth/node budget"):
            NativeArchive(raw)

    @mock.patch("native_adapter.archive._SHARE_TYPES_FROM", 0)
    def test_member_checks_share_only_identical_bytes_across_files(self):
        from native_adapter.archive import MemberChecks

        raw = Fixture(nullable=True).raw
        checks = MemberChecks()

        def encode():
            return json.dumps(raw, sort_keys=True, separators=(",", ":")).encode()

        def members(archive):
            return archive.raw["operators"][1]["type"]["item"]["items"]

        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "native.json"
            path.write_bytes(encode())
            first = load_archive(path, share_types=True, checks=checks)
            members(first)[0]["type"]["flags"] = False
            with self.assertRaisesRegex(AdapterError, "nonnegative integer"):
                NativeArchive(first.raw)
            # A different document reuses the type check but owns every
            # decoded object. Still validate its own fields and digest.
            raw["unordered_result"] = True
            path.write_bytes(encode())
            second, digest = load_archive(path, share_types=True, checks=checks, with_digest=True)
            self.assertIsNot(members(first), members(second))
            self.assertEqual(second.raw, raw)
            self.assertEqual(digest, hashlib.sha256(encode()).hexdigest())
            self.assertEqual(second._type_nodes, first._type_nodes)
            raw["unordered_result"] = 1
            path.write_bytes(encode())
            with self.assertRaisesRegex(AdapterError, "expected Boolean"):
                load_archive(path, share_types=True, checks=checks)
            del raw["unordered_result"]
            unchanged = encode()
            payload = json.dumps(members(second), sort_keys=True, separators=(",", ":")).encode()
            for bad in (b'"flags":false', b'"flags":0,"flags":0', b'"flags":NaN'):
                modified = payload.replace(b'"flags":0', bad, 1)
                self.assertNotEqual(modified, payload)
                path.write_bytes(unchanged.replace(payload, modified, 1))
                for _ in range(2):
                    with self.assertRaises(AdapterError):
                        load_archive(path, share_types=True, checks=checks)

    @mock.patch("native_adapter.archive._SHARE_TYPES_FROM", 0)
    def test_cached_types_still_consume_every_node_and_check_enclosing_depth(self):
        from native_adapter.archive import MemberChecks

        raw = Fixture().raw
        for node in raw["operators"] + raw["expressions"]:
            node["type"] = None
        row = struct_type({str(i): ("Int32", False) for i in range(20)})
        first, second = raw["operators"][:2]
        first["type"] = second["type"] = row
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "native.json"
            checks = MemberChecks()

            def read():
                path.write_text(json.dumps(raw, sort_keys=True, separators=(",", ":")))
                return load_archive(path, share_types=True, checks=checks)

            self.assertEqual(read()._type_nodes, 42)
            self.assertEqual(read()._type_nodes, 42)
            with mock.patch("native_adapter.archive.MAX_REFERENCES", 41), self.assertRaisesRegex(
                    AdapterError, "type depth/node budget"):
                read()
            for _ in range(64):
                second["type"] = {"kind": 5, "text": "List", "flags": 0, "item": second["type"]}
            with self.assertRaisesRegex(AdapterError, "type depth/node budget"):
                read()

    def test_member_array_decoding_matches_json_at_token_boundaries(self):
        from native_adapter.archive import _decode, _decode_readonly

        obj = b'{"items":[{"name_hex":"00","type":null}]}'
        prefix = b'{"a":' + obj + b',"b":' + obj + b',"c":'
        for value in (b'0e+0', b'-0.0', b'4e-2', b'"0e+1"', b'1e40', b'{"other":2}',
                      obj.replace(b'"00"', b'"a]b"'), obj.replace(b'null', b'[{}]'),
                      obj.replace(b'items', b'key\\"items'), obj.replace(b'00', b'11')):
            data = prefix + value + b'}'
            with self.subTest(value=value):
                self.assertEqual(json.dumps(_decode_readonly(data)), json.dumps(_decode(data)))

        for value in (b'Infinity', b'NaN', b'-Infinity', b'0.', b'1, "b": 2',
                      obj.replace(b']', b']0'), obj.replace(b']', b']e1'),
                      obj.replace(b'null', br'null,"t\u0079pe":1'), obj[:-2]):
            data = prefix + value + b'}'
            for decode in (_decode, _decode_readonly):
                with self.subTest(value=value, decode=decode), self.assertRaises(ValueError):
                    decode(data)

    def test_validate_repeated_type_annotations_and_opaque_hex(self):
        raw = Fixture(nullable=True).raw
        # A diagnostic label can contain arbitrary bytes. Its hex spelling
        # still has to be canonical even if no operator consumes the label.
        raw["registry"][0]["alias_hex"] = "ff00"
        NativeArchive(raw)
        for value in (None, 42, "a", "FF", "00  ff", "0g", "00\n\n"):
            raw["registry"][0]["alias_hex"] = value
            with self.subTest(value=value), self.assertRaises(AdapterError):
                NativeArchive(raw)

        for update in ({"flags": False}, {"kind": 6.0}, {"items": []}, {"text": None}):
            raw = Fixture(nullable=True).raw
            # Only corrupt the second occurrence of the read's row type.
            raw["operators"][2]["type"]["item"]["items"][0]["type"].update(update)
            with self.subTest(update=update), self.assertRaises(AdapterError):
                NativeArchive(raw)

    def test_cli_receipt_and_no_overwrite(self):
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / "native.json"
            output = Path(temporary) / "semantic.json"
            source.write_text(json.dumps(Fixture().raw))
            with redirect_stdout(io.StringIO()):
                self.assertEqual(main(["lower", str(source), "--output", str(output)]), 0)
            receipt = json.loads(Path(str(output) + ".provenance.json").read_text())
            self.assertEqual(receipt["comparison_scope"], "OPTIMIZER_TRANSFORMATION_PAIR")
            self.assertEqual(receipt["semantic_snapshot_sha256"], hashlib.sha256(output.read_bytes()).hexdigest())
            self.assertEqual(receipt["source_archive_sha256"], hashlib.sha256(source.read_bytes()).hexdigest())
            self.assertIn("native_adapter/lower.py", receipt["adapter_source"]["files"])
            previous = output.read_bytes()
            with redirect_stderr(io.StringIO()):
                self.assertEqual(main(["lower", str(source), "--output", str(output)]), 2)
            self.assertEqual(output.read_bytes(), previous)


def solve_pair(before, after, *, rows=2, timeout_ms=2000):
    initial, final = parse_snapshot(lower(before)), parse_snapshot(lower(after))
    problem = build_transformation_pair_problem(initial, final, rows, timeout_ms, observation_snapshot=initial)
    return solve(problem, SOLVER, rows, timeout_ms)


@unittest.skipUnless(SOLVER, "set RBO_Z3 to an existing executable; no native build is needed")
class SolverTest(unittest.TestCase):
    def verdict(self, before, after):
        return solve_pair(before, after).status

    def test_empty_struct_result_still_observes_row_multiplicity(self):
        f = empty_result()
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")
        self.assertEqual(self.verdict(f.raw, f.drop_filter()), "COUNTEREXAMPLE")
        # LIMIT 1 keeps the same empty/nonempty bit on every database.
        # Only a second surviving row can distinguish the two queries.
        full = copy.deepcopy(f.raw)

        def count(n):
            return f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", str(n))], None), None)

        f.wrap("Limit", f.scope, {"phase": "Undefined"},
               [{"role": "count", "root": count(1)}, {"role": "offset", "root": count(0)}])
        self.assertEqual(self.verdict(full, f.raw), "COUNTEREXAMPLE")

    def test_large_aggregate_can_use_a_small_witness_with_the_original_input_limits(self):
        f = Fixture()
        f.wrap("Aggregate", {"2": ("Uint64", False)}, {
            "phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False,
            "traits": [{"input": "0", "output": "2", "function": "count", "distinct": False, "unwrap": False}]})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("count")}]
        with tempfile.TemporaryDirectory() as tmp:
            left, right = (Path(tmp) / s for s in ("before", "after"))
            left.write_text(json.dumps(f.raw))
            predicate, = (e for e in f.expressions if e["content_hex"] == hx(">"))
            predicate["content_hex"] = hx(">=")
            right.write_text(json.dumps(f.raw))

            def check(*limits):
                buf = io.StringIO()
                domain = [] if "--row-bounds" in limits else ["--rows", str(10**18)]
                with redirect_stdout(buf), redirect_stderr(buf):
                    code = main(["verify", str(left), str(right), "--observation", str(left),
                                 "--solver", SOLVER, *domain, *limits])
                return code, json.loads(buf.getvalue())

            code, result = check()
            self.assertEqual((code, result["status"]), (1, "COUNTEREXAMPLE"))
            self.assertEqual((result["row_bound"], result["witness_row_bound"]), (10**18, 2))
            self.assertIn(10, [row["x"] for row in result["witness"]["T"]])
            with mock.patch("rbo_verifier.driver.solve", wraps=solve) as checked:
                code, sweep = check("--row-bounds", "2", str(10**18))
            self.assertEqual(code, 1)
            self.assertEqual(checked.call_count, 1)
            small, large = sweep["results"]
            self.assertEqual((large["status"], large["witness_row_bound"]), ("COUNTEREXAMPLE", 2))
            self.assertEqual(large["witness"], small["witness"])
            self.assertNotEqual(check("--integer-range=T.x=11..16")[0], 1)
            self.assertEqual(check("--explicit-rows")[1]["status"], "UNSUPPORTED")

    def test_floating_page_order_search_reaches_the_first_visible_row(self):
        f = Fixture(nullable=True)
        f.raw = f.drop_filter()
        f.expressions = f.raw["expressions"]
        f.scope["1"] = ("Float", True)
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Float"
        root, scan = f.raw["operators"]
        scan["type"] = row_type(f.scope)
        # Only the integer key survives. The selected occurrence depends
        # on the hidden floating column, including all possible ties.
        root["fields"]["columns"].pop()
        order = {"column": "1", "ascending": True, "nulls_first": True}
        f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [order]}, [{"role": "limit", "root": None}])

        def amount(n):
            return f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", str(n))], None), None)

        f.wrap("Limit", f.scope, {"phase": "Undefined"},
               [{"role": "count", "root": amount(1)}, {"role": "offset", "root": amount(2)}])
        with tempfile.TemporaryDirectory() as tmp:
            left, right = (Path(tmp) / s for s in ("before", "after"))
            left.write_text(json.dumps(f.raw))
            order.update(ascending=False, nulls_first=False)
            right.write_text(json.dumps(f.raw))

            def compare(*args):
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    main(["verify", str(left), str(right), "--observation", str(left), "--solver", SOLVER,
                          "--integer-range=T.k=10..16", *args])
                return json.loads(stream.getvalue())

            small, large = compare("--row-bounds", "2", str(10**18))["results"]
            self.assertEqual(small["status"], "VERIFIED_BOUNDED")
            self.assertEqual((large["status"], large["witness_row_bound"]), ("COUNTEREXAMPLE", 3))
            rows = large["witness"]["T"]
            self.assertEqual(len(rows), 3)
            self.assertTrue(all(10 <= r["k"] <= 16 for r in rows))
            self.assertEqual(len({r["x"]["bits"] for r in rows}), 3)
            limited = compare("--rows", str(10**18), "--table-rows=T=2")
            self.assertNotEqual(limited["status"], "COUNTEREXAMPLE")

    def test_is_distinct_from_is_a_total_comparison(self):
        def filtered(name, lhs, rhs, *, nullable=False, negate=False):
            f = Fixture(nullable=True)
            annotation = data_type("Bool", nullable)

            def condition(row):
                result = f.call(name, [f.member(row, lhs), f.member(row, rhs)], annotation)
                f.expressions[-1]["unordered_children"] = True
                return f.call("Not", [result], annotation) if negate else result

            f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, annotation)
            return f.raw

        distinct = filtered("IsDistinctFrom", "0", "1")
        inverse = filtered("IsNotDistinctFrom", "1", "0", negate=True)
        self.assertEqual(self.verdict(distinct, inverse), "VERIFIED_BOUNDED")
        # Two NULLs compare equal. Exactly one NULL makes DISTINCT true,
        # whereas ordinary inequality returns UNKNOWN and rejects the row.
        self.assertEqual(self.verdict(filtered("IsDistinctFrom", "1", "1"),
                                      filtered("!=", "0", "0")), "VERIFIED_BOUNDED")
        result = solve_pair(distinct, filtered("!=", "0", "1", nullable=True))
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertTrue(any(row["x"] is None for row in result.witness["T"]))
        with self.assertRaisesRegex(AdapterError, "annotation"):
            lower(filtered("IsDistinctFrom", "0", "1", nullable=True))
        with self.assertRaisesRegex(AdapterError, "unsafe scalar metadata"):
            lower(filtered("<", "0", "1", nullable=True))

    def test_terminal_observation_keeps_direction_selection_and_endpoint_checks(self):
        original = Fixture(nullable=True)
        sort = original.wrap("Sort", original.scope, {"phase": "Undefined", "order": [
            {"column": "1", "ascending": True, "nulls_first": True}]}, [{"role": "limit", "root": None}])
        original.wrap("Map", original.scope, {"need_to_push": False, "definitions": []})
        count = original.lambda_(lambda _: original.call("Uint64", [original.expr("Atom", "1")], data_type("Uint64")),
                                 data_type("Uint64"))
        before = copy.deepcopy(original.raw)
        sort["fields"]["order"][0].update(ascending=False, nulls_first=False)
        after = copy.deepcopy(original.raw)
        # A scalar in the original filter has no value model. It must neither
        # constrain the comparison's table nor become an admissible endpoint.
        predicate = next(e for e in original.expressions if e["content_hex"] == hx(">"))
        predicate["content_hex"] = hx("UnmodeledPredicate")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def compare(left, right, bound, *extra):
                paths = [root / name for name in ("left", "right", "initial")]
                for path, data in zip(paths, (left, right, original.raw)):
                    path.write_text(json.dumps(data))
                output = io.StringIO()
                with redirect_stdout(output), redirect_stderr(output):
                    main(["verify", str(paths[0]), str(paths[1]), "--observation", str(paths[2]), "--rows", str(bound),
                          "--timeout-ms", "3000", "--solver", SOLVER, *extra])
                return json.loads(output.getvalue())

            difference = compare(before, after, 2)
            self.assertEqual(difference["status"], "COUNTEREXAMPLE")
            self.assertEqual(difference["observation_kind"], "sequence")
            self.assertEqual(difference["observation_source"], "native_terminal_sort")
            self.assertIn("witness", difference)
            audit = compare(before, after, 2, "--explicit-rows")
            self.assertEqual((audit["status"], audit["observation_kind"]), ("COUNTEREXAMPLE", "sequence"))
            self.assertEqual(audit["native_structure_sha256"], difference["native_structure_sha256"])
            self.assertEqual(compare(before, before, 10**18)["status"], "VERIFIED_BOUNDED")
            unsupported = compare(original.raw, before, 17)
            self.assertEqual((unsupported["status"], unsupported["row_bound"]), ("UNSUPPORTED", 17))
            original.raw["unordered_result"] = True
            bag = compare(before, after, 2)
            self.assertEqual((bag["status"], bag["observation_kind"]), ("VERIFIED_BOUNDED", "bag"))
            audit = compare(before, after, 2, "--explicit-rows")
            self.assertEqual((audit["status"], audit["observation_kind"]), ("VERIFIED_BOUNDED", "bag"))
            top = next(op for op in after["operators"] if op["kind"] == "Sort")
            top["kind"] = "TopSort"
            top["expressions"][0]["root"] = count
            self.assertEqual(compare(before, after, 2)["status"], "COUNTEREXAMPLE")
            original.raw["catalog"]["tables"][0]["unique_keys"].append({"columns": ["k"], "nulls_distinct": False})
            self.assertEqual(compare(before, before, 2)["status"], "UNSUPPORTED")

    def test_replay_search_checks_whether_a_probe_filter_can_skip_the_scalar(self):
        from native_adapter.scalar_diagnostic import find_inputs
        from rbo_verifier.bounds import resolve_table_bounds
        from rbo_verifier.verify import SolverQuery
        from rbo_verifier.ir import (
            Aggregate, AggregateTrait, Column, Expr, Filter, Plan, Project, Projection, ScalarSubplan, Scan,
            ScanColumn, Snapshot, Stage, StageEdge, StageGraph, StageOutput, SubplanOutput, Table,
        )
        from dataclasses import replace

        table = Table("T", (Column("k", "Int64", False), Column("v", "Int64", True)), ())
        lookup = Scan("lookup", "T", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        probe = replace(lookup, id="probe", columns=(ScanColumn("k", "pk"), ScanColumn("v", "pv")))

        def col(name):
            return Expr("column", column=name)

        take = Expr("eq", (col("pk"), Expr("literal", result_type="Int64", nullable=False, value=1)))
        test = Expr("eq", (col("pv"), col("scalar")))
        filtered = Filter("selected", probe.id, Expr("and", (take, test)))
        result = Project("result", filtered.id, (Projection("out", col("pv")),), False)
        sub = ScalarSubplan("scalar", lookup.id, SubplanOutput("v", "Int64", True), (filtered.id,))
        left = Snapshot((table,), Plan((lookup, probe, filtered, result), result.id, ("out",), (sub,)))

        count = AggregateTrait("k", "count", "c", "Uint64", False, False, False)
        minimum = AggregateTrait("v", "min", "m", "Int64", True, False, False)
        partial = Aggregate("part", lookup.id, (), (count, minimum), "intermediate", False)
        total = Aggregate("total", partial.id, (), (replace(count, input="c", function="sum", output="n"),
                                                   replace(minimum, input="m", output="value")), "final", False)
        checked = Project("checked", total.id, (Projection("out", col("value"), require_at_most_one="n"),), False)
        read = Stage("read", (lookup.id, partial.id), (), (StageOutput(0, partial.id),), "column")
        root = Stage("root", (total.id, checked.id), (partial.id,), (StageOutput(0, checked.id),), None)
        gather = StageEdge("gather", read.id, root.id, 0, 0, 0, "union_all", parallel=False)
        right = Snapshot((table,), Plan((lookup, partial, total, checked), checked.id, ("out",), ()),
                         stage_graph=StageGraph(root.id, (read, root), (gather,)))
        bound = resolve_table_bounds(2, [], (table,))
        found = find_inputs(((left, right),), (table,), bound, SOLVER, 3000, 3000)
        self.assertEqual([(a["initial_filter_order"], a["status"]) for a in found["attempts"]],
                         [("captured", "UNSAT"), ("independent_conjuncts_first", "SAT")])
        self.assertEqual(found["status"], "CANDIDATE")
        rows = found["candidate"]["witness"]["T"]
        self.assertEqual(len(rows), 2)
        self.assertTrue(all(r["k"] != 1 for r in rows))
        # If both rows pass the prefilter, the original scalar error is still demanded.
        bounded = resolve_table_bounds(2, [], (table,), ["T.k=1..1"])
        self.assertEqual(find_inputs(((left, right),), (table,), bounded, SOLVER, 3000, 3000)["status"], "NO_CANDIDATE")
        for statuses in (("unknown", "unsat"), ("unsat", "unknown")):
            with mock.patch("native_adapter.scalar_diagnostic.query_diagnostic_obligations",
                            side_effect=[(SolverQuery(s, {}),) for s in statuses]):
                self.assertEqual(find_inputs(((left, right),), (table,), bounded, SOLVER, 3000, 3000)["status"], "UNKNOWN")

    def test_scalar_replay_search_checks_the_full_domain_before_reporting_absence(self):
        from native_adapter import scalar_diagnostic
        from rbo_verifier.ir import Stage, StageEdge, StageGraph, StageOutput
        from dataclasses import replace

        fixture = Fixture()
        left = parse_snapshot(lower(fixture.drop_filter()))
        scan, project = left.plan.nodes
        table = left.tables[0]
        table = replace(table, columns=(replace(table.columns[0], type="Uint64"), *table.columns[1:]))
        left = replace(left, tables=(table,))
        guard = replace(project, columns=(project.columns[0], replace(project.columns[1],
                        require_at_most_one=scan.columns[0].output)))
        source = Stage("source", (scan.id,), (), (StageOutput(0, scan.id),), scan.storage)
        root = Stage("root", (project.id,), (scan.id,), (StageOutput(0, project.id),), None)
        edge = StageEdge("gather", source.id, root.id, 0, 0, 0, "union_all", parallel=False)
        right = replace(left, plan=replace(left.plan, nodes=(scan, guard)), stage_graph=StageGraph(root.id, (source, root), (edge,)))

        def run(restrictions=()):
            with mock.patch.object(scalar_diagnostic, "load_capture", return_value=(((left, right),), {"digest": "fixture"})), \
                    redirect_stdout(io.StringIO()) as output:
                rc = main(["find-scalar-input", "--capture", "capture.json", "--solver", SOLVER, "--rows", "4", *restrictions])
            return rc, json.loads(output.getvalue())

        rc, result = run(["--integer-range", "T.k=3..4"])
        self.assertEqual((rc, result["status"], result["digest"]), (0, "CANDIDATE", "fixture"))
        self.assertTrue(any(row["k"] in (3, 4) for row in result["candidate"]["witness"]["T"]))
        self.assertEqual(result["attempts"][0]["table_row_bounds"], {"T": 2})
        limited = ["--integer-range", "T.k=0..1"]
        rc, result = run(limited)
        self.assertEqual((rc, result["status"]), (0, "NO_CANDIDATE"))
        self.assertEqual([a["status"] for a in result["attempts"]], ["UNSAT", "UNSAT"])
        build = scalar_diagnostic.build_scalar_guard_search
        def budget(pairs, bound, timeout):
            if bound.caps.get("T", bound.default) > 2:
                raise VerificationError("full search exceeds the budget")
            return build(pairs, bound, timeout)
        with mock.patch.object(scalar_diagnostic, "build_scalar_guard_search", side_effect=budget):
            rc, result = run(limited)
        self.assertEqual((rc, result["status"]), (2, "UNKNOWN"))
        self.assertEqual([a["status"] for a in result["attempts"]], ["UNSAT", "UNKNOWN"])

    def test_native_smt_proof_reports_its_method_only_on_success(self):
        fixture = Fixture()
        with tempfile.TemporaryDirectory() as directory:
            before, after = (Path(directory) / name for name in ("before", "after"))
            before.write_text(json.dumps(fixture.raw))
            after.write_text(json.dumps(fixture.drop_filter()))
            args = ["verify", str(before), str(after), "--observation", str(before),
                    "--solver", SOLVER, "--row-bounds", "1", "0"]
            with redirect_stdout(io.StringIO()) as output:
                self.assertEqual(main([*args, "--integer-range", "T.x=11..13"]), 0)
            direct, implied = json.loads(output.getvalue())["results"]
            self.assertEqual((direct["proof_method"], implied["proof_method"]), ("smt", "smt"))
            self.assertEqual(implied["implied_by_row_bound"], 1)

            with redirect_stdout(io.StringIO()) as output:
                self.assertEqual(main(args), 1)
            mismatch = json.loads(output.getvalue())["results"][0]
            self.assertEqual(mismatch["status"], "COUNTEREXAMPLE")
            self.assertNotIn("proof_method", mismatch)

    def test_integer_range_applies_to_present_values_and_preserves_nulls(self):
        from rbo_verifier.bounds import resolve_table_bounds

        for nullable, low, status in (
                (False, 11, "VERIFIED_BOUNDED"),
                (False, 10, "COUNTEREXAMPLE"),
                (True, 11, "COUNTEREXAMPLE")):
            with self.subTest(nullable=nullable, low=low):
                f = Fixture(nullable=nullable)
                before, after = [parse_snapshot(lower(raw)) for raw in (f.raw, f.drop_filter())]
                bound = resolve_table_bounds(1, [], before.tables, [f"T.x={low}..13"])
                problem = build_transformation_pair_problem(before, after, bound, 2000, observation_snapshot=before)
                result = solve(problem, SOLVER, bound, 2000).to_json()
                self.assertEqual(result["status"], status)
                self.assertEqual(result["integer_ranges"], [
                    {"table": "T", "column": "x", "min": low, "max": 13}])
                if status == "COUNTEREXAMPLE":
                    self.assertEqual(result["witness"]["T"][0]["x"], None if nullable else 10)

    @staticmethod
    def _single_read_endpoint(logical):
        """Supply the endpoint builder with the fixture's actual staged counterpart."""
        from dataclasses import replace
        from rbo_verifier.ir import Stage, StageGraph, StageOutput

        stage = Stage("root", tuple(n.id for n in logical.plan.nodes), (),
                      (StageOutput(0, logical.plan.root),), logical.plan.nodes[0].storage)
        return replace(logical, stage_graph=StageGraph(stage.id, (stage,), ()))

    def test_capped_witness_and_implied_sweep_report_their_domain(self):
        from rbo_verifier import cli
        from rbo_verifier.bounds import resolve_table_bounds
        from rbo_verifier.verify import build_transformation_pair_problem

        f = Fixture()
        before, after = [parse_snapshot(lower(raw)) for raw in (f.raw, f.drop_filter())]
        for cap, status in ((0, "VERIFIED_BOUNDED"), (1, "COUNTEREXAMPLE")):
            bound = resolve_table_bounds(10, [f"T={cap}"], before.tables)
            problem = build_transformation_pair_problem(before, after, bound, 2000, observation_snapshot=before)
            result = solve(problem, SOLVER, bound, 2000).to_json()
            self.assertEqual((result["status"], result["table_row_bounds"]), (status, {"T": cap}))
            if cap:
                self.assertEqual(len(result["witness"]["T"]), 1)
        hashes = {"native_capture_sha256": "capture", "native_structure_sha256": [{"before": "a", "after": "b"}]}
        loader = mock.Mock(return_value=(((before, self._single_read_endpoint(before)),), hashes))
        with redirect_stdout(io.StringIO()) as output:
            rc = cli.main(["--capture", "report", "--solver", SOLVER, "--row-bounds", "0", "9", "2",
                           "--table-rows", "T=4"], native_capture_loader=loader)
        self.assertEqual(rc, 0)
        rows = json.loads(output.getvalue())["results"]
        self.assertEqual([(r["row_bound"], r["table_row_bounds"]["T"], r.get("implied_by_row_bound")) for r in rows],
                         [(0, 0, 9), (9, 4, None), (2, 2, 9)])
        self.assertEqual([r["proof_origin"] for r in rows], ["inherited", "structural", "inherited"])

    def test_endpoint_pair_sweep_retains_witness_and_both_archive_digests(self):
        f = Fixture()
        f.raw["operators"][2]["fields"]["storage_type"] = 2
        after = f.drop_filter()
        scan = lower(after)["plan"]["nodes"][0]
        after.update(stage_graph_present=True, logical_complete=False)
        after["stage_graph"]["stage_ids"] = [5]
        root, read = after["operators"]
        root["complete"] = False
        read.update(complete=False, stage_id=5)
        stage = {"id": "s0", "inputs": [], "nodes": ["o2", "o0"],
                 "outputs": [{"index": 0, "node": "o0"}], "source_storage": "column"}
        after["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()) as output:
            paths = [Path(temporary) / role for role in ("before", "after")]
            for path, plan in zip(paths, (f.raw, after)):
                path.write_text(json.dumps(plan))
            code = main(["verify-endpoint", *map(str, paths), "--solver", SOLVER, "--row-bounds", "1", str(10**18)])
            digests = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
            with redirect_stdout(io.StringIO()) as audit:
                status = main(["verify-endpoint", *map(str, paths), "--solver", SOLVER, "--explicit-rows",
                               "--row-bounds", "1", str(10**18)])
            direct, too_large = json.loads(audit.getvalue())["results"]
            self.assertEqual(status, 2)
            self.assertEqual(direct["status"], "COUNTEREXAMPLE")
            self.assertEqual(too_large["status"], "UNSUPPORTED")
            self.assertNotIn("witness", too_large)
            for entry in direct, too_large:
                self.assertTrue(entry["explicit_rows"])
                self.assertEqual(entry["native_structure_sha256"], digests)
                self.assertNotIn("witness_row_bound", entry)
        small, large = json.loads(output.getvalue())["results"]
        self.assertEqual(code, 1)
        self.assertEqual([small["status"], large["status"]], ["COUNTEREXAMPLE"] * 2)
        self.assertEqual(large["native_structure_sha256"], digests)
        self.assertEqual((large["row_bound"], large["witness_row_bound"]), (10**18, 1))
        self.assertEqual((large["proof_method"], large["solver_row_bound"]), ("single_row_bag_smt", 1))
        self.assertEqual(large["witness"], small["witness"])

    def test_small_witness_refutes_a_larger_table_cap(self):
        from rbo_verifier import cli, driver
        f = Fixture()
        before, after = [parse_snapshot(lower(raw)) for raw in (f.raw, f.drop_filter())]
        hashes = {"native_capture_sha256": "capture", "native_structure_sha256": [{"before": "a", "after": "b"}]}
        loader = mock.Mock(return_value=(((before, self._single_read_endpoint(after)),), hashes))

        def build(left, right, bound, timeout, **kwargs):
            if bound.default > 100:
                raise VerificationError("model too large")
            return build_problem(left, right, bound, timeout, **kwargs)

        with mock.patch.object(driver, "build_problem", side_effect=build), redirect_stdout(io.StringIO()) as output:
            rc = cli.main(["--capture", "report", "--solver", SOLVER, "--row-bounds", "0", "1000", "1",
                           "--table-rows", "T=4", "--integer-range", "T.x=-2..3",
                           "--determines", "T:k=x"], native_capture_loader=loader)
        zero, large, one = json.loads(output.getvalue())["results"]
        self.assertEqual(rc, 1)
        self.assertEqual(zero["status"], "VERIFIED_BOUNDED")
        self.assertEqual((large["status"], large["row_bound"], large["witness_row_bound"], large["table_row_bounds"]),
                         ("COUNTEREXAMPLE", 1000, 1, {"T": 4}))
        self.assertEqual(large["witness"], one["witness"])
        for r in (zero, large, one):
            self.assertEqual(r["integer_ranges"], [{"table": "T", "column": "x", "min": -2, "max": 3}])
            self.assertEqual(r["functional_dependencies"], [{"table": "T", "columns": ["k"], "determines": "x"}])

    def test_text_prefix_order_and_symbolic_substring(self):
        f = Fixture(nullable=True)
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Utf8"
        f.scope["1"] = "Utf8", True
        f.raw["operators"][1]["type"] = f.raw["operators"][2]["type"] = row_type(f.scope)
        def prefix(row):
            return f.call("StartsWith", [f.member(row, "1"), f.call("String", [f.expr("Atom", "PROMO")], data_type("String"))],
                          data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(prefix, data_type("Bool", True))
        expected = copy.deepcopy(f.raw)
        def byte_interval(row):
            source = f.member(row, "1")
            def bound(op, text):
                literal = f.call("String", [f.expr("Atom", text)], data_type("String"))
                return f.call(op, [source, literal], data_type("Bool", True))
            return f.call("And", [bound(">=", "PROMO"), bound("<", "PROMP")], data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(byte_interval, data_type("Bool", True))
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        self.assertEqual(self.verdict(f.drop_filter(), f.raw), "COUNTEREXAMPLE")

        def substring(row):
            source = f.call("ToString", [f.member(row, "1")], data_type("String", True))
            args = [f.call("Convert", [f.literal(n), f.descriptor("Uint32")], data_type("Uint32")) for n in (0, 2)]
            part = f.call("Substring", [source, *args], data_type("String", True))
            return f.call("EndsWith", [part, f.call("String", [f.expr("Atom", "2")], data_type("String"))],
                          data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(substring, data_type("Bool", True))
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")
        # A NULL input cannot pass this filter for any substring function.
        result = solve_pair(f.drop_filter(), f.raw)
        self.assertEqual((result.status, result.witness_method), ("COUNTEREXAMPLE", "function_independent"))
        self.assertIn(None, [row["x"] for row in result.witness["T"]])

    def test_nullable_parsed_dates_with_total_fallback_and_static_membership(self):
        f = Fixture(nullable=True)
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = "Utf8"
        f.scope["1"] = "Utf8", True
        f.raw["operators"][1]["type"] = f.raw["operators"][2]["type"] = row_type(f.scope)
        def condition(row):
            def cast(value):
                return f.call("SafeCast", [value, f.descriptor("Date", True)], data_type("Date", True))
            dates = [cast(f.call("String", [f.expr("Atom", value)], data_type("String"))) for value in
                     ("1970-01-01", "2000-02-29")]
            collection = f.expr("List", children=dates, annotation={"kind": 2, "text": "Tuple<Date?,Date?>", "flags": 0})
            parsed = cast(f.member(row, "1"))
            present = f.call("Coalesce", [parsed, cast(f.literal(0))], data_type("Date", True))
            lookup = f.call("Unwrap", [present], data_type("Date"))
            return f.call("SqlIn", [collection, lookup, f.expr("List")], data_type("Bool", True))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, data_type("Bool", True))
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")
        # A well-formed ISO date outside the two literals is an executable
        # counterexample. An unconstrained parse result alone cannot show it.
        self.assertEqual(self.verdict(f.drop_filter(), f.raw), "COUNTEREXAMPLE")
        call = next(n for n in f.expressions if n["content_hex"] == hx("Coalesce"))
        call["children"][1] = call["children"][0]
        with self.assertRaisesRegex(AdapterError, "Unwrap"):
            lower(f.raw)

    def test_native_row_numbers_share_one_peer_order(self):
        def fixture(split=False, descending=False, annotation=True):
            f = Fixture(nullable=True)
            f.raw = f.drop_filter()
            f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("other_number")})
            root = f.raw["operators"][0]
            root["fields"]["columns"].extend({"id": n, "label_hex": hx(n)} for n in ("2", "3"))
            for group in (("2",), ("3",)) if split else (("2", "3"),):
                f.scope.update((n, ("Uint64", False)) for n in group)
                node = f.wrap("Window", f.scope, {"frame": {"type": "Rows", "begin": "UnboundedPreceding",
                              "begin_value": 0, "end": "CurrentRow", "end_value": 0}, "partition": ["1"],
                              "order": [{"column": "0", "ascending": not descending, "nulls_first": True}],
                              "functions": [{"kind": "Native", "function": "rownumber", "output": n,
                                             "arguments": []} for n in group]})
                if not annotation:
                    node["type"] = None
            return f.raw

        before = fixture()
        self.assertEqual(self.verdict(before, fixture(annotation=False)), "VERIFIED_BOUNDED")
        # A second native Window can number equal-key peers differently. A
        # direction change also matters with distinct keys in one partition.
        self.assertEqual(self.verdict(before, fixture(split=True)), "COUNTEREXAMPLE")
        self.assertEqual(self.verdict(before, fixture(descending=True)), "COUNTEREXAMPLE")
        mixed = fixture()
        fields = mixed["operators"][-1]["fields"]
        fields["order"] = []
        fields["functions"][1]["function"] = "rank"
        both_numbers = copy.deepcopy(mixed)
        both_numbers["operators"][-1]["fields"]["functions"][1]["function"] = "rownumber"
        self.assertEqual(self.verdict(mixed, both_numbers), "COUNTEREXAMPLE")
        untyped = fixture(annotation=False)
        untyped["operators"][-1]["fields"]["functions"][0]["arguments"] = ["0"]
        with self.assertRaisesRegex(AdapterError, "zero-argument"):
            lower(untyped)

    def running_max_pair(self):
        f = Fixture()
        f.raw = f.drop_filter()
        f.expressions = f.raw["expressions"]
        f.scope = {"0": ("Int64", False), "1": ("Decimal(35,2)", True), "2": ("Utf8", True),
                   "3": ("Decimal(35,2)", True)}
        table = f.raw["catalog"]["tables"][0]
        scan = f.raw["operators"][1]
        columns = ["k", "x", "copy", "other"]
        table["columns"] = [{"name": source, "type": t, "nullable": n}
                            for source, (t, n) in zip(columns, f.scope.values())]
        f.raw["registry"].extend({"id": key, "alias_hex": "", "column_hex": hx(name)}
                                 for key, name in (("3", "other"), ("4", "first"), ("5", "second")))
        scan["fields"]["columns"] = [{"id": key, "column_hex": hx(name)} for key, name in zip(f.scope, columns)]
        scan["type"] = row_type(f.scope)
        f.scope.update({"4": f.scope["1"], "5": f.scope["1"]})
        win = f.wrap("Window", f.scope, {"frame": {"type": "Rows", "begin": "UnboundedPreceding", "begin_value": 0,
                         "end": "Following", "end_value": 0}, "partition": ["0"],
                         "order": [{"column": "2", "ascending": True, "nulls_first": True}], "functions": [
                             {"output": output, "kind": "Aggregate", "function": "max", "arguments": ["1"]}
                             for output in ("4", "5")]})
        return f, win

    def test_running_max_uses_text_partitions_and_integral_direction(self):
        f, win = self.running_max_pair()
        win["fields"]["partition"] = ["2"]
        key = win["fields"]["order"][0]
        key["column"] = "0"
        f.raw["operators"][0]["fields"]["columns"] = [
            {"id": "0", "label_hex": hx("k")}, {"id": "4", "label_hex": hx("running")}]
        before = copy.deepcopy(f.raw)
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        key.update(ascending=False, nulls_first=False)
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_running_max_functions_share_peer_order_in_one_native_window(self):
        f, win = self.running_max_pair()
        baseline = copy.deepcopy(f.raw)
        check = f.lambda_(lambda row: f.call("IsNotDistinctFrom", [f.member(row, "4"), f.member(row, "5")],
                                             data_type("Bool")), data_type("Bool"))
        f.wrap("Filter", f.scope, {"partially_pushed_down": False}, [{"role": "predicate", "root": check}])
        self.assertEqual(self.verdict(baseline, f.raw), "VERIFIED_BOUNDED")
        win["fields"]["functions"][1]["arguments"] = ["3"]
        self.assertEqual(self.verdict(baseline, f.raw), "COUNTEREXAMPLE")

    def test_global_and_composite_decimal_windows_between_type_passes(self):
        for fn in ("sum", "avg"):
            for nullable in (False, True):
                with self.subTest(fn=fn, nullable=nullable):
                    f = Fixture()
                    f.raw = f.drop_filter()
                    arg = ("Decimal(9,3)", nullable)
                    result = ("Decimal(35,3)", nullable) if fn == "sum" else arg
                    scope = {"0": ("Uint32", False), "1": arg, "3": ("Date", True)}
                    names = ("k", "x", "day")
                    root, scan = f.raw["operators"]
                    f.raw["catalog"]["tables"][0]["columns"] = [
                        {"name": name, "type": t, "nullable": n} for name, (t, n) in zip(names, scope.values())]
                    f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("day")})
                    scan["fields"]["columns"] = [{"id": k, "column_hex": hx(name)} for k, name in zip(scope, names)]
                    scan["type"] = row_type(scope)
                    root["fields"]["columns"][1]["id"] = "2"
                    window = f.wrap("Window", scope | {"2": result}, {
                        "frame": {"type": "Rows", "begin": "UnboundedPreceding", "begin_value": 0,
                                  "end": "UnboundedFollowing", "end_value": 0}, "partition": ["0", "3"], "order": [],
                        "functions": [{"output": "2", "kind": "Aggregate", "function": fn, "arguments": ["1"]}]})
                    composite = copy.deepcopy(f.raw)
                    window["type"] = None
                    self.assertEqual(self.verdict(composite, f.raw), "VERIFIED_BOUNDED")
                    window["fields"]["partition"].reverse()
                    self.assertEqual(self.verdict(composite, f.raw), "VERIFIED_BOUNDED")
                    window["fields"]["partition"] = []
                    self.assertEqual(self.verdict(composite, f.raw), "COUNTEREXAMPLE")
                    window["type"] = row_type(scope | {"2": (result[0], not nullable)})
                    with self.assertRaises(ValueError):
                        lower(f.raw)

    def test_identity_proves_and_dropped_filter_has_counterexample(self):
        fixture = Fixture(nullable=True)
        self.assertEqual(self.verdict(fixture.raw, fixture.raw), "VERIFIED_BOUNDED")
        self.assertEqual(self.verdict(fixture.raw, fixture.drop_filter()), "COUNTEREXAMPLE")

    def test_native_stage_corpus_counts_missing_queries_and_replays_every_root(self):
        from offline.corpus import load_corpus
        from offline.runner import Limits, run_corpus
        from offline.stage import import_stage

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            runs = root / "captures" / "q1.yql"
            queries = root / "queries"
            runs.mkdir(parents=True)
            queries.mkdir()
            for name in ("q1.yql", "q2.yql"):
                (queries / name).write_text("SELECT 1;")
            f = Fixture()
            boundaries = []
            for i, contents in enumerate((f.raw, f.raw, f.raw, f.drop_filter())):
                filename = f"native-structure-{i}.json"
                (runs / filename).write_text(json.dumps(contents))
                item = {"boundary": "Initial" if i < 2 else "Prefix", "root_count": 2, "root_ordinal": i % 2,
                        "result_count": 0, "result_ordinal": None, "native_structure": filename}
                if i >= 2:
                    item["completed_stage"] = "Pruning I"
                boundaries.append(item)
            (runs / "attempt.json").write_text(json.dumps({"query_path": "q1.yql", "requested_stage": "Pruning I",
                                                            "boundaries": boundaries, "query_mode": "data"}))
            corpus = root / "corpus"
            args = (corpus, runs.parent, queries, "suite", "Pruning I",
                    {"export_kind": "synthetic", "description": "Two synthetic native roots"})
            summary = import_stage(*args)
            self.assertEqual(summary["expected_queries"], 2)
            self.assertEqual(summary["captured_queries"], 1)
            self.assertEqual(set(summary["capture_gaps"]), {"q2.yql"})
            self.assertEqual(summary, import_stage(*args))
            for case in load_corpus(corpus)["cases"]:
                self.assertEqual(case["inputs"]["observation"], case["inputs"]["before"])
            replay = run_corpus(corpus, root / "results", Path(SOLVER), verifier_root=Path(__file__).resolve().parents[2],
                                limits=Limits(construction_ms=10_000, solver_ms=2000, wall_seconds=25, host_reserve_mib=1))
            self.assertEqual(replay["counts"], {"VERIFIED_BOUNDED": 1, "COUNTEREXAMPLE": 1})

    def test_explicit_rows_checks_each_bound_without_structural_or_native_identity(self):
        fixture = Fixture()
        with tempfile.TemporaryDirectory() as directory:
            left = Path(directory) / "before.json"
            right = Path(directory) / "after.json"
            left.write_text(json.dumps(fixture.raw))
            right.write_bytes(left.read_bytes())

            def audit(*args):
                output = io.StringIO()
                with redirect_stdout(output), redirect_stderr(output):
                    code = main(["verify", str(left), str(right), "--observation", str(left),
                                 "--explicit-rows", "--solver", SOLVER, *args])
                return code, json.loads(output.getvalue())

            with (mock.patch("native_adapter.constant_context.check_files", side_effect=AssertionError),
                  mock.patch("rbo_verifier.logical_proofs.LogicalComparison", side_effect=AssertionError)):
                code, doc = audit("--row-bounds", "2", "3")
                self.assertEqual(code, 0)
                self.assertEqual([r["row_bound"] for r in doc["results"]], [2, 3])
                for result in doc["results"]:
                    self.assertTrue(result["explicit_rows"])
                    self.assertEqual((result["status"], result["proof_method"]), ("VERIFIED_BOUNDED", "smt"))
                    self.assertTrue({"implied_by_row_bound", "solver_row_bound"}.isdisjoint(result))
                code, large = audit("--rows", str(10**18))
                self.assertEqual((code, large["status"]), (2, "UNSUPPORTED"))
                self.assertNotIn("proof_method", large)
                right.write_text(json.dumps(fixture.drop_filter()))
                code, changed = audit("--rows", "2")
                self.assertEqual((code, changed["status"]), (1, "COUNTEREXAMPLE"))
                self.assertIn("witness", changed)
                for extra in (("--via", str(left)), ("--search-scalar-witness",)):
                    self.assertEqual(audit(*extra)[1]["status"], "INVALID_ARGUMENT")

    def test_native_cli_reuses_archive_and_reports_digests(self):
        fixture = Fixture()
        with tempfile.TemporaryDirectory() as directory:
            initial, after = (Path(directory) / name for name in ("before.json", "after.json"))
            initial.write_text(json.dumps(fixture.raw))
            after.write_text(json.dumps(fixture.drop_filter()))
            output = io.StringIO()
            with redirect_stdout(output):
                code = main(["verify", str(initial), str(after), "--observation", str(initial), "--solver", SOLVER])
            self.assertEqual(code, 1)
            verdict = json.loads(output.getvalue())
            self.assertEqual(verdict["status"], "COUNTEREXAMPLE")
            self.assertEqual(verdict["observation_kind"], "bag")
            self.assertEqual(verdict["native_structure_sha256"]["observation"], hashlib.sha256(initial.read_bytes()).hexdigest())

    def test_packed_cross_join_preserves_empty_struct_multiplicity(self):
        def capture(*, cross, packed=False):
            f = Fixture()
            f.scope = {}
            f.raw["operators"].pop(1)  # Drop the predicate on the discarded fields.
            root, read = f.raw["operators"]
            root["children"] = [read["id"]]
            read["fields"]["columns"] = []
            read["type"] = row_type({})
            if cross:
                f.raw["operators"].append({**copy.deepcopy(read), "id": "right"})
                join = f.wrap("Join", {}, {"join_kind": "Cross", "keys": [], "predicates": [],
                                          "preserve_input_order": False}, extra_inputs=["right"])
                if packed:
                    tree = f.wrap("CBOTree", {}, {"tree_root": join["id"], "tree_nodes": [join["id"]]})
                    tree["children"] = join["children"]
            value = f.lambda_(lambda _: f.literal(1), data_type())
            f.wrap("Map", {"2": ("Int32", False)}, {"need_to_push": False,
                   "definitions": [{"output": "2", "expression": value}]})
            root["fields"]["columns"] = [{"id": "2", "label_hex": hx("constant")}]
            return lower(f.raw)

        one = parse_snapshot(capture(cross=False))
        pairs = parse_snapshot(capture(cross=True))
        snapshot = capture(cross=True, packed=True)
        packed = parse_snapshot(snapshot)
        for explicit in (False, True):
            for initial, status in ((pairs, "VERIFIED_BOUNDED"), (one, "COUNTEREXAMPLE")):
                # With two T rows the cross product emits four copies of 1.
                problem = build_transformation_pair_problem(
                    initial, packed, 2, 2000, observation_snapshot=initial, explicit_rows=explicit)
                self.assertEqual(solve(problem, SOLVER, 2, 2000).status, status)
        wrapper = next(n for n in snapshot["plan"]["nodes"] if n["op"] == "project" and not n["columns"])
        for op, ordered in (("project", False), ("logical_window", True)):
            wrapper.update(op=op, ordered=ordered)
            with self.assertRaisesRegex(SnapshotError, "empty projection"):
                parse_snapshot(snapshot)

    def test_packed_tree_and_passive_port(self):
        f = Fixture()
        initial = copy.deepcopy(f.raw)
        packed = f.wrap("CBOTree", f.scope, {"tree_root": "o1", "tree_nodes": ["o1"]})
        packed["children"] = ["o2"]
        f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("port")})
        port = f.wrap("Replicate", {"2": ("Int32", False), "3": ("Int32", False)},
                      {"index": 1, "rebindings": [{"id": "0", "value": "2"}, {"id": "1", "value": "3"}]})
        f.raw["operators"][0]["fields"]["columns"][0]["id"] = "2"
        f.raw["operators"][0]["fields"]["columns"][1]["id"] = "3"
        self.assertEqual(self.verdict(initial, f.raw), "VERIFIED_BOUNDED")
        # Before ComputeTypes, the packed root still defines the wrapper's row.
        packed["type"] = None
        self.assertEqual(self.verdict(initial, f.raw), "VERIFIED_BOUNDED")
        snapshot = lower(f.raw)
        wrapper = next(node for node in snapshot["plan"]["nodes"] if node["id"] == packed["id"])
        wrapper["columns"] = []
        with self.assertRaisesRegex(SnapshotError, "empty projection"):
            parse_snapshot(snapshot)
        packed["children"] = ["o1"]
        with self.assertRaisesRegex(AdapterError, "CBOTree boundary"):
            lower(f.raw)
        packed["children"] = ["o2"]
        port["fields"]["rebindings"].pop()
        with self.assertRaisesRegex(AdapterError, "unmaterialized"):
            lower(f.raw)

    def test_grouping_sets_duplicate_and_indicator(self):
        f = Fixture()
        for id_ in ("3", "4", "5"):
            f.raw["registry"].append({"id": id_, "alias_hex": "", "column_hex": hx(id_)})
        f.wrap("Aggregate", {"0": ("Int32", False), "2": ("Uint64", False)}, {
            "phase": "Undefined", "keys": ["0"], "pushed_to_olap": False, "distinct_all": False,
            "traits": [{"input": "1", "output": "2", "function": "count", "distinct": False, "unwrap": False}]})
        group = f.wrap("GroupingSets", {"3": ("Int32", True), "4": ("Uint64", False), "5": ("Uint64", False)},
                       {"sets": [["0"], [], []], "columns": [{"id": "3", "value": "0"}, {"id": "4", "value": "2"}],
                        "indicators": [{"id": "5", "value": "0"}]})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": n, "label_hex": hx(n)} for n in ("3", "4", "5")]
        before = copy.deepcopy(f.raw)
        group["fields"]["sets"].reverse()
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        group["fields"]["sets"].pop(0)
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_grouping_sets_require_a_template_even_after_pruning_all_outputs(self):
        f = Fixture()
        f.raw["operators"] = f.raw["operators"][:1]
        f.raw["operators"][0]["children"] = []
        f.raw["operators"][0]["fields"]["columns"] = []
        source = f.wrap("EmptySource", {}, {}, [{"role": "input", "root": None}])
        group = f.wrap("GroupingSets", {}, {"sets": [[], []], "columns": [], "indicators": []})
        for typed in (True, False):
            if not typed:
                # Main can lose both the template and all type annotations
                # at the same early pruning boundary.
                source["type"] = group["type"] = None
            with self.assertRaisesRegex(AdapterError, "GroupingSets requires an Aggregate template"):
                lower(f.raw)

    def test_grouping_sets_keep_occurrences_after_pruning_every_output(self):
        def capture(sets):
            f = Fixture()
            f.wrap("Aggregate", {"0": ("Int32", False)}, {
                "phase": "Undefined", "keys": ["0"], "pushed_to_olap": False, "distinct_all": False, "traits": []})
            f.wrap("GroupingSets", {}, {"sets": sets, "columns": [], "indicators": []})
            f.scope = {}
            unit = f.lambda_(lambda _: f.call("Void", [], data_type("Void")), data_type("Void"))
            f.wrap("Map", {"2": ("Void", False)}, {
                "definitions": [{"output": "2", "expression": unit}], "need_to_push": False})
            f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("count")})
            f.wrap("Aggregate", {"3": ("Uint64", False)}, {
                "phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False,
                "traits": [{"input": "2", "output": "3", "function": "count", "distinct": False, "unwrap": False}]})
            f.raw["operators"][0]["fields"]["columns"] = [{"id": "3", "label_hex": hx("count")}]
            return parse_snapshot(lower(f.raw))

        for key in ([], ["0"]):
            before = capture([key, [], key])
            for other, expected in (([[], key, key], "VERIFIED_BOUNDED"), ([key, []], "COUNTEREXAMPLE")):
                after = capture(other)
                for explicit in (False, True):
                    with self.subTest(key=key, other=other, explicit=explicit):
                        problem = build_transformation_pair_problem(
                            before, after, 2, 4000, observation_snapshot=before, explicit_rows=explicit)
                        self.assertEqual(solve(problem, SOLVER, 2, 4000).status, expected)

    def test_grouping_sets_keep_duplicate_empty_sets_without_measures(self):
        f = Fixture()
        f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("3")})
        f.wrap("Aggregate", {"0": ("Int32", False)}, {
            "phase": "Undefined", "keys": ["0"], "pushed_to_olap": False, "distinct_all": False, "traits": []})
        group = f.wrap("GroupingSets", {"2": ("Int32", True), "3": ("Uint64", False)}, {
            "sets": [["0"], [], []], "columns": [{"id": "2", "value": "0"}],
            "indicators": [{"id": "3", "value": "0"}]})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": n, "label_hex": hx(n)} for n in ("2", "3")]
        before = copy.deepcopy(f.raw)
        group["fields"]["sets"].reverse()
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        group["fields"]["sets"].pop(0)
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_rank_without_order_and_private_void_count(self):
        f = Fixture()
        window = f.wrap("Window", {**f.scope, "2": ("Uint64", False)}, {
            "functions": [{"function": "rank", "kind": "Native", "output": "2", "arguments": []}],
            "order": [], "partition": ["0"], "frame": {"type": "Rows", "begin": "UnboundedPreceding",
            "end": "CurrentRow", "begin_value": 0, "end_value": 0}})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("count")}]
        expected = copy.deepcopy(f.raw)
        one = f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", "1")], data_type("Uint64")), data_type("Uint64"))
        mapped = f.op(window["id"], "Map", window["children"], window["type"],
                      {"definitions": [{"output": "2", "expression": one}], "need_to_push": False}, [])
        f.raw["operators"][-1] = mapped
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        f.raw["operators"][-1]["fields"]["definitions"][0]["expression"] = f.lambda_(
            lambda _: f.call("Void", [], data_type("Void")), data_type("Void"))
        f.raw["operators"][-1]["type"] = row_type({**f.scope, "2": ("Void", False)})
        f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("count")})
        aggregate = f.wrap("Aggregate", {"3": ("Uint64", False)}, {
            "phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False,
            "traits": [{"input": "2", "output": "3", "function": "count", "distinct": False, "unwrap": False}]})
        f.raw["operators"][0]["fields"]["columns"][0]["id"] = "3"
        counted = copy.deepcopy(f.raw)
        aggregate["fields"]["traits"][0]["input"] = "0"
        # Remove the unused private carrier in the alternate plan.
        aggregate["children"] = ["o1"]
        f.raw["operators"].remove(mapped)
        self.assertEqual(self.verdict(counted, f.raw), "VERIFIED_BOUNDED")

    def test_membership_casts_and_nested_handler_binding_identity(self):
        f = Fixture(nullable=True)
        expected = copy.deepcopy(f.raw)
        def condition(row):
            param = f.call("Parameter", [f.expr("Atom", "$ignored"), f.descriptor("Int32", True)], data_type("Int32", True))
            value = f.member(row, "1")
            outer = f.expr("Argument", "v", annotation=data_type())
            inner = f.expr("Argument", "v", annotation=data_type())
            wide = f.call("Convert", [outer, f.descriptor("Int64")], data_type("Int64"))
            ten = f.call("Int64", [f.expr("Atom", "10")], data_type("Int64"))
            gt = f.call(">", [wide, ten], data_type("Bool"))
            options = f.expr("List")
            values = f.expr("List", children=[f.literal(10), f.literal(11)],
                            annotation={"kind": 2, "text": "Tuple<Int32,Int32>", "flags": 0})
            present = f.call("SqlIn", [values, inner, options], data_type("Bool"))
            either = f.call("If", [present, gt, gt], data_type("Bool"))
            def handler(arg, body):
                return f.expr("Lambda", children=[f.expr("Arguments", children=[arg]), body], annotation=data_type("Bool"))
            nested = f.call("IfPresent", [param, handler(inner, either), gt], data_type("Bool"))
            no = f.call("Bool", [f.expr("Atom", "false")], data_type("Bool"))
            return f.call("IfPresent", [value, handler(outer, nested), no], data_type("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(condition, data_type("Bool"))
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        next(expr for expr in f.expressions if expr["content_hex"] == hx("Int64") and expr["kind"] == "Callable")["children"] = [f.expr("Atom", "11")]
        self.assertEqual(self.verdict(expected, f.raw), "COUNTEREXAMPLE")

    def test_external_subplan_binding_is_scoped_to_filter(self):
        f = Fixture()
        before = copy.deepcopy(f.raw)
        # A separate scan occurrence of the same table is nonempty for every
        # present outer row. Narrowing that EXISTS to the empty set is visible.
        scan = copy.deepcopy(f.raw["operators"][2])
        scan["id"] = "sub"
        f.raw["operators"].append(scan)
        f.raw["subplans"] = [{"binding": "2", "root": "sub", "kind": 2, "tuple": [],
                              "dependencies": [], "result": None}]
        actual_input = dict(f.scope)
        f.scope["2"] = ("Bool", False)
        predicate = f.lambda_(lambda row: f.call("And", [
            f.call(">", [f.member(row, "1"), f.literal(10)], data_type("Bool")),
            f.member(row, "2")], data_type("Bool")), data_type("Bool"))
        f.raw["operators"][1]["expressions"][0]["root"] = predicate
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        f.scope = actual_input
        reject = f.lambda_(lambda _: f.call("Bool", [f.expr("Atom", "false")], data_type("Bool")), data_type("Bool"))
        f.raw["operators"].append(f.op("empty", "Filter", ["sub"], row_type(actual_input), {"partially_pushed_down": False},
                                      [{"role": "predicate", "root": reject}]))
        f.raw["subplans"][0]["root"] = "empty"
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_read_aliases_share_the_same_stored_value(self):
        f = Fixture()
        before = copy.deepcopy(f.raw)
        f.raw["registry"][2]["column_hex"] = hx("x")
        read = f.raw["operators"][2]
        read["fields"]["columns"].append({"id": "2", "column_hex": hx("x")})
        f.scope["2"] = f.scope["1"]
        read["type"] = f.raw["operators"][1]["type"] = row_type(f.scope)
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(lambda row: f.call(">", [
            f.member(row, "2"), f.literal(10)], data_type("Bool")), data_type("Bool"))
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        read["fields"]["columns"][-1]["column_hex"] = f.raw["registry"][2]["column_hex"] = hx("k")
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")

    def test_correlated_bindings_keep_local_and_outer_ids_distinct(self):
        for kind in ("exists", "scalar", "in"):
            with self.subTest(kind=kind):
                f = Fixture()
                before = copy.deepcopy(f.raw)
                outer = dict(f.scope)
                f.raw["registry"].extend({"id": iu, "alias_hex": "", "column_hex": hx(column)}
                                         for iu, column in (("3", "k"), ("4", "capture"), ("5", "count")))
                scan = copy.deepcopy(f.raw["operators"][2])
                scan.update(id="inner", type=row_type({"3": outer["0"]}))
                scan["fields"]["columns"] = [{"id": "3", "column_hex": hx("k")}]
                f.scope = {"3": outer["0"], "4": outer["0"]}
                bind = f.op("capture", "AddDependencies", ["inner"], row_type(f.scope),
                            {"dependencies": [{"local": "4", "outer": "0", "type": data_type()}]}, [])
                equality = f.lambda_(lambda row: f.call("==", [f.member(row, "3"), f.member(row, "4")],
                                                        data_type("Bool")), data_type("Bool"))
                filtered = f.op("matched", "Filter", ["capture"], row_type(f.scope), {"partially_pushed_down": False},
                                [{"role": "predicate", "root": equality}])
                f.raw["operators"].extend((scan, bind, filtered))
                is_scalar = kind == "scalar"
                if is_scalar:
                    f.raw["operators"].append(f.op("total", "Aggregate", ["matched"], row_type({"5": ("Uint64", False)}),
                        {"phase": "Undefined", "keys": [], "distinct_all": False, "pushed_to_olap": False,
                         "traits": [{"input": "3", "output": "5", "function": "count", "distinct": False, "unwrap": False}]}, []))
                f.raw["subplans"] = [{"binding": "2", "root": "total" if is_scalar else "matched",
                                      "kind": {"scalar": 0, "in": 1, "exists": 2}[kind], "dependencies": ["0"],
                                      "tuple": ["0"] if kind == "in" else [],
                                      "result": {"scalar": "5", "in": "4", "exists": None}[kind]}]
                f.scope = outer | {"2": ("Uint64", True) if is_scalar else ("Bool", False)}
                def predicate(row):
                    positive = f.member(row, "2")
                    if is_scalar:
                        zero = f.call("Uint64", [f.expr("Atom", "0")], data_type("Uint64"))
                        positive = f.call(">", [positive, zero], data_type("Bool", True))
                    return f.call("And", [f.call(">", [f.member(row, "1"), f.literal(10)], data_type("Bool")),
                                          positive], data_type("Bool", is_scalar))
                f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(predicate, data_type("Bool", is_scalar))
                self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
                bind["fields"]["dependencies"][0]["outer"] = "1"
                f.raw["subplans"][0]["dependencies"] = ["1"]
                self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")
                if kind == "in":
                    f.scope = {"3": outer["0"], "4": outer["0"]}
                    filtered["expressions"][0]["root"] = f.lambda_(
                        lambda _: f.call("Bool", [f.expr("Atom", "true")], data_type("Bool")), data_type("Bool"))
                    # The same rows qualify in both variants. Only the element
                    # supplied by each row changes from outer.x to inner.k.
                    stored = copy.deepcopy(f.raw)
                    stored["subplans"][0]["result"] = "3"
                    self.assertEqual(self.verdict(f.raw, stored), "COUNTEREXAMPLE")

    def test_temporal_arithmetic_uses_scaled_bounds_and_truncation(self):
        day = 86_400_000_000
        upper = 49_673 * day
        cases = [
            ("-", "Date", 1, "Interval", 1, "Date", 0, True),
            ("-", "Date", 0, "Interval", 1, "Date", None, True),
            ("+", "Interval", day, "Date", 49_672, "Date", None, True),
            ("-", "Datetime", 1, "Timestamp", 1_000_001, "Interval", -1, False),
            ("+", "Interval", upper - 1, "Interval", 1, "Interval", None, True),
        ]
        for operation, lhs, left, rhs, right, result, expected, nullable in cases:
            with self.subTest(operation=operation, left=left, right=right):
                f = Fixture()
                before = copy.deepcopy(f.raw)
                def check(row):
                    def literal(name, value):
                        return f.call(name, [f.expr("Atom", str(value))], data_type(name))
                    actual = f.call(operation, [literal(lhs, left), literal(rhs, right)], data_type(result, nullable))
                    if expected is None:
                        ok = f.call("Not", [f.call("Exists", [actual], data_type("Bool"))], data_type("Bool"))
                    else:
                        ok = f.call("IsNotDistinctFrom", [actual, literal(result, expected)], data_type("Bool"))
                    return f.call("And", [ok, f.call(">", [f.member(row, "1"), f.literal(10)], data_type("Bool"))],
                                  data_type("Bool"))
                f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(check, data_type("Bool"))
                self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
                self.assertEqual(self.verdict(f.drop_filter(), f.raw), "COUNTEREXAMPLE")

    def test_dependent_join_filter_uses_rebound_domain_and_bag_multiplicity(self):
        f = Fixture()
        outer = dict(f.scope)
        f.raw["registry"].extend({"id": iu, "alias_hex": "", "column_hex": hx(name)}
                                 for iu, name in (("3", "k"), ("4", "capture")))
        scan = copy.deepcopy(f.raw["operators"][2])
        scan.update(id="probe", type=row_type({"3": outer["0"]}))
        scan["fields"]["columns"] = [{"id": "3", "column_hex": hx("k")}]
        f.raw["operators"].append(scan)
        plain = copy.deepcopy(f.raw)
        join = f.wrap("Join", outer | {"3": outer["0"]}, {"keys": [{"left": "1", "right": "3", "equal_nulls": False}],
                      "predicates": [], "join_kind": "Inner", "preserve_input_order": False}, extra_inputs=["probe"])
        expected = f.raw
        f.raw = plain
        f.expressions = plain["expressions"]
        f.scope = {"3": outer["0"], "4": outer["1"]}
        f.raw["operators"].append(f.op("bind", "AddDependencies", ["probe"], row_type(f.scope),
                                       {"dependencies": [{"local": "4", "outer": "2", "type": data_type()}]}, []))
        predicate = f.lambda_(lambda row: f.call("==", [f.member(row, "3"), f.member(row, "4")], data_type("Bool")),
                              data_type("Bool"))
        f.raw["operators"].append(f.op("match", "Filter", ["bind"], row_type(f.scope), {"partially_pushed_down": False},
                                       [{"role": "predicate", "root": predicate}]))
        dependent = f.wrap("DependentJoin", outer | f.scope, {"dependencies": [{"outer": "2", "domain": "1"}]},
                           extra_inputs=["match"])
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        dependent["fields"]["dependencies"][0]["domain"] = "0"
        self.assertEqual(self.verdict(expected, f.raw), "COUNTEREXAMPLE")

    def test_dependent_keyless_aggregate_returns_a_row_for_an_empty_match(self):
        f = Fixture()
        outer = dict(f.scope)
        f.raw["registry"].extend({"id": iu, "alias_hex": "", "column_hex": hx(name)}
                                 for iu, name in (("3", "k"), ("4", "capture"), ("5", "count")))
        expected = f.raw
        zero = f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", "0")], data_type("Uint64")), data_type("Uint64"))
        f.wrap("Map", outer | {"5": ("Uint64", False)}, {"need_to_push": False, "definitions": [
            {"output": "5", "expression": zero}]})
        expected["operators"][0]["fields"]["columns"].append({"id": "5", "label_hex": hx("count")})

        f = Fixture()
        f.raw["registry"] = copy.deepcopy(expected["registry"])
        f.raw["operators"][0]["fields"]["columns"] = copy.deepcopy(expected["operators"][0]["fields"]["columns"])
        scan = copy.deepcopy(f.raw["operators"][2])
        scan.update(id="probe", type=row_type({"3": outer["0"]}))
        scan["fields"]["columns"] = [{"id": "3", "column_hex": hx("k")}]
        f.raw["operators"].append(scan)
        f.scope = {"3": outer["0"], "4": outer["1"]}
        f.raw["operators"].append(f.op("bind", "AddDependencies", ["probe"], row_type(f.scope),
            {"dependencies": [{"local": "4", "outer": "2", "type": data_type()}]}, []))
        def predicate(op, rhs):
            return f.lambda_(lambda row: f.call(op, [f.member(row, "3"), f.member(row, rhs)], data_type("Bool")),
                             data_type("Bool"))
        match = f.op("match", "Filter", ["bind"], row_type(f.scope), {"partially_pushed_down": False},
                     [{"role": "predicate", "root": predicate("<", "3")}])
        f.raw["operators"].append(match)
        f.raw["operators"].append(f.op("count", "Aggregate", ["match"], row_type({"5": ("Uint64", False)}),
            {"phase": "Undefined", "keys": [], "distinct_all": False, "pushed_to_olap": False,
             "traits": [{"function": "count", "input": "3", "output": "5", "distinct": False, "unwrap": False}]}, []))
        f.wrap("DependentJoin", outer | {"5": ("Uint64", False)}, {"dependencies": [{"outer": "2", "domain": "1"}]},
               extra_inputs=["count"])
        semantic = lower(f.raw)
        self.assertIn("lateral_apply", {n["op"] for n in semantic["plan"]["nodes"]})
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        match["expressions"][0]["root"] = predicate("==", "4")
        self.assertEqual(self.verdict(expected, f.raw), "COUNTEREXAMPLE")

    def test_split_decimal_avg_with_tuple_padding_and_alias(self):
        f = Fixture(nullable=True)
        f.raw = f.drop_filter()
        f.expressions = f.raw["expressions"]
        logical, pair = "Decimal(7,2)", "Tuple<Decimal(35,2),Uint64>"
        f.scope["1"] = logical, True
        f.raw["catalog"]["tables"][0]["columns"][1]["type"] = logical
        f.raw["operators"][1]["type"] = row_type(f.scope)
        f.raw["registry"].extend({"id": str(i), "alias_hex": "", "column_hex": hx(f"x{i}")} for i in range(3, 8))
        root = f.raw["operators"][0]
        root["fields"]["columns"] = [{"id": "7", "label_hex": hx("a")}]
        def aggregate(phase, fn, source, target):
            return {"phase": phase, "keys": [], "distinct_all": False, "pushed_to_olap": False,
                    "traits": [{"input": source, "output": target, "function": fn, "distinct": False, "unwrap": False}]}
        expected = copy.deepcopy(f.raw)
        expected["operators"].append(f.op("avg", "Aggregate", ["o2"], row_type({"7": (logical, True)}),
                                          aggregate("Undefined", "avg", "1", "7"), []))
        expected["operators"][0]["children"] = ["avg"]

        pair_type = {"kind": 8, "text": f"Optional<{pair}>", "flags": 0,
                     "item": {"kind": 2, "text": pair, "flags": 0}}
        def padded_row(names):
            result = row_type({n: (logical, True) if n != "4" else ("Uint64", False) for n in names})
            for field in result["item"]["items"]:
                if field["name_hex"] != hx("4"):
                    field["type"] = pair_type
            return result
        def descriptor(name, printed, children):
            return f.call(name, children, {"kind": 9, "text": f"Type<{printed}>", "flags": 0})
        def nothing(_):
            scalar = descriptor("DataType", "Decimal(35,2)", [f.expr("Atom", x) for x in ("Decimal", "35", "2")])
            count = descriptor("DataType", "Uint64", [f.expr("Atom", "Uint64")])
            tuple_desc = descriptor("TupleType", pair, [scalar, count])
            return f.call("Nothing", [descriptor("OptionalType", pair + "?", [tuple_desc])], pair_type)
        f.scope = {"4": ("Uint64", False)}
        pad = f.lambda_(nothing, pair_type)
        mapping = {"definitions": [], "need_to_push": False}
        f.raw["operators"].extend([
            f.op("partial", "Aggregate", ["o2"], row_type({"3": (logical, True)}), aggregate("Intermediate", "avg", "1", "3"), []),
            f.op("copy", "Map", ["partial"], row_type({"3": (logical, True)}), mapping, []),
            f.op("other", "Aggregate", ["o2"], row_type(f.scope), aggregate("Intermediate", "count", "1", "4"), []),
            f.op("pad", "Map", ["other"], padded_row(["4", "5"]), {**mapping, "definitions": [{"output": "5", "expression": pad}]}, []),
            f.op("union", "UnionAll", ["pad", "copy"], padded_row(["6"]), {"ordered": False, "columns": [
                {"output": "6", "inputs": ["5", "3"]}]}, []),
            f.op("final", "Aggregate", ["union"], padded_row(["7"]), aggregate("Final", "avg", "6", "7"), []),
        ])
        root["children"] = ["final"]
        self.assertEqual(self.verdict(expected, f.raw), "VERIFIED_BOUNDED")
        wrong = copy.deepcopy(f.raw)
        next(e for e in wrong["expressions"] if e["content_hex"] == hx("35"))["content_hex"] = hx("34")
        with self.assertRaisesRegex(AdapterError, "descriptor"):
            lower(wrong)

        # A filter on the partial branch can change the mean. Retain all
        # eight input slots in the comparison and check the returned row
        # independently: the filtered aggregate is NULL, the original isn't.
        f.scope = {"0": ("Int32", False), "1": (logical, True)}
        predicate = f.lambda_(lambda a: f.call(
            ">", [f.member(a, "0"), f.literal(10)], data_type("Bool"),
        ), data_type("Bool"))
        f.raw["operators"].append(f.op(
            "keep", "Filter", ["o2"], row_type(f.scope), {"partially_pushed_down": False},
            [{"role": "predicate", "root": predicate}],
        ))
        next(op for op in f.raw["operators"] if op["id"] == "partial")["children"] = ["keep"]
        before, after = parse_snapshot(lower(expected)), parse_snapshot(lower(f.raw))
        problem = build_transformation_pair_problem(before, after, 8, 5000, observation_snapshot=before)
        verdict = solve(problem, SOLVER, 8, 5000)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE")
        self.assertEqual(verdict.row_bound, 8)
        row, = verdict.witness["T"]
        self.assertLessEqual(row["k"], 10)
        self.assertIsNotNone(row["x"])

    def test_double_literal_cast_and_integral_average(self):
        f = Fixture()
        def floating_sum(row):
            number = f.call("Double", [f.expr("Atom", "-0.0")], data_type("Double"))
            converted = f.call("Convert", [f.member(row, "0"), f.expr("Atom", "Double")], data_type("Double"))
            return f.call("+", [number, converted], data_type("Double"))
        mapped = f.wrap("Map", f.scope | {"2": ("Double", False)}, {"need_to_push": False, "definitions": [
            {"output": "2", "expression": f.lambda_(floating_sum, data_type("Double"))}]})
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "2", "label_hex": hx("a")}]
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")
        expression = lower(f.raw)["plan"]["nodes"][-2]["columns"][-1]["expression"]
        self.assertEqual(expression["left"]["value"]["bits"], "8000000000000000")
        mapped.update(kind="Aggregate", native_kind=7, type=row_type({"2": ("Double", True)}),
                      fields={"phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False,
                              "traits": [{"input": "1", "output": "2", "function": "avg", "distinct": False, "unwrap": False}]})
        self.assertEqual(self.verdict(f.raw, f.raw), "VERIFIED_BOUNDED")

    def test_logical_sort_compares_visible_bags_only_for_a_nonbinding_limit(self):
        from unittest.mock import patch
        f = Fixture()
        def count(n):
            return f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", str(n))], data_type("Uint64")), data_type("Uint64"))
        order = [{"column": "0", "ascending": True, "nulls_first": False}]
        top = f.wrap("TopSort", f.scope, {"phase": "Undefined", "order": order}, [{"role": "limit", "root": count(3)}])
        before = copy.deepcopy(f.raw)
        with patch("rbo_verifier.relation.sort_family", side_effect=AssertionError("nonbinding visible ORDER BY")):
            self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        top["fields"]["order"][0]["ascending"] = False
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")
        top["fields"]["order"][0]["ascending"] = True
        top["expressions"][0]["root"] = count(0)
        empty = copy.deepcopy(f.raw)
        f.raw["operators"].remove(f.raw["operators"][1])
        top["children"] = ["o2"]
        self.assertEqual(self.verdict(empty, f.raw), "VERIFIED_BOUNDED")

    def test_parse_date_matches_minikql_numeric_field_widths(self):
        from native_adapter.scalars import Scalar, numeric_cast
        from datetime import date
        for spelling, expected in (("1999-2-01", date(1999, 2, 1)), ("2000-2-29", date(2000, 2, 29)),
                                    ("2001-02-29", None), ("1999-002-1", None), ("1999-2-1x", None)):
            literal = Scalar({"kind": "literal", "type": "String", "value": spelling}, "String", False)
            value = numeric_cast("SafeCast", literal, ("Date", True))
            if expected is None:
                self.assertEqual(value.expression, {"kind": "null", "type": "Date"})
            else:
                self.assertEqual(value.guaranteed_value["value"], (expected - date(1970, 1, 1)).days)

    def test_limit_top_sort_and_unannotated_offset(self):
        fixture = Fixture(nullable=True)
        def count(n):
            return fixture.lambda_(lambda _: fixture.call("Uint64", [fixture.expr("Atom", str(n))], None), None)
        one = count(1)
        order = [{"column": "1", "ascending": True, "nulls_first": False}]
        top = fixture.wrap("TopSort", fixture.scope, {"phase": "Undefined", "order": order},
                           [{"role": "limit", "root": one}])
        before = copy.deepcopy(fixture.raw)
        top.update(kind="Sort", expressions=[{"role": "limit", "root": None}])
        limit = fixture.wrap("Limit", fixture.scope, {"phase": "Undefined"},
                             [{"role": "count", "root": one}, {"role": "offset", "root": count(0)}])
        self.assertTrue(lower(before)["plan"]["nodes"][-2]["order"][0]["nulls_first"])
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")
        limit["expressions"][1]["root"] = one
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")

    def test_filtered_cross_join_keeps_nullable_residual(self):
        fixture = Fixture(nullable=True)
        right = copy.deepcopy(fixture.raw["operators"][2])
        right["id"] = "right"
        right["type"] = row_type({"2": ("Int32", False)})
        right["fields"]["columns"] = [{"id": "2", "column_hex": hx("k")}]
        fixture.raw["registry"][2]["column_hex"] = hx("k")
        fixture.raw["operators"].append(right)
        fixture.scope["2"] = ("Int32", False)
        predicate = fixture.lambda_(lambda arg: fixture.call(
            "==", [fixture.member(arg, "1"), fixture.member(arg, "2")], data_type("Bool", True)),
            data_type("Bool", True))
        join = fixture.wrap("Join", fixture.scope, {"join_kind": "Cross", "keys": [], "predicates": [predicate],
                            "preserve_input_order": False}, extra_inputs=["right"])
        before = copy.deepcopy(fixture.raw)
        join["fields"]["predicates"] = []
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")
        fixture.wrap("Filter", fixture.scope, {"partially_pushed_down": False},
                     [{"role": "predicate", "root": predicate}])
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")

    def test_semi_join_against_shared_scan(self):
        fixture = Fixture()
        fields = {"keys": [{"left": "0", "right": "0", "equal_nulls": False}], "predicates": [],
                  "join_kind": "LeftSemi", "preserve_input_order": False}
        before = copy.deepcopy(fixture.raw)
        fixture.wrap("Join", fixture.scope, fields, extra_inputs=["o2"])
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")
        fields["join_kind"] = "LeftOnly"
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")
        fields["preserve_input_order"] = True
        with self.assertRaisesRegex(AdapterError, "evaluation dependency"):
            lower(fixture.raw)

    def test_left_mark_requires_the_declared_boolean_and_exact_group_binding(self):
        f = Fixture(nullable=True)
        fields = {"join_kind": "LeftMark", "preserve_input_order": False, "predicates": [], "mark_output": "2",
                  "keys": [{"left": "0", "right": "0", "equal_nulls": False}],
                  "mark_keys": [{"left": "1", "right": "1", "equal_nulls": False}]}
        join = f.wrap("Join", {**f.scope, "2": ("Bool", True)}, fields, extra_inputs=["o2"])
        f.raw["operators"][0]["fields"]["columns"].append({"id": "2", "label_hex": hx("m")})
        marked = next(n for n in lower(f.raw)["plan"]["nodes"] if n["op"] == "mark_join")
        self.assertEqual((marked["output"], marked["keys"], marked["mark_keys"]),
                         ("2", fields["keys"], fields["mark_keys"]))
        join["type"] = row_type({**f.scope, "2": ("Bool", False)})
        with self.assertRaisesRegex(AdapterError, "mark join"):
            lower(f.raw)
        join["type"] = row_type({**f.scope, "2": ("Bool", True)})
        fields["mark_keys"][0]["equal_nulls"] = True
        with self.assertRaisesRegex((AdapterError, ValueError), "ordinary SQL equality"):
            lower(f.raw)

    def test_physical_decimal_mark_needs_a_block_join_and_keeps_the_wire_key_ordinary(self):
        f = Fixture(nullable=True)
        scope = {"0": ("Int32", False), "1": ("Decimal(10,0)", True)}
        key = {"left": "1", "right": "1", "equal_nulls": False}
        fields = {"join_kind": "LeftMark", "preserve_input_order": False, "predicates": [], "mark_output": "2",
                  "keys": [], "mark_keys": [key], "use_block_hash_join": True}
        join = f.wrap("Join", {**scope, "2": ("Bool", True)}, fields, extra_inputs=["o2"])
        reader = Lowerer(f.raw)
        reader.execution = {}
        self.assertEqual(reader.join(join, scope, scope)["mark_keys"], [key])
        fields["use_block_hash_join"] = False
        with self.assertRaisesRegex(AdapterError, "captured BlockHashJoin"):
            reader.join(join, scope, scope)
        fields["use_block_hash_join"] = True
        fields["mark_keys"] = [dict(key, equal_nan=True)]
        with self.assertRaises(AdapterError):
            reader.join(join, scope, scope)

    def test_unstaged_cbo_join_checks_routing_and_visible_order(self):
        f = Fixture(nullable=True)
        join = f.wrap("Join", f.scope, {"join_kind": "LeftSemi", "preserve_input_order": False, "predicates": [],
                      "keys": [{"left": "0", "right": "0", "equal_nulls": False}]}, extra_inputs=["o2"])
        order = [{"column": name, "ascending": True, "nulls_first": True} for name in f.scope]
        sort = f.wrap("Sort", f.scope, {"phase": "Undefined", "order": order}, [{"role": "limit", "root": None}])
        before = copy.deepcopy(f.raw)
        f.raw["logical_complete"] = False
        join.update(complete=False, physical_properties_present=True)
        for props in ({"join_algo": 3}, {"join_algo": 4}, {"join_algo": 4, "left_shuffle_by": ["0"], "right_shuffle_by": ["0"]}):
            join["unstaged_properties"] = props
            self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        join["fields"]["join_kind"] = "LeftOnly"
        self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")
        join["fields"]["join_kind"] = "LeftSemi"
        for props in ({"join_algo": 1}, {"join_algo": True}, {"join_algo": 3, "left_shuffle_by": ["0"]},
                      {"join_algo": 4, "left_shuffle_by": []}, {"join_algo": 4, "right_shuffle_by": ["1"]},
                      {"join_algo": 4, "order_enforcer": {}}, {"join_algo": 4, "stage_input_edges": [1, 2]}):
            with self.subTest(props=props), self.assertRaises(AdapterError):
                join["unstaged_properties"] = props
                lower(f.raw)
        del join["unstaged_properties"]
        with self.assertRaisesRegex(AdapterError, "incomplete native Join"):
            lower(f.raw)
        join["unstaged_properties"] = {"join_algo": 3}
        join["fields"]["keys"][0]["equal_nulls"] = True
        with self.assertRaisesRegex(AdapterError, "enabled BlockHashJoin"):
            lower(f.raw)
        join["fields"]["keys"][0]["equal_nulls"] = False
        sort["fields"]["order"] = order[:1]
        # A visible sort key admits the full language of peer orders.
        # When it is hidden the independent uniqueness test still applies.
        lower(f.raw)
        outputs = f.raw["operators"][0]["fields"]
        key, value = outputs["columns"]
        outputs["columns"] = [value]
        with self.assertRaisesRegex(AdapterError, "visible result"):
            lower(f.raw)
        table = f.raw["catalog"]["tables"][0]
        table["unique_keys"] = [{"columns": ["k"], "nulls_distinct": True}]
        lower(f.raw)
        table["unique_keys"] = [{"columns": ["x"], "nulls_distinct": True}]
        sort["fields"]["order"] = order[1:]
        outputs["columns"] = [key]
        with self.assertRaisesRegex(AdapterError, "visible result"):
            lower(f.raw)
        table["unique_keys"][0]["nulls_distinct"] = False
        lower(f.raw)
        sort["fields"]["order"] = order
        with self.assertRaisesRegex(AdapterError, "incomplete native Join"):
            Lowerer(f.raw, endpoint=True).run()

    @staticmethod
    def guarded_join(*, position=None, function="rownumber", partition="1"):
        f = Fixture(nullable=True)
        f.raw = f.drop_filter()
        f.expressions = f.raw["expressions"]
        table = f.raw["catalog"]["tables"][0]
        f.scope["0"] = ("Uint64", False)
        table["columns"][0]["type"] = "Uint64"
        f.raw["operators"][1]["type"] = row_type(f.scope)
        if position is None:
            table["unique_keys"] = [{"columns": ["x"], "nulls_distinct": False}]
        join = f.wrap("Join", f.scope, {"join_kind": "LeftSemi", "preserve_input_order": False, "predicates": [],
                      "keys": [{"left": "0", "right": "0", "equal_nulls": False}]}, extra_inputs=["o2"])
        if position is not None:
            f.raw["registry"].append({"id": "4", "alias_hex": "", "column_hex": hx("rn")})
            f.scope["4"] = ("Uint64", False)
            f.wrap("Window", f.scope, {"frame": {"type": "Rows", "begin": "UnboundedPreceding",
                   "begin_value": 0, "end": "CurrentRow", "end_value": 0}, "partition": [partition],
                   "order": [{"column": name, "ascending": True, "nulls_first": True}
                             for name in ("0", "1") if name != partition],
                   "functions": [{"kind": "Native", "function": function, "output": "4", "arguments": []}]})
            cap = f.call("Uint64", [f.expr("Atom", str(position))], data_type("Uint64"))
            keep = f.lambda_(lambda row: f.call("<=", [f.member(row, "4"), cap], data_type("Bool")), data_type("Bool"))
            f.wrap("Filter", f.scope, {"partially_pushed_down": False}, [{"role": "predicate", "root": keep}])
        f.scope = {"1": f.scope["1"], "2": ("Uint64", False)}
        group = f.wrap("Aggregate", f.scope, {"phase": "Undefined", "keys": ["1"], "pushed_to_olap": False,
                       "distinct_all": False, "traits": [{"input": "0", "output": "2", "function": "count",
                                                          "distinct": False, "unwrap": False}]})
        f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("checked")})
        def guarded(row):
            one = f.call("Uint64", [f.expr("Atom", "1")], data_type("Uint64"))
            valid = f.call("<=", [f.member(row, "2"), one], data_type("Bool"))
            message = f.call("String", [f.expr("Atom", "Scalar subquery returned more than one row")], data_type("String"))
            return f.call("Ensure", [f.member(row, "1"), valid, message], data_type(*f.scope["1"]))
        ensure = f.lambda_(guarded, data_type(*f.scope["1"]))
        f.scope["3"] = f.scope["1"]
        f.wrap("Map", f.scope, {"need_to_push": False, "definitions": [{"output": "3", "expression": ensure}]})
        f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [{"column": "3", "ascending": True, "nulls_first": True}]},
               [{"role": "limit", "root": None}])
        f.raw["operators"][0]["fields"]["columns"] = [{"id": "3", "label_hex": hx("checked")}]
        before = copy.deepcopy(f.raw)
        join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
        f.raw["logical_complete"] = False
        return before, f, table, group

    def test_unstaged_join_checks_the_count_named_by_a_scalar_guard(self):
        before, f, table, group = self.guarded_join()
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        # A nullable SQL-unique key can admit two NULLs in the same group.
        table["unique_keys"][0]["nulls_distinct"] = True
        with self.assertRaisesRegex(AdapterError, "unreviewed evaluation"):
            lower(f.raw)
        table["unique_keys"][0]["nulls_distinct"] = False
        # A single input row can still have an arbitrary Uint64 value.
        group["fields"]["traits"][0]["function"] = "min"
        with self.assertRaisesRegex(AdapterError, "unreviewed evaluation"):
            lower(f.raw)

    @staticmethod
    def check_native_pair(observation, first, second, *extra):
        with tempfile.TemporaryDirectory() as directory:
            left, right, anchor = (Path(directory) / n for n in ("left", "right", "anchor"))
            anchor.write_text(json.dumps(observation))
            left.write_text(json.dumps(first))
            right.write_text(json.dumps(second))
            with redirect_stdout(io.StringIO()) as out, redirect_stderr(out):
                main(["verify", str(left), str(right), "--observation", str(anchor), "--solver", SOLVER, *extra])
            return json.loads(out.getvalue())

    def test_unstaged_join_rechecks_single_position_and_capacity_per_bound(self):
        before, after, _, _ = self.guarded_join(position=1)
        with self.assertRaisesRegex(AdapterError, "scalar COUNT guard"):
            lower(after.raw)

        def check(first, second, *extra):
            return self.check_native_pair(before, first, second, *extra)

        receipt = check(before, after.raw, "--row-bounds", "2", str(2**64 - 1), str(2**64))
        self.assertEqual({r["row_bound"]: r["status"] for r in receipt["results"]},
                         {2: "VERIFIED_BOUNDED", 2**64 - 1: "VERIFIED_BOUNDED", 2**64: "UNSUPPORTED"})
        overflow, = (r for r in receipt["results"] if r["row_bound"] == 2**64)
        self.assertIn(str(2**64 - 1), overflow["reason"])
        explicit = ("--rows", "2", "--explicit-rows")
        self.assertEqual(check(before, after.raw, *explicit)["status"], "VERIFIED_BOUNDED")
        for change in ({"position": 2}, {"position": 1, "function": "rank"}, {"position": 1, "partition": "0"}):
            with self.subTest(change=change):
                _, other, _, _ = self.guarded_join(**change)
                for pair in ((after.raw, other.raw), (other.raw, after.raw)):
                    blocked = check(*pair, *explicit)
                    self.assertEqual(blocked["status"], "UNSUPPORTED")
                    self.assertIn("scalar COUNT guard", blocked["reason"])
                self.assertEqual(check(before, other.raw, "--rows", "1", "--explicit-rows")["status"],
                                 "VERIFIED_BOUNDED")

    @staticmethod
    def sorted_join(*, limited):
        f = Fixture()
        join = f.wrap("Join", f.scope, {"join_kind": "LeftSemi", "preserve_input_order": False, "predicates": [],
                      "keys": [{"left": "0", "right": "0", "equal_nulls": False}]}, extra_inputs=["o2"])
        order = [{"column": "0", "ascending": True, "nulls_first": True}]
        count = f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", "1")], None), None) if limited else None
        f.wrap("TopSort" if limited else "Sort", f.scope, {"phase": "Undefined", "order": order},
               [{"role": "limit", "root": count}])
        before = copy.deepcopy(f.raw)
        f.raw["logical_complete"] = False
        join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
        return before, f, order

    def test_unstaged_join_preserves_all_visible_peer_choices(self):
        for limited in (False, True):
            with self.subTest(limited=limited):
                before, after, order = self.sorted_join(limited=limited)
                for left, right in ((before, after.raw), (after.raw, before)):
                    verdict = self.check_native_pair(before, left, right, "--rows", str(10**18))
                    self.assertEqual(verdict["status"], "VERIFIED_BOUNDED")
                    self.assertEqual(verdict["observation_kind"], "sequence")
                    explicit = self.check_native_pair(before, left, right, "--rows", "2", "--explicit-rows")
                    self.assertEqual(explicit["status"], "VERIFIED_BOUNDED")
                    self.assertEqual(explicit["proof_method"], "smt")
                order[0].update(ascending=False, nulls_first=False)
                for extra in ((), ("--explicit-rows",)):
                    changed = self.check_native_pair(before, before, after.raw, "--rows", "2", *extra)
                    self.assertEqual(changed["status"], "COUNTEREXAMPLE")

    def test_unstaged_join_rechecks_hidden_ties_at_each_bound_and_each_endpoint(self):
        for limited in (False, True):
            with self.subTest(limited=limited):
                before, after, order = self.sorted_join(limited=limited)
                for raw in (before, after.raw):
                    raw["operators"][0]["fields"]["columns"].pop(0)

                def check(*extra):
                    return self.check_native_pair(before, before, after.raw, *extra)

                with self.assertRaisesRegex(AdapterError, "visible result"):
                    lower(after.raw)
                runs = check("--row-bounds", "1", "2")["results"]
                self.assertEqual({r["row_bound"]: r["status"] for r in runs},
                                 {1: "VERIFIED_BOUNDED", 2: "UNSUPPORTED"})
                blocked = self.check_native_pair(before, after.raw, before, "--rows", "2", "--explicit-rows")
                self.assertEqual(blocked["status"], "UNSUPPORTED")
                self.assertIn("visible result", blocked["reason"])
                self.assertIn("per key", blocked["reason"])
                explicit = ("--rows", "2", "--explicit-rows", "--max-key-rows")
                self.assertEqual(check(*explicit, "T:x=1")["status"], "UNSUPPORTED")
                self.assertEqual(check(*explicit, "T:k=1")["status"], "VERIFIED_BOUNDED")
                order[0].update(ascending=False, nulls_first=False)
                self.assertEqual(check(*explicit, "T:k=1")["status"], "COUNTEREXAMPLE")

    def test_unstaged_top_sort_cannot_hide_a_later_filter_or_an_earlier_slice(self):
        for limited in (False, True):
            _, f, _ = self.sorted_join(limited=limited)
            f.raw["operators"][0]["fields"]["columns"].pop()  # only k is visible
            lower(f.raw)
            predicate = f.lambda_(lambda row: f.call(">", [f.member(row, "1"), f.literal(50)], data_type("Bool")),
                                  data_type("Bool"))
            f.wrap("Filter", f.scope, {"partially_pushed_down": False}, [{"role": "predicate", "root": predicate}])
            if not limited:
                lower(f.raw)  # all peers reach the filter
                continue
            with self.assertRaisesRegex(AdapterError, "visible result"):
                lower(f.raw)
            f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [
                {"column": k, "ascending": True, "nulls_first": True} for k in f.scope]}, [{"role": "limit", "root": None}])
            with self.assertRaisesRegex(AdapterError, "unreviewed evaluation"):
                lower(f.raw)

    def test_unstaged_join_checks_which_rows_can_exchange_numbers(self):
        f = Fixture(nullable=True)
        f.raw = f.drop_filter()
        join = f.wrap("Join", f.scope, {"join_kind": "LeftSemi", "preserve_input_order": False, "predicates": [],
                      "keys": [{"left": "0", "right": "0", "equal_nulls": False}]}, extra_inputs=["o2"])
        f.scope["2"] = ("Uint64", False)
        window = f.wrap("Window", f.scope, {"frame": {"type": "Rows", "begin": "UnboundedPreceding",
                        "begin_value": 0, "end": "CurrentRow", "end_value": 0}, "partition": ["1"],
                        "order": [{"column": "0", "ascending": True, "nulls_first": True}],
                        "functions": [{"kind": "Native", "function": "rownumber", "output": "2", "arguments": []}]})
        f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [
            {"column": k, "ascending": True, "nulls_first": True} for k in f.scope]}, [{"role": "limit", "root": None}])
        f.raw["operators"][0]["fields"]["columns"].append({"id": "2", "label_hex": hx("number")})
        before = copy.deepcopy(f.raw)
        join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
        f.raw["logical_complete"] = False
        self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
        window["fields"]["partition"] = []
        with self.assertRaisesRegex(AdapterError, "unreviewed evaluation"):
            lower(f.raw)
        table = f.raw["catalog"]["tables"][0]
        table["unique_keys"] = [{"columns": ["k"], "nulls_distinct": True}]
        lower(f.raw)
        table["unique_keys"] = []
        window["fields"]["functions"][0]["function"] = "rank"
        lower(f.raw)

    def test_unstaged_null_equal_keys_need_the_captured_setting(self):
        f = Fixture(nullable=True)
        # Keep rows with NULL x available to both sides of the self semijoin.
        f.raw["operators"][1]["expressions"][0]["root"] = f.lambda_(lambda arg: f.call(
            ">", [f.member(arg, "0"), f.literal(10)], data_type("Bool")), data_type("Bool"))
        keys = [{"left": k, "right": k, "equal_nulls": k == "1"} for k in f.scope]
        join = f.wrap("Join", f.scope, {"join_kind": "LeftSemi", "predicates": [], "keys": keys,
                      "preserve_input_order": False}, extra_inputs=["o2"])
        f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [
            {"column": k, "ascending": True, "nulls_first": True} for k in f.scope]}, [{"role": "limit", "root": None}])
        before = copy.deepcopy(f.raw)
        f.raw["logical_complete"] = False
        join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
        f.raw["join_settings"] = {"use_block_hash_join": True}
        for algo in (3, 4):
            join["unstaged_properties"]["join_algo"] = algo
            self.assertEqual(self.verdict(before, f.raw), "VERIFIED_BOUNDED")
            keys[0]["equal_nulls"], keys[1]["equal_nulls"] = True, False
            self.assertEqual(self.verdict(before, f.raw), "COUNTEREXAMPLE")
            keys[0]["equal_nulls"], keys[1]["equal_nulls"] = False, True
        f.raw["join_settings"]["use_block_hash_join"] = False
        with self.assertRaisesRegex(AdapterError, "enabled BlockHashJoin"):
            lower(f.raw)
        for setting in ({"use_block_hash_join": 1}, {}, {"use_block_hash_join": True, "other": True}):
            f.raw["join_settings"] = setting
            with self.assertRaises(AdapterError):
                lower(f.raw)
        before["join_settings"] = {"use_block_hash_join": True}
        with self.assertRaisesRegex(AdapterError, "unstaged join algorithm"):
            lower(before)

    def test_unstaged_join_context_requires_a_native_certificate(self):
        def fixture(folded):
            f = Fixture(nullable=True)
            threshold = next(n for n in f.expressions if n["content_hex"] == hx(">"))
            threshold["children"][1] = f.literal(10) if folded else f.call("+", [f.literal(7), f.literal(3)], data_type())
            join = f.wrap("Join", f.scope, {"join_kind": "LeftSemi", "preserve_input_order": False, "predicates": [],
                          "keys": [{"left": "1", "right": "1", "equal_nulls": True}]}, extra_inputs=["o2"])
            join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
            f.raw["logical_complete"] = False
            return f.raw, join

        with tempfile.TemporaryDirectory() as directory:
            before, after, anchor = (Path(directory) / n for n in ("before", "after", "anchor"))
            original, _ = fixture(False)
            changed, join = fixture(True)
            before.write_text(json.dumps(original))
            anchor.write_text(json.dumps(Fixture(nullable=True).raw))

            def check(right, *extra, observation=anchor):
                after.write_text(json.dumps(right))
                output = io.StringIO()
                with redirect_stdout(output), redirect_stderr(output):
                    main(["verify", str(before), str(after), "--observation", str(observation), "--solver", SOLVER, *extra])
                return json.loads(output.getvalue())

            receipt = check(original, "--row-bounds", "2", str(10**18))
            self.assertEqual([r["proof_method"] for r in receipt["results"]], ["native_archive_identity"] * 2)
            self.assertEqual(check(changed)["proof_method"], "native_expression_congruence")
            self.assertEqual(check(original, "--diagnose-nonempty-output")["status"], "UNSUPPORTED")
            self.assertEqual(check(original, observation=before)["status"], "UNSUPPORTED")
            join["unstaged_properties"]["join_algo"] = 4
            self.assertEqual(check(changed, "--search-scalar-witness")["status"], "UNSUPPORTED")
            join["unstaged_properties"]["join_algo"] = 3
            join["fields"]["keys"][0]["equal_nulls"] = False
            self.assertEqual(check(changed)["status"], "UNSUPPORTED")
            del original["operators"][-1]["unstaged_properties"]
            before.write_text(json.dumps(original))
            self.assertEqual(check(original)["status"], "UNSUPPORTED")

    def test_unstaged_join_sort_key_needs_at_most_one_partner(self):
        f = Fixture()
        f.raw["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
        right = copy.deepcopy(f.raw["operators"][2])
        right.update(id="right", type=row_type({"2": ("Int32", False), "3": ("Int32", False)}))
        right["fields"]["columns"] = [{"id": "2", "column_hex": hx("k")}, {"id": "3", "column_hex": hx("x")}]
        f.raw["registry"][2]["column_hex"] = hx("k")
        f.raw["registry"].append({"id": "3", "alias_hex": hx("r"), "column_hex": hx("x")})
        f.raw["operators"].append(right)
        scope = f.scope | {"2": ("Int32", False), "3": ("Int32", False)}
        fields = {"join_kind": "Inner", "preserve_input_order": False, "predicates": [],
                  "keys": [{"left": "0", "right": "2", "equal_nulls": False}]}
        join = f.wrap("Join", scope, fields, extra_inputs=["right"])
        join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
        f.raw["logical_complete"] = False
        f.wrap("Sort", scope, {"phase": "Undefined", "order": [{"column": "0", "ascending": True, "nulls_first": True}]},
               [{"role": "limit", "root": None}])
        outputs = f.raw["operators"][0]["fields"]
        outputs["columns"] = [{"id": "2", "label_hex": hx("k")}]
        lower(f.raw)
        # Two equal right.x values can join to one left row and expose two
        # different right.k values within a terminal sort tie.
        fields["keys"][0]["right"] = "3"
        with self.assertRaisesRegex(AdapterError, "visible result"):
            lower(f.raw)
        # A many-to-many self-join can repeat each input key, but not a pair
        # of input keys. Keep different payloads visible inside potential ties.
        fields["keys"][0]["left"] = "1"
        outputs["columns"] = [{"id": k, "label_hex": hx(k)} for k in ("1", "3")]
        order = f.raw["operators"][-1]["fields"]["order"]
        order.append({"column": "2", "ascending": True, "nulls_first": True})
        lower(f.raw)
        order.pop(0)
        with self.assertRaisesRegex(AdapterError, "visible result"):
            lower(f.raw)

    def test_union_multiplicity_and_grouping(self):
        fixture = Fixture()
        before = copy.deepcopy(fixture.raw)
        union = fixture.wrap("UnionAll", fixture.scope, {"columns": [
            {"output": name, "inputs": [name, name]} for name in fixture.scope], "ordered": False},
            extra_inputs=["o1"])
        duplicated = copy.deepcopy(fixture.raw)
        union["type"] = None
        self.assertEqual(lower(duplicated), lower(fixture.raw))
        self.assertEqual(self.verdict(before, duplicated), "COUNTEREXAMPLE")
        fixture.wrap("Aggregate", fixture.scope, {"phase": "Undefined", "distinct_all": False,
                     "pushed_to_olap": False, "keys": list(fixture.scope), "traits": []})
        once = Fixture()
        once.wrap("Aggregate", once.scope, {"phase": "Undefined", "distinct_all": False,
                  "pushed_to_olap": False, "keys": list(once.scope), "traits": []})
        self.assertEqual(self.verdict(once.raw, fixture.raw), "VERIFIED_BOUNDED")

    def test_native_remainder_and_division_agree_at_zero_but_differ_at_two(self):
        def plan(op, divisor):
            fixture = Fixture()
            def predicate(arg):
                value = fixture.call(op, [fixture.member(arg, "0"), fixture.literal(divisor)], data_type("Int32", True))
                key = fixture.call("Coalesce", [value, fixture.literal(0)], data_type())
                return fixture.call("==", [key, fixture.literal(1)], data_type("Bool"))
            fixture.raw["operators"][1]["expressions"][0]["root"] = fixture.lambda_(predicate, data_type("Bool"))
            return fixture.raw

        self.assertEqual(self.verdict(plan("%", 2), plan("/", 2)), "COUNTEREXAMPLE")
        self.assertEqual(self.verdict(plan("%", 0), plan("/", 0)), "VERIFIED_BOUNDED")
        malformed = plan("%", 2)
        next(n for n in malformed["expressions"] if n["content_hex"] == hx("%"))["type"] = data_type()
        with self.assertRaisesRegex(AdapterError, "result annotation"):
            lower(malformed)

    def test_optional_division_and_decimal_literal_rounding(self):
        fixture = Fixture()
        def predicate(arg):
            positive = fixture.call(">", [fixture.member(arg, "1"), fixture.literal(10)], data_type("Bool"))
            divided = fixture.call("/", [fixture.member(arg, "0"), fixture.literal(0)], data_type("Int32", True))
            zero = fixture.call("Coalesce", [divided, fixture.literal(0)], data_type())
            equal = fixture.call("==", [zero, fixture.literal(0)], data_type("Bool"))
            def value(text):
                return fixture.call("Decimal", [fixture.expr("Atom", s) for s in (text, "5", "2")],
                                    data_type("Decimal(5,2)"))
            tie = fixture.call("==", [value("1.235"), value("1.24")], data_type("Bool"))
            return fixture.call("And", [positive, equal, tie], data_type("Bool"))
        before = copy.deepcopy(fixture.raw)
        fixture.raw["operators"][1]["expressions"][0]["root"] = fixture.lambda_(predicate, data_type("Bool"))
        self.assertEqual(self.verdict(before, fixture.raw), "VERIFIED_BOUNDED")
        next(n for n in fixture.expressions if n["content_hex"] == hx("1.24"))["content_hex"] = hx("1.23")
        self.assertEqual(self.verdict(before, fixture.raw), "COUNTEREXAMPLE")

    def test_xor_extension_matches_boolean_inequality_and_detects_or_mutation(self):
        fixture = Fixture()
        predicate = fixture.lambda_(lambda arg: fixture.call("Xor", [
            fixture.call(">", [fixture.member(arg, "1"), fixture.literal(10)], data_type("Bool")),
            fixture.call(">", [fixture.member(arg, "0"), fixture.literal(10)], data_type("Bool")),
        ], data_type("Bool")), result_type=data_type("Bool"))
        fixture.raw["operators"][1]["expressions"][0]["root"] = predicate
        expected = copy.deepcopy(fixture.raw)
        next(n for n in expected["expressions"] if n["content_hex"] == hx("Xor"))["content_hex"] = hx("!=")
        self.assertEqual(self.verdict(fixture.raw, expected), "VERIFIED_BOUNDED")
        changed = copy.deepcopy(fixture.raw)
        next(n for n in changed["expressions"] if n["content_hex"] == hx("Xor"))["content_hex"] = hx("Or")
        self.assertEqual(self.verdict(fixture.raw, changed), "COUNTEREXAMPLE")


if __name__ == "__main__":
    unittest.main()
