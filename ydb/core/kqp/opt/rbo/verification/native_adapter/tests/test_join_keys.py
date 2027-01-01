"""Join key comparison, result payload and routing are distinct obligations."""

import copy
import os
import unittest

from native_adapter import AdapterError
from native_adapter.lower import Lowerer
from native_adapter.scalars import DEFAULT_SCALAR_HANDLERS, Scalar, numeric_cast
from native_adapter.tests.test_adapter import Fixture, data_type, hx, row_type, solve_pair
from rbo_verifier import decimal, floating, smt
from rbo_verifier.ir import DECIMAL_PEER_COMPARISON, SnapshotError, parse_snapshot
from rbo_verifier.scalar import Encoder, Value
from rbo_verifier.snapshot_reader import parse_expression
from rbo_verifier.types import (
    DATE_TIME_BOUNDS, INTEGER_TYPES, MICROS_PER_UNIT, TEMPORAL_LAYOUTS, integer_bounds, temporal_peers,
)


def join_plan(left_type="Int64", right_type="Double", *, nullable=True):
    """Two reads with distinct bindings and a stored, unconverted id key."""
    example = Fixture()
    raw = example.raw
    root, _, read = raw["operators"]
    raw.update(unordered_result=True, registry=[], expressions=[])
    raw["catalog"]["tables"] = []

    def source(name, dtype, start):
        scan = copy.deepcopy(read)
        columns = [(str(start), "id", "Int32", False), (str(start + 1), "v", dtype, nullable)]
        types = {iu: (t, opt) for iu, _, t, opt in columns}
        scan.update(id=name, type=row_type(types))
        scan["fields"].update(table_identity=name, columns=[dict(id=i, column_hex=hx(k)) for i, k, _, _ in columns])
        raw["registry"].extend(dict(id=i, alias_hex=hx(name), column_hex=hx(k)) for i, k, _, _ in columns)
        schema = [dict(name=k, type=t, nullable=opt) for _, k, t, opt in columns]
        raw["catalog"]["tables"].append(dict(name=name, columns=schema, unique_keys=[]))
        return scan, types

    left, a = source("L", left_type, 0)
    right, b = source("R", right_type, 2)
    keys = [dict(left="0", right="2", equal_nulls=False), dict(left="1", right="3", equal_nulls=False)]
    fields = dict(keys=keys, predicates=[], join_kind="Inner", preserve_input_order=False)
    join = example.op("o1", "Join", ["L", "R"], row_type({**a, **b}), fields, [])
    raw["operators"] = [root, join, left, right]
    return raw, join, a, b


def assign(raw, join, algorithm, **props):
    raw.update(logical_complete=False, join_settings={"use_block_hash_join": True})
    join.update(complete=False, physical_properties_present=True, unstaged_properties=dict(join_algo=algorithm, **props))


def captured_key_join(lhs, rhs, null_safe, *, materialized):
    """Keep the original right payload when remapping the join key."""
    raw, join, left, right = join_plan(lhs, rhs)
    join["fields"]["join_kind"] = "Left"
    join["fields"]["keys"][1]["equal_nulls"] = null_safe
    raw["operators"][0]["fields"]["columns"].append({"id": "3", "label_hex": hx("match")})
    if materialized:
        f = Fixture()
        f.expressions, f.scope = raw["expressions"], right
        dtype = data_type(lhs, True)
        cast = f.lambda_(lambda row: f.call("StrictCast", [f.member(row, "3"), f.descriptor(lhs, True)], dtype), dtype)
        raw["registry"].append(dict(id="4", alias_hex=hx("R"), column_hex=hx("key")))
        right = {**right, "4": (lhs, True)}
        raw["operators"].append(f.op("map", "Map", ["R"], row_type(right),
                                     {"definitions": [{"output": "4", "expression": cast}], "need_to_push": False}, []))
        join["children"][1] = "map"
        join["fields"]["keys"][1]["right"] = "4"
    join["type"] = row_type({**left, **{k: (t, True) for k, (t, _) in right.items()}})
    return raw


def correlated_join(lhs, rhs, *, anti=False, safe=False):
    """Compare a correlated WHERE test to moving it into a semi/anti join key."""
    after, join, left, right = join_plan(lhs, rhs)
    join["fields"].update(join_kind="LeftOnly" if anti else "LeftSemi",
                          keys=[dict(left="1", right="3", equal_nulls=safe)])
    join["type"] = row_type(left)
    after["operators"][0]["fields"]["columns"] = after["operators"][0]["fields"]["columns"][:1]

    f = Fixture()
    before = copy.deepcopy(after)
    f.expressions = before["expressions"]
    before["registry"].extend({"id": iu, "alias_hex": "", "column_hex": hx(column)}
                              for iu, column in (("4", "outer"), ("5", "found")))
    f.scope = right | {"4": left["1"]}
    capture = f.op("capture", "AddDependencies", ["R"], row_type(f.scope),
                   {"dependencies": [dict(local="4", outer="1", type=data_type(*left["1"]))]}, [])
    result = data_type("Bool", not safe)
    predicate = f.lambda_(lambda row: f.call("IsNotDistinctFrom" if safe else "==",
                                              [f.member(row, "4"), f.member(row, "3")], result), result)
    match = f.op("match", "Filter", ["capture"], row_type(f.scope),
                 {"partially_pushed_down": False}, [{"role": "predicate", "root": predicate}])
    f.scope = left | {"5": ("Bool", False)}

    def test(row):
        hit = f.member(row, "5")
        return f.call("Not", [hit], data_type("Bool")) if anti else hit

    before["operators"].extend((match, capture))
    before["operators"][1] = f.op("o1", "Filter", ["L"], row_type(left),
                                  {"partially_pushed_down": False},
                                  [{"role": "predicate", "root": f.lambda_(test, data_type("Bool"))}])
    before["subplans"] = [dict(binding="5", root="match", kind=2, dependencies=["1"], tuple=[], result=None)]
    return before, after


class JoinKeyTest(unittest.TestCase):
    def test_native_decimal_join_comparison_is_derived_and_type_checked(self):
        _, after = correlated_join("Decimal(10,0)", "Decimal(12,2)")
        wire = Lowerer(after).run()
        key, = next(n["keys"] for n in wire["plan"]["nodes"] if n["op"] == "join")
        self.assertEqual(key["comparison"], DECIMAL_PEER_COMPARISON)
        self.assertTrue(parse_snapshot(wire).has_decimal_peer_key)
        key["comparison"] = "future"
        with self.assertRaisesRegex(SnapshotError, "unsupported join key comparison"):
            parse_snapshot(wire)
        key.update(comparison=DECIMAL_PEER_COMPARISON, equal_nulls=True)
        with self.assertRaisesRegex(SnapshotError, "stored Decimal equality"):
            parse_snapshot(wire)
        key["equal_nulls"] = False
        wire["stage_graph"] = dict(root_stage="stage", stages=[], edges=[], assumptions=[])
        with self.assertRaisesRegex(SnapshotError, "staged Decimal comparisons"):
            parse_snapshot(wire)

        # A caller cannot override the comparison in a native archive.
        after["operators"][1]["fields"]["keys"][0]["comparison"] = DECIMAL_PEER_COMPARISON
        with self.assertRaises(AdapterError):
            Lowerer(after).run()
        _, other = correlated_join("Int32", "Int64")
        wire = Lowerer(other).run()
        key, = next(n["keys"] for n in wire["plan"]["nodes"] if n["op"] == "join")
        key["comparison"] = DECIMAL_PEER_COMPARISON
        with self.assertRaisesRegex(SnapshotError, "stored Decimal equality"):
            parse_snapshot(wire)

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "set RBO_Z3 to run the bounded check")
    def test_where_equality_to_semi_or_anti_key(self):
        # A floating key matches NaN peers. Ordinary equality in a
        # correlated predicate rejects them. Same-type IS NOT DISTINCT
        # FROM, exact promotions, and temporal keys serve as controls.
        for lhs, rhs, safe, different in (
            ("Float", "Float", False, True),
            ("Float", "Float", True, False),
            ("Double", "Float", False, True),
            ("Decimal(10,0)", "Decimal(10,0)", False, True),
            ("Decimal(10,0)", "Decimal(10,0)", True, False),
            ("Decimal(10,0)", "Decimal(12,2)", False, True),
            ("Date32", "Timestamp", False, False),
            ("Int32", "Int64", False, False),
        ):
            for anti in (False, True):
                with self.subTest(lhs=lhs, rhs=rhs, safe=safe, anti=anti):
                    pair = correlated_join(lhs, rhs, anti=anti, safe=safe)
                    result = solve_pair(*pair, rows=1, timeout_ms=10000)
                    self.assertEqual(result.status, "COUNTEREXAMPLE" if different else "VERIFIED_BOUNDED")

    def test_exact_temporal_keys_compare_instants_or_durations(self):
        enc = Encoder(smt.Script())
        for lhs in TEMPORAL_LAYOUTS:
            for rhs in TEMPORAL_LAYOUTS:
                for null_safe in (False, True):
                    with self.subTest(lhs=lhs, rhs=rhs, null_safe=null_safe):
                        raw, join, left, right = join_plan(lhs, rhs)
                        join["fields"]["keys"][1]["equal_nulls"] = null_safe
                        if not temporal_peers(lhs, rhs):
                            with self.assertRaisesRegex(SnapshotError, "join key"):
                                Lowerer(raw).run(parsed=True)
                            continue
                        snapshot = Lowerer(raw).run(parsed=True)
                        self.assertIsNone(snapshot.semantic_mode)
                        node = snapshot.plan.node_map()["o1"]
                        self.assertEqual(len(node.keys), 1 + (lhs == rhs))
                        if lhs == rhs:
                            continue
                        unit = max(MICROS_PER_UNIT[lhs], MICROS_PER_UNIT[rhs])
                        x, y = unit // MICROS_PER_UNIT[lhs], unit // MICROS_PER_UNIT[rhs]
                        for a, b, same in ((x, y, True), (x, y + 1, False), (None, y, False), (None, None, null_safe)):
                            row = {"1": Value(lhs, smt.bool_value(a is None), smt.int_value(a or 0)),
                                   "3": Value(rhs, smt.bool_value(b is None), smt.int_value(b or 0))}
                            self.assertEqual(enc.is_true(enc.evaluate(node.predicate, row)), smt.bool_value(same))
                        reader = Lowerer(raw)
                        reader.execution = {}
                        with self.assertRaisesRegex(AdapterError, "materialized conversion"):
                            reader.join(join, left, right)

    def test_strict_cast_preserves_only_exact_temporal_and_decimal_results(self):
        day = 86_400_000_000
        limit = DATE_TIME_BOUNDS["Interval"][1]
        for lhs, rhs, cases in (
            ("Timestamp", "Date", ((day, 1), (day + 1, None), (0, 0))),
            ("Timestamp64", "Date32", ((-day, -1), (-1, None), (day - 1, None))),
            ("Date32", "Date", ((-1, None), (0, 0), (1, 1))),
            ("Datetime", "Timestamp64", ((1, 1_000_000),)),
            ("Interval64", "Interval", ((-limit, None), (limit, None), (1 - limit, 1 - limit))),
            ("Int32", "Decimal(6,2)", ((-10000, None), (-9999, -999900), (9999, 999900), (10000, None))),
            ("Decimal(6,2)", "Int32", ((100, 1), (-100, -1), (-101, None), (99, None),
                                       (decimal.NAN, None), (decimal.INF, None))),
            ("Decimal(4,0)", "Int8", ((-128, -128), (128, None), (decimal.NAN, None))),
        ):
            for optional in (False, True):
                source = Scalar({"kind": "column", "column": "k"}, lhs, optional)
                expr = parse_expression(numeric_cast("StrictCast", source, (rhs, True)).expression, "cast")
                if optional or any(y is None for x, y in cases):
                    with self.assertRaises(AdapterError):
                        numeric_cast("StrictCast", source, (rhs, False))
                examples = cases + ((None, None),) if optional else cases
                for x, expected in examples:
                    with self.subTest(lhs=lhs, rhs=rhs, optional=optional, x=x):
                        value = Value(lhs, smt.bool_value(x is None), smt.int_value(x or 0))
                        actual = Encoder(smt.Script()).evaluate(expr, {"k": value})
                        self.assertEqual(actual.type, rhs)
                        self.assertEqual(actual.is_null, smt.bool_value(expected is None))
                        if expected is not None:
                            self.assertEqual(actual.value, smt.int_value(expected))

    def test_strict_text_cast_preserves_bytes_or_validates_utf8(self):
        for lhs, rhs in (("String", "Utf8"), ("Utf8", "String")):
            source = Scalar({"kind": "column", "column": "k"}, lhs, True)
            self.assertEqual(numeric_cast("StrictCast", source, (rhs, True)),
                             numeric_cast("SafeCast", source, (rhs, True)))
            with self.assertRaises(AdapterError):
                numeric_cast("StrictCast", source, (rhs, False))

    def test_strict_cast_round_trip_is_sensitive_to_the_comparison_slot(self):
        enc = Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE)
        for src, dst, a, expected in (
            ("Int32", "Float", 2**24 + 1, 2**24),
            ("Int64", "Double", 2**53 + 1, 2**53),
            ("Double", "Float", 2**24 + 1, None),
            ("Double", "Float", 2**24, 2**24),
            ("Double", "Float", -0., -0.),
            ("Double", "Float", float("inf"), float("inf")),
            ("Double", "Float", float("nan"), None),
            ("Double", "Int64", 1.5, None),
            ("Double", "Int64", -2.0, -2),
            ("Float", "Double", 2.**-149, 2.**-149),
        ):
            source = Scalar({"kind": "column", "column": "k"}, src, True)
            cast = parse_expression(numeric_cast("StrictCast", source, (dst, True)).expression, "cast")
            bits = smt.int_value(a) if src in INTEGER_TYPES else floating.exact_bits(a, src)
            for missing in (False, True):
                with self.subTest(src=src, dst=dst, input=a, missing=missing):
                    value = enc.evaluate(cast, {"k": Value(src, smt.bool_value(missing), bits)})
                    self.assertEqual(value.type, dst)
                    self.assertEqual(value.is_null, smt.bool_value(missing or expected is None))
                    if not missing and expected is not None:
                        result = smt.int_value(expected) if dst in INTEGER_TYPES else floating.exact_bits(expected, dst)
                        self.assertEqual(value.value, result)

    def test_distinct_uses_ordinary_equality_only_for_different_slots(self):
        enc = Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE)
        p, q = "Decimal(10,0)", "Decimal(12,1)"
        for lhs, rhs, x, y, expected in (
            ("Float", "Float", 0x7FC00001, 0x7FC00002, True),
            ("Float", "Double", 0x7FC00001, 0x7FF8000000000032, False),
            ("Float", "Double", 1 << 31, 0, True),
            ("Double", "Int64", 0x4340000000000000, 2**53 + 1, True),
            ("Int64", "Double", 2**53 + 1, 0x4340000000000000, True),
            ("Int32", "Float", 2**24 + 1, 0x4B800000, True),
            ("Decimal(9,3)", "Decimal(10,2)", 1000, 100, True),
            (p, p, decimal.NAN, decimal.NAN, True),
            (p, q, decimal.NAN, decimal.NAN, False),
            (p, q, decimal.INF, decimal.INF, True),
            (p, q, 1, 10, True),
            (p, q, 1, 1, False),
            (q, "Int32", 10, 1, True),
        ):
            for name in ("IsNotDistinctFrom", "IsDistinctFrom"):
                for a, b in ((False, False), (False, True), (True, False), (True, True)):
                    args = [Scalar({"kind": "column", "column": k}, t, opt)
                            for k, t, opt in (("x", lhs, a), ("y", rhs, b))]
                    result = DEFAULT_SCALAR_HANDLERS[name](name, args)
                    self.assertEqual(result.signature, ("Bool", False))
                    expr = parse_expression(result.expression, "condition")
                    for missing_x, missing_y in ((False, False), (a, b)):
                        row = {"x": Value(lhs, smt.bool_value(missing_x), smt.int_value(x)),
                               "y": Value(rhs, smt.bool_value(missing_y), smt.int_value(y))}
                        same = missing_x == missing_y if missing_x or missing_y else expected
                        with self.subTest(args=args, x=x, y=y, call=name, missing=(missing_x, missing_y)):
                            value = enc.evaluate(expr, row)
                            self.assertEqual(value.is_null, smt.FALSE)
                            self.assertEqual(value.value, smt.bool_value(same == (name == "IsNotDistinctFrom")))

    def test_strict_integer_cast_admission_uses_the_entire_domain(self):
        for lhs in INTEGER_TYPES:
            low, high = integer_bounds(lhs)
            for rhs in INTEGER_TYPES:
                minimum, maximum = integer_bounds(rhs)
                for optional in (False, True):
                    with self.subTest(source=lhs, target=rhs, optional=optional):
                        value = Scalar({"kind": "column", "column": "k"}, lhs, optional)
                        cast = numeric_cast("StrictCast", value, (rhs, True))
                        self.assertEqual(cast, numeric_cast("SafeCast", value, (rhs, True)))
                        partial = low < minimum or high > maximum
                        self.assertEqual(cast.expression["kind"] == "cast_integral", partial)
                        if optional or partial:
                            with self.assertRaises(AdapterError):
                                numeric_cast("StrictCast", value, (rhs, False))
                        else:
                            self.assertEqual(numeric_cast("StrictCast", value, (rhs, False)).signature, (rhs, False))

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "set RBO_Z3 to run the bounded check")
    def test_narrowed_key_can_create_a_null_match(self):
        # #65348. An ordinary join never matches an out-of-range value.
        # A failed conversion makes it indistinguishable from a genuine
        # NULL for an EqualNulls key. Total conversion is a control.
        for lhs, rhs, lossy in (("Int32", "Int64", True), ("Uint32", "Int32", True),
                                ("Int64", "Uint64", True), ("Int64", "Uint32", False)):
            for null_safe in (False, True):
                with self.subTest(lhs=lhs, rhs=rhs, null_safe=null_safe):
                    before, after = (captured_key_join(lhs, rhs, null_safe, materialized=b) for b in (False, True))
                    result = solve_pair(before, after)
                    self.assertEqual(result.status, "COUNTEREXAMPLE" if lossy and null_safe else "VERIFIED_BOUNDED")

    def test_rounding_is_a_condition_not_an_integer_key(self):
        for integer in ("Int32", "Int64", "Uint64"):
            for lhs, rhs, side in ((integer, "Double", 0), ("Double", integer, 1)):
                raw, _, _, _ = join_plan(lhs, rhs, nullable=False)
                snapshot = Lowerer(raw).run(parsed=True)
                self.assertEqual(snapshot.semantic_mode, floating.SEMANTIC_MODE)
                node = snapshot.plan.node_map()["o1"]
                self.assertEqual([(k.left, k.right) for k in node.keys], [("0", "2")])
                self.assertEqual(node.predicate.kind, "eq")
                cast = node.predicate.args[side]
                self.assertEqual((cast.kind, cast.source_type, cast.args[0].column),
                                 ("cast_double", integer, ("1", "3")[side]))

    def test_block_key_equality_handles_zero_nan_and_optional_values(self):
        raw, join, _, _ = join_plan("Double", "Double")

        def cell(bits):
            return Value("Double", smt.bool_value(bits is None), smt.int_value(bits or 0))

        for null_safe in (False, True):
            join["fields"]["keys"][1]["equal_nulls"] = null_safe
            snapshot = Lowerer(raw).run(parsed=True)
            test = snapshot.plan.node_map()["o1"].predicate
            encoder = Encoder(smt.Script(), semantic_mode=snapshot.semantic_mode)
            nan = 0x7FF8000000000000
            for x, y, expected in ((None, None, null_safe), (None, 0, False), (0, None, False),
                                   (0, 1 << 63, True), (nan, nan + 1, True), (nan, 1, False), (0, 1, False)):
                with self.subTest(x=x, y=y, null_safe=null_safe):
                    result = encoder.evaluate(test, {"1": cell(x), "3": cell(y)})
                    self.assertEqual(encoder.is_true(result), smt.bool_value(expected))

    def test_float_joins_align_only_the_comparison(self):
        for rhs in ("Float", "Double"):
            raw, _, _, _ = join_plan("Float", rhs)
            snapshot = Lowerer(raw).run(parsed=True)
            join = snapshot.plan.node_map()["o1"]
            self.assertEqual([(k.left, k.right) for k in join.keys], [("0", "2")])
            encoder = Encoder(smt.Script(), semantic_mode=snapshot.semantic_mode)
            next_one = 1 + 2.0 ** (-23 if rhs == "Float" else -52)
            for a, b, same in ((-0., 0., True), (float("nan"), float("nan"), True), (1., next_one, False)):
                with self.subTest(rhs=rhs, a=a, b=b):
                    pair = {"1": Value("Float", smt.FALSE, floating.exact_bits(a, "Float")),
                            "3": Value(rhs, smt.FALSE, floating.exact_bits(b, rhs))}
                    self.assertEqual(encoder.is_true(encoder.evaluate(join.predicate, pair)), smt.bool_value(same))

    def test_unstaged_broadcast_needs_block_selection_and_bag_observation(self):
        raw, join, _, _ = join_plan()
        assign(raw, join, 3)
        Lowerer(raw).run(parsed=True)
        raw["unordered_result"] = False
        with self.assertRaisesRegex(AdapterError, "visible result"):
            Lowerer(raw).run(parsed=True)
        raw["unordered_result"] = True
        for settings in ({}, {"use_block_hash_join": False}):
            if settings:
                raw["join_settings"] = settings
            else:
                del raw["join_settings"]
            with self.assertRaisesRegex(AdapterError, "enabled BlockHashJoin"):
                Lowerer(raw).run(parsed=True)

    def test_unstaged_routes_cannot_silently_drop_a_promoted_key(self):
        raw, join, _, _ = join_plan()
        assign(raw, join, 4, left_shuffle_by=["0"], right_shuffle_by=["2"])
        Lowerer(raw).run(parsed=True)
        for props in ({}, {"left_shuffle_by": ["0"]}, {"right_shuffle_by": ["2"]},
                      {"left_shuffle_by": ["1"], "right_shuffle_by": ["3"]}):
            assign(raw, join, 4, **props)
            with self.assertRaisesRegex(AdapterError, "aligned"):
                Lowerer(raw).run(parsed=True)

    def test_unreviewed_cast_or_join_selection_is_refused(self):
        raw, node, left, right = join_plan()
        reader = Lowerer(raw)
        reader.execution = {}
        fields = node["fields"]
        for block in (None, False):
            if block is not None:
                fields["use_block_hash_join"] = block
            with self.assertRaisesRegex(AdapterError, "captured BlockHashJoin"):
                reader.join(node, left, right)
        fields["use_block_hash_join"] = True
        reader.join(node, left, right)
        for kind in ("Left", "LeftSemi", "LeftOnly"):
            fields["join_kind"] = kind
            fields["use_block_hash_join"] = False
            with self.assertRaisesRegex(AdapterError, "captured BlockHashJoin"):
                reader.join(node, left, right)
            fields["use_block_hash_join"] = True
            reader.join(node, left, right)
        fields["join_kind"] = "Cross"
        with self.assertRaises(AdapterError):
            reader.join(node, left, right)
        fields["join_kind"] = "Inner"
        for change in ({"equal_nulls": True}, {"equal_nulls": 0}, {"left": "3"}, {"right": "1"}, {"extra": 0}):
            bad = copy.deepcopy(node)
            bad["fields"]["keys"][1].update(change)
            with self.assertRaises(AdapterError):
                reader.join(bad, left, right)
        with self.assertRaisesRegex(AdapterError, "Double comparison operands"):
            reader.join(node, {**left, "1": ("String", True)}, right)

    def test_selected_block_join_uses_the_retained_slot_even_without_a_shuffle_map(self):
        enc = Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE)
        for integer, floating_slot, limit in (("Int32", "Float", 2**24), ("Int64", "Double", 2**53)):
            for side in ("Left", "Right"):
                types = (integer, floating_slot) if side == "Left" else (floating_slot, integer)
                raw, node, left, right = join_plan(*types)
                reader = Lowerer(raw)
                key = node["fields"]["keys"][1]
                node["fields"]["keys"] = [key]
                for suffix in ("", "Semi", "Only"):
                    node["fields"]["join_kind"] = side + suffix
                    for selected in (False, True):
                        reader.execution = {} if selected else None
                        if selected:
                            node["fields"]["use_block_hash_join"] = True
                        else:
                            node["fields"].pop("use_block_hash_join", None)
                        join = reader.join(node, left, right)
                        self.assertEqual(join["keys"], [])
                        expr = parse_expression(join["predicate"], "key")
                        for k in (limit, limit + 1):
                            with self.subTest(types=types, join=side+suffix, selected=selected, k=k):
                                pair = {name: Value(slot, smt.FALSE, smt.int_value(k) if slot == integer
                                                    else floating.exact_bits(limit, floating_slot))
                                        for name, slot in zip(("1", "3"), types, strict=True)}
                                self.assertEqual(enc.is_true(enc.evaluate(expr, pair)),
                                                 smt.bool_value(not selected or k == limit))

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "set RBO_Z3 to run the bounded check")
    def test_explicit_narrowing_can_lose_an_ordinary_match_at_integer_precision(self):
        for src, dst in (("Float", "Int32"), ("Double", "Int64")):
            with self.subTest(src=src, dst=dst):
                plans = [captured_key_join(dst, src, False, materialized=b) for b in (False, True)]
                result = solve_pair(*plans, timeout_ms=10000)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertEqual(result.witness_method, "disjoint_outcomes")
                row, = result.witness["L"]
                match, = result.witness["R"]
                rounded = int(match["v"]["bits"], 16)
                self.assertEqual(floating.exact_bits(row["v"], src).atom, rounded)

    def test_strict_cast_for_materialized_shuffle_preserves_optional_input(self):
        for t in ("Int64", "Uint64"):
            for nullable in (False, True):
                source = Scalar({"kind": "column", "column": "k"}, t, nullable)
                cast = numeric_cast("StrictCast", source, ("Double", nullable))
                self.assertEqual(cast, numeric_cast("Convert", source, ("Double", nullable)))
                target = numeric_cast("StrictCast", source, ("Double", True))
                self.assertEqual(target.signature, ("Double", True))
                if nullable:
                    with self.assertRaisesRegex(AdapterError, "remove NULL"):
                        numeric_cast("StrictCast", source, ("Double", False))
                else:
                    self.assertEqual(target.guaranteed_value, cast.expression)

    @unittest.skipUnless(os.environ.get("RBO_Z3"), "set RBO_Z3 to run the bounded check")
    def test_equal_keys_do_not_authorize_replacing_the_returned_bits(self):
        raw, _, _, _ = join_plan("Double", "Double")
        changed = copy.deepcopy(raw)
        changed["operators"][0]["fields"]["columns"][1]["id"] = "3"
        self.assertEqual(solve_pair(raw, changed).status, "COUNTEREXAMPLE")
