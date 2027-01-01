"""Transport of derived composite values through native annotations and joins."""

import os
import unittest

from native_adapter import AdapterError
from native_adapter.annotations import scalar_type
from native_adapter.lower import Lowerer
from native_adapter.tests.test_adapter import Fixture, data_type, hx, row_type, solve_pair
from native_adapter.tests.test_join_keys import join_plan
from rbo_verifier import smt
from rbo_verifier.ir import SnapshotError, validate_snapshot
from rbo_verifier.plan_schema import resolve_physical_keys
from rbo_verifier.scalar import Encoder, Value


def product_join(*, equal_nulls):
    raw, join, left, right = join_plan("Int32", "Int32")
    key = {"kind": 2, "text": "Tuple<Int32?,Int32>", "flags": 0}
    for pos, (scope, new) in enumerate(((left, "4"), (right, "5"))):
        source = join["children"][pos]
        f = Fixture()
        f.expressions, f.scope = raw["expressions"], scope
        k, x = scope
        expr = f.lambda_(lambda row: f.expr("List", children=[f.member(row, x), f.member(row, k)],
                                             annotation=key), key)
        raw["registry"].append(dict(id=new, alias_hex=hx(source), column_hex=hx("tuple")))
        schema = row_type(scope)
        schema["item"]["items"].append({"name_hex": hx(new), "type": key})
        join["type"]["item"]["items"].append({"name_hex": hx(new), "type": key})
        node = f.op(f"map{pos}", "Map", [source], schema,
                    {"definitions": [{"output": new, "expression": expr}], "need_to_push": False}, [])
        raw["operators"].append(node)
        join["children"][pos] = node["id"]
    join["fields"]["keys"] = [dict(left="4", right="5", equal_nulls=equal_nulls)]
    return raw


class NativeProductTest(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("RBO_Z3"), "set RBO_Z3 to check the mutation")
    def test_equal_nulls_affects_a_required_tuple_with_optional_fields(self):
        ordinary, safe = (product_join(equal_nulls=b) for b in (False, True))
        self.assertEqual(solve_pair(safe, safe).status, "VERIFIED_BOUNDED")
        self.assertEqual(solve_pair(ordinary, safe).status, "COUNTEREXAMPLE")

    def test_physical_tuple_key_requires_a_separate_packing_rule(self):
        for safe in (False, True):
            snapshot = Lowerer(product_join(equal_nulls=safe)).run(parsed=True)
            with self.assertRaisesRegex(SnapshotError, "product key packing"):
                resolve_physical_keys(snapshot, validate_snapshot(snapshot))

    def test_annotation_must_match_constructor_and_structural_fields(self):
        for text in ("Tuple<Int32,Int32>", "Tuple<Int32?>", "Tuple<Int32?,Uint32>", "Tuple<Float,Int32>"):
            raw = product_join(equal_nulls=False)
            next(e for e in raw["expressions"] if e["kind"] == "List")["type"]["text"] = text
            with self.subTest(text=text), self.assertRaises(AdapterError):
                Lowerer(raw).run(parsed=True)
        struct = {"kind": 3, "text": "Struct<'v':Int32>", "flags": 0,
                  "items": [{"name_hex": hx("v"), "type": data_type()}]}
        self.assertEqual(scalar_type(struct), (struct["text"], False))
        for bad in ("Struct<'u':Int32>", "Struct<'v':Int32?>", "Struct<'v':Uint32>", "Tuple<Int32>"):
            with self.subTest(text=bad), self.assertRaises(AdapterError):
                scalar_type(dict(struct, text=bad))

    def test_nested_optional_preserves_present_null(self):
        f = Fixture(nullable=True)
        optional = {"kind": 8, "text": "Optional<Int32?>", "flags": 0, "item": data_type("Int32", True)}
        expr = f.lambda_(lambda row: f.call("Just", [f.member(row, "1")], optional), optional)
        node = f.wrap("Map", f.scope, {"definitions": [{"output": "2", "expression": expr}], "need_to_push": False})
        node["type"]["item"]["items"].append({"name_hex": hx("2"), "type": optional})
        plan = Lowerer(f.raw).run(parsed=True).plan
        encoder = Encoder(smt.Script())
        definition = plan.node_map()[node["id"]].columns[-1].expression
        cells = [encoder.evaluate(definition, {"1": v}) for v in
                 (encoder.null("Int32"), Value("Int32", smt.FALSE, smt.ZERO))]
        self.assertEqual([x.is_null for x in cells], [smt.FALSE, smt.FALSE])
        self.assertEqual(encoder.not_distinct(*cells), smt.FALSE)
        with self.assertRaises(AdapterError):
            scalar_type(dict(optional, item=optional))
