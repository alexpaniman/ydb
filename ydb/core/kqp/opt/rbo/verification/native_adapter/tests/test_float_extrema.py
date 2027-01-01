"""Verify that formatting does not hide a changed floating aggregate."""

import os
import unittest

from native_adapter.lower import Lowerer
from native_adapter.tests.test_adapter import Fixture, data_type, hx, row_type, solve_pair


def formatted(dtype, function):
    f = Fixture(nullable=True)
    root, _, scan = f.raw["operators"]
    root["children"] = [scan["id"]]
    f.raw.update(operators=[root, scan], unordered_result=True)
    f.expressions.clear()
    f.raw["catalog"]["tables"][0]["columns"][1]["type"] = dtype
    f.scope["1"] = (dtype, True)
    scan["type"] = row_type(f.scope)
    f.scope = {"2": (dtype, True)}
    f.wrap("Aggregate", f.scope, {"phase": "Undefined", "keys": [], "pushed_to_olap": False, "distinct_all": False,
                                  "traits": [{"input": "1", "output": "2", "function": function,
                                              "distinct": False, "unwrap": False}]})
    text = data_type("String", True)
    expr = f.lambda_(lambda row: f.call("SafeCast", [f.member(row, "2"), f.descriptor("String", True)], text), text)
    f.raw["registry"].append(dict(id="3", alias_hex=hx("t"), column_hex=hx("text")))
    f.wrap("Map", f.scope | {"3": ("String", True)},
           {"definitions": [{"expression": expr, "output": "3"}], "need_to_push": False})
    root["fields"]["columns"] = [{"id": "3", "label_hex": hx("text")}]
    return f.raw


class FloatExtremumTest(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("RBO_Z3"), "requires Z3")
    def test_string_projection_preserves_a_replayable_min_max_difference(self):
        for dtype, digits in (("Float", 8), ("Double", 16)):
            with self.subTest(dtype=dtype):
                maximum, minimum = (formatted(dtype, fn) for fn in ("max", "min"))
                self.assertEqual(Lowerer(maximum).run(parsed=True).tables[0].columns[1].type, dtype)
                self.assertEqual(solve_pair(maximum, maximum).status, "VERIFIED_BOUNDED")
                result = solve_pair(maximum, minimum)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                a, b = [v["x"]["bits"] for v in result.witness["T"]]
                self.assertNotEqual(a, b)
                self.assertEqual((len(a), len(b)), (digits, digits))
