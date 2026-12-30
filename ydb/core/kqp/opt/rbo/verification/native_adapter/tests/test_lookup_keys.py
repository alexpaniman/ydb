"""A generated physical key must implement every ordinary equality for that component."""

import unittest
from unittest.mock import patch

from native_adapter.archive import AdapterError
from native_adapter.lookup import _check_keys
from native_adapter.scalars import Scalar, _boolean_call, _comparison, _optional_if


def key(left, right="k"):
    return {"left": left, "right": right, "equal_nulls": False}


class LookupKeyTest(unittest.TestCase):
    def setUp(self):
        x, y, z = [Scalar({"kind": "column", "column": c}, "Int32", False) for c in "xyz"]
        self.conditions = [_comparison("==", args) for args in ([x, y], [z, x])]
        self.guard = _optional_if("OptionalIf", [self.conditions[0], x]).expression
        self.schema = {name: x.signature for name in "xyz"}
        self.schema["probe"] = ("Int32", True)
        self.project = {"op": "project", "columns": [
            {"output": name, "expression": value.expression} for name, value in zip("xyz", (x, y, z))
        ] + [{"output": "probe", "expression": self.guard}]}
        self.physical = [key("probe"), key("z", "other")]
        self.logical = [key("z", "other"), key("y"), key("x")]

    def check(self, logical):
        _check_keys(self.project, self.schema, self.physical, logical)

    def test_equalities_can_be_reordered_and_combined_per_component(self):
        self.check(self.logical)
        self.guard["condition"] = _boolean_call("And", self.conditions).expression
        self.check(self.logical + [key("z")])
        with self.assertRaises(AdapterError):
            self.check(self.logical)

    def test_missing_extra_duplicate_and_null_safe_keys_are_refused(self):
        for edit in (self.logical[:-1], self.logical[1:], self.logical + [key("z")],
                     self.logical + [key("y")], self.logical + [key("x", "missing")],
                     self.logical[:-1] + [dict(key("x"), equal_nulls=True)]):
            with self.subTest(edit=edit), self.assertRaises(AdapterError):
                self.check(edit)

    def test_wrong_guard_fallback_projection_or_selected_value_is_refused(self):
        other = {"kind": "column", "column": "z"}
        for target, change in (
            (self.guard, {"condition": self.conditions[1].expression}),
            (self.guard, {"condition": _boolean_call("Or", self.conditions).expression}),
            (self.guard, {"else": other}),
            (self.guard, {"then": other}),
            (self.project["columns"][0], {"expression": other}),
            (self.schema, {"y": ("Int32", True)}),
            (self.schema, {"y": ("Uint32", False)}),
            (self.schema, {"probe": ("Int32", False)}),
        ):
            with self.subTest(change=change), patch.dict(target, change), self.assertRaises(AdapterError):
                self.check(self.logical)

    def test_optional_if_requires_a_bool_and_a_required_value(self):
        condition = self.conditions[0]
        for args in ([condition], [Scalar({}, "Int32", False), condition],
                     [Scalar({}, "Bool", True), condition], [condition, Scalar({}, "Int32", True)]):
            with self.assertRaises(AdapterError):
                _optional_if("OptionalIf", args)
