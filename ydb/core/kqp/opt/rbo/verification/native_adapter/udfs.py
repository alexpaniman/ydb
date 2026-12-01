"""Interpret normalized YQL UDF applications with checked configurations and signatures."""

from calendar import monthrange
from datetime import date, timedelta

from rbo_verifier.types import MAX_DATE, MICROS_PER_UNIT
from .archive import require, unhex
from .scalars import Scalar, DEFAULT_SCALAR_HANDLERS


TM = "Resource<'DateTime2.TM'>"
EPOCH = date(1970, 1, 1)


def _annotation(node, kind, text):
    annotation = node["type"]
    require(annotation is not None and annotation["kind"] == kind and annotation["text"] == text,
            f"Udf expected {text} annotation")


def _value_type(node, expected):
    if expected.endswith("?"):
        base = expected[:-1]
        annotation = node["type"]
        require(annotation and annotation["kind"] == 8 and annotation["text"] in {expected, f"Optional<{base}>"},
                f"Udf expected optional {base}")
        _value_type({"type": annotation["item"]}, base)
    else:
        _annotation(node, 14 if expected == TM else 6, expected)


class UdfCalls:
    def __init__(self, lowerer):
        self.lowerer = lowerer
        self.nodes = lowerer.archive.expressions
        self.validated = set()

    def children(self, node_id, kind, size, name=None):
        node = self.nodes[node_id]
        self.lowerer.safe(node)
        require(node["kind"] == kind and len(node["children"]) == size and
                (name is None or unhex(node["content_hex"]) == name), f"Udf expected {name or kind} of arity {size}")
        return node["children"]

    def descriptor(self, node_id, expected):
        _annotation(self.nodes[node_id], 9, f"Type<{expected}>")
        if expected.endswith("?"):
            child, = self.children(node_id, "Callable", 1, "OptionalType")
            self.descriptor(child, expected[:-1])
        elif expected == "Void":
            self.children(node_id, "Callable", 0, "VoidType")
        else:
            child, = self.children(node_id, "Callable", 1, "ResourceType" if expected == TM else "DataType")
            require(self.lowerer.atom(child) == ("DateTime2.TM" if expected == TM else expected),
                    "Udf type descriptor differs from the callable signature")

    def tuple(self, node_id, items):
        printed = "Tuple<" + ",".join(items) + ">"
        _annotation(self.nodes[node_id], 9, f"Type<{printed}>")
        return self.children(node_id, "Callable", len(items), "TupleType")

    def check(self, node_id, name, args, result, *, user=(), blocks=False):
        # The first argument is AutoMap. A second shift amount has no flags.
        key = (node_id, name, args, result, user, blocks)
        if key in self.validated:
            return
        udf_name, config, user_type, options, cached, config_type, tail, settings = self.children(
            node_id, "Callable", 8, "Udf")
        require(self.lowerer.atom(udf_name) == name and self.lowerer.atom(options) == self.lowerer.atom(tail) == "",
                f"unexpected {name} configuration")
        self.children(config, "Callable", 0, "Void")
        _annotation(self.nodes[config], 11, "Void")
        self.descriptor(config_type, "Void")
        if user:
            arg_list, named, params = self.tuple(user_type, ("Tuple<" + ",".join(user) + ">", "Struct<>", "Tuple<>"))
            for actual, expected in zip(self.tuple(arg_list, user), user):
                self.descriptor(actual, expected)
            self.children(named, "Callable", 0, "StructType")
            _annotation(self.nodes[named], 9, "Type<Struct<>>")
            self.tuple(params, ())
        else:
            self.descriptor(user_type, "Void")
        signature = "Callable<(" + ",".join(a + ("{Flags:AutoMap}" if i == 0 else "") for i, a in enumerate(args)) + ")->" + result + ">"
        _annotation(self.nodes[node_id], 12, signature)
        _annotation(self.nodes[cached], 9, f"Type<{signature}>")
        header, ret, *params = self.children(cached, "Callable", 2 + len(args), "CallableType")
        self.children(header, "List", 0)
        desc, = self.children(ret, "List", 1)
        self.descriptor(desc, result)
        for i, (param, expected) in enumerate(zip(params, args)):
            desc, *flags = self.children(param, "List", 3 if i == 0 else 1)
            require([self.lowerer.atom(flag) for flag in flags] == (["", "1"] if i == 0 else []),
                    "Udf argument flags differ")
            self.descriptor(desc, expected)
        names = ("blocks", "strict") if blocks else ("strict",)
        for setting, expected in zip(self.children(settings, "List", len(names)), names):
            flag, = self.children(setting, "List", 1)
            require(self.lowerer.atom(flag) == expected, "Udf settings differ")
        self.validated.add(key)

    def application(self, node_id, name, args, result, **settings):
        udf, *operands = self.children(node_id, "Callable", 1 + len(args), "Apply")
        self.check(udf, name, args, result, **settings)
        _value_type(self.nodes[node_id], result)
        for child, expected in zip(operands, args):
            _value_type(self.nodes[child], expected)
        return operands

    def name(self, node_id):
        node = self.nodes[node_id]
        require(node["kind"] == "Callable" and unhex(node["content_hex"]) == "Apply" and node["children"],
                "expected Udf application")
        udf = self.children(node["children"][0], "Callable", 8, "Udf")
        return self.lowerer.atom(udf[0])

    def scalar(self, node_id, operand):
        name = self.name(node_id)
        if name == "Unicode.ToUpper":
            src, = self.application(node_id, name, ("Utf8",), "Utf8", blocks=True)
            arg = operand(src)
            if arg.expression["kind"] == "literal" and arg.expression["value"].isascii():
                return Scalar({**arg.expression, "value": arg.expression["value"].upper()}, "Utf8", False)
            return Scalar({"kind": "text_call", "name": name, "args": [arg.expression],
                           "type": "Utf8", "nullable": False}, "Utf8", False)
        if name == "DateTime2.IntervalFromDays":
            src, = self.application(node_id, name, ("Int32",), "Interval?", blocks=True)
            arg = operand(src)
            require(arg.expression["kind"] == "literal" and abs(arg.expression["value"]) < MAX_DATE,
                    "IntervalFromDays requires an in-range day literal")
            interval = Scalar({"kind": "literal", "type": "Interval",
                               "value": arg.expression["value"] * MICROS_PER_UNIT["Date"]}, "Interval", False)
            return DEFAULT_SCALAR_HANDLERS["Just"]("Just", [interval])
        if name == "DateTime2.GetYear":
            split, = self.application(node_id, name, (TM,), "Uint16", user=("Timestamp?",))
            src, = self.application(split, "DateTime2.Split", ("Timestamp",), TM, user=("Timestamp",), blocks=True)
            arg = operand(src)
            return Scalar({"kind": "utc_year", "arg": arg.expression, "type": "Uint16", "nullable": False}, "Uint16", False)
        require(name in {"Math.IsNaN", "Math.Sqrt"}, f"unsupported scalar Udf {name!r}")
        result = "Bool" if name == "Math.IsNaN" else "Double"
        src, = self.application(node_id, name, ("Double",), result)
        return Scalar({"kind": "is_nan_double" if result == "Bool" else "sqrt_double", "arg": operand(src).expression,
                       "type": result, "nullable": False}, result, False)

    def shifted_date(self, source, handler, operand):
        name = self.name(source)
        require(name in {"DateTime2.ShiftMonths", "DateTime2.ShiftYears"}, "unsupported calendar resource producer")
        split, amount = self.application(source, name, (TM, "Int32"), TM + "?", user=("Date", "Int32"))
        day, = self.application(split, "DateTime2.Split", ("Date",), TM, user=("Date",), blocks=True)
        lam, bound, body = self.lowerer.lambda_body(handler)
        _value_type(bound, TM)
        if lam["type"] is not None:
            _value_type(lam, "Date")
        arg, = self.application(body, "DateTime2.MakeDate", (TM,), "Date", blocks=True)
        require(arg == bound["id"], "MakeDate must consume the shifted resource")
        day, amount = operand(day).expression, operand(amount).expression
        require(day["kind"] == amount["kind"] == "literal", "calendar shifts require literal dates and offsets")
        original = EPOCH + timedelta(days=day["value"])
        months = amount["value"] * (12 if name == "DateTime2.ShiftYears" else 1)
        year, month = divmod(original.year * 12 + original.month - 1 + months, 12)
        require(0 <= year < 4096, "shift outside native TM year domain")
        if 1970 <= year <= (EPOCH + timedelta(days=MAX_DATE - 1)).year:
            month += 1
            adjusted = date(year, month, min(original.day, monthrange(year, month)[1]))
            days = (adjusted - EPOCH).days
            if days < MAX_DATE:
                value = Scalar({"kind": "literal", "type": "Date", "value": days}, "Date", False)
                return DEFAULT_SCALAR_HANDLERS["Just"]("Just", [value])
        return Scalar({"kind": "null", "type": "Date"}, "Date", True)
