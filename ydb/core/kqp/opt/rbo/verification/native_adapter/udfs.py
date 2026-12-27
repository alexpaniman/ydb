"""Interpret normalized YQL UDF applications with checked configurations and signatures."""

from calendar import monthrange
from datetime import date, timedelta
from functools import cache
import re

from rbo_verifier import regexp
from rbo_verifier.ir import DOUBLE_TESTS, NATIVE_UDF_FINGERPRINT_PREFIX, RE2_FILTER_PREFIX
from rbo_verifier.types import (
    ASCII_CASE, EPOCH_UNITS, FROM_UNITS, MAX_DATE, MICROS_PER_UNIT, TO_UNITS, TZ_TIMESTAMP, UNICODE_CASE, UNICODE_TEXT,
    UTC_TYPES, temporal_result,
)
from .archive import require, unhex
from .contracts import (
    BUILD_TIME, CALENDAR_FIELDS, CLOCK_FIELDS, DOUBLE_FUNCTIONS, MAKE_UTC, READ_UNITS, REVIEWED, START_PERIOD,
    ASCII_STRING_PREDICATES, STRING_PREDICATES, total_call,
)
from .scalars import Scalar, DEFAULT_SCALAR_HANDLERS


TM = "Resource<'DateTime2.TM'>"
EPOCH = date(1970, 1, 1)
PARSED_DATE = NATIVE_UDF_FINGERPRINT_PREFIX + "DateTime2.Parse.MakeDate"
# TKernelsRegistry::Parse calls LoadKernels without a version. Its
# default is MinLangVersion, independent of the SQL compilation context.
COLUMN_KERNEL_LANGUAGE_VERSION = 202501
# Private to lowering. Only a mandatory filter can turn this into a scan
# effect. It has no scalar interpretation in the verifier IR.
FILTER_INIT_ERROR = "filter_init_error"


def _parsed_date(pattern, text, language_version, *, kernel=False):
    require(pattern.expression["kind"] == "literal", "DateTime2.Parse needs a constant format")
    fmt = pattern.expression["value"]
    parts = re.findall(r"%[\s\S]?|[^%]+", fmt)
    directives = sorted(token for token in parts if token.startswith("%") and token != "%%")
    scans = {"%Y": "(?P<year>[0-9]{4})", "%m": "(?P<month>[0-9]{2})", "%d": "(?P<day>[0-9]{2})"}
    if "%z" in directives:
        require(language_version >= 202505, "DateTime2.Parse %z needs captured YQL 2025.05 or later")
        # A terminal numeric offset always sets the parser's offset. The Z
        # shortcut can retain a preceding offset on a reused parser instance.
        require(parts[-1] == "%z" and text.expression["kind"] == "literal"
                and not text.expression["value"].endswith("Z"), "expected a terminal numeric offset in a literal")
        directives.remove("%z")
        scans["%z"] = "(?P<offset>[+-](?:[01][0-9]|2[0-3])(?::?[0-5][0-9])?)"
    require(directives == ["%Y", "%d", "%m"], "DateTime2.Parse needs one numeric year, month and day")
    # TParse checks DateTimeFormatZ while constructing its scanners.
    # Even a NULL input to the comparison cannot skip kernel setup.
    if kernel and "%z" in scans and COLUMN_KERNEL_LANGUAGE_VERSION < 202505:
        return Scalar({"kind": FILTER_INIT_ERROR}, "Date", True)
    if text.expression["kind"] == "literal":
        regex = "".join(scans.get(token, re.escape("%" if token == "%%" else token)) for token in parts)
        match = re.fullmatch(regex, text.expression["value"])
        if match is None:
            return Scalar({"kind": "null", "type": "Date"}, "Date", True)
        fields = {k: int(match[k]) for k in ("year", "month", "day")}
        # Native TM stores the year in twelve bits. Keep wider years abstract.
        if fields["year"] < 4096:
            try:
                day = (date(**fields) - EPOCH).days
            except ValueError:
                day = -1
            # TM validates the local date before subtracting the offset.
            # At midnight only a positive offset changes the UTC day.
            if "%z" in scans and 0 <= day < MAX_DATE:
                offset = match["offset"].replace(":", "")
                day -= int(offset) > 0
            if 0 <= day < MAX_DATE:
                value = Scalar({"kind": "literal", "type": "Date", "value": day}, "Date", False)
                return DEFAULT_SCALAR_HANDLERS["Just"]("Just", [value])
            return Scalar({"kind": "null", "type": "Date"}, "Date", True)
    # This validated UTC parser is total on String. Equal calls share both
    # the optional presence bit and the date. Keep the format as an argument.
    return Scalar({"kind": "opaque", "fingerprint": PARSED_DATE,
                   "args": [pattern.expression, text.expression], "type": "Date", "nullable": True}, "Date", True)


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

    def check(self, node_id, name, args, result, *, user=(), blocks=False, automap=True,
              optional_last=False, strict=True):
        # Check both copies of the signature, including per-argument flags.
        key = (node_id, name, args, result, user, blocks, automap, optional_last, strict)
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
        printed = list(args)
        if automap:
            printed[0] += "{Flags:AutoMap}"
        if optional_last:
            printed[-1] = "[" + printed[-1] + "]"
        signature = "Callable<(" + ",".join(printed) + ")->" + result + ">"
        _annotation(self.nodes[node_id], 12, signature)
        _annotation(self.nodes[cached], 9, f"Type<{signature}>")
        header, ret, *params = self.children(cached, "Callable", 2 + len(args), "CallableType")
        if optional_last:
            count, = self.children(header, "List", 1)
            require(self.lowerer.atom(count) == "1", "expected one optional Udf argument")
        else:
            self.children(header, "List", 0)
        desc, = self.children(ret, "List", 1)
        self.descriptor(desc, result)
        for i, (param, expected) in enumerate(zip(params, args)):
            desc, *flags = self.children(param, "List", 3 if automap and i == 0 else 1)
            require([self.lowerer.atom(flag) for flag in flags] == (["", "1"] if automap and i == 0 else []),
                    "Udf argument flags differ")
            self.descriptor(desc, expected)
        names = (("blocks",) if blocks else ()) + (("strict",) if strict else ())
        for setting, expected in zip(self.children(settings, "List", len(names)), names):
            flag, = self.children(setting, "List", 1)
            require(self.lowerer.atom(flag) == expected, "Udf settings differ")
        self.validated.add(key)

    def application(self, node_id, name, args, result, *, optional_last=False, infer=None, **settings):
        size = 1 + len(args)
        if optional_last and len(self.nodes[node_id]["children"]) == size - 1:
            size -= 1
        udf, *operands = self.children(node_id, "Callable", size, "Apply")
        self.check(udf, name, args, result, optional_last=optional_last, **settings)
        # A copied OLAP program can drop annotations on both the Apply and
        # its children. The callable and cached descriptors above are still
        # mandatory. For a missing child type check its actual inferred slot.
        if infer is None or self.nodes[node_id]["type"] is not None:
            _value_type(self.nodes[node_id], result)
        for child, expected in zip(operands, args):
            if infer is None or self.nodes[child]["type"] is not None:
                _value_type(self.nodes[child], expected)
            else:
                value = infer(child)
                require(value.signature == (expected.removesuffix("?"), expected.endswith("?")),
                        "kernel argument differs from Udf signature")
        return operands

    def name(self, node_id, *, application="Apply"):
        node = self.nodes[node_id]
        require(node["kind"] == "Callable" and unhex(node["content_hex"]) == application and node["children"],
                "expected Udf application")
        udf = self.children(node["children"][0], "Callable", 8, "Udf")
        return self.lowerer.atom(udf[0])

    def kernel_result(self, node_id):
        """Only infer results of calls checked again against the UDF signature."""
        node = self.nodes[node_id]
        if unhex(node["content_hex"]) == "NamedApply":
            name = self.name(node_id, application="NamedApply")
            return ("Bool", False) if name in STRING_PREDICATES or name in ASCII_STRING_PREDICATES else None
        require(node["children"], "expected a kernel callable")
        fn = self.nodes[node["children"][0]]
        if fn["kind"] == "Callable" and unhex(fn["content_hex"]) == "AssumeStrict":
            return ("Bool", False)
        name = self.name(node_id)
        if name in regexp.OPERATIONS or name in STRING_PREDICATES:
            return ("Bool", False)
        if name in UNICODE_TEXT:
            return ("Uint64" if name == "Unicode.GetLength" else "Utf8", False)
        return None

    def tree(self, node, shape):
        if isinstance(shape, str):
            require(self.lowerer.atom(node) == shape, "Udf descriptor atom differs")
        else:
            op, *args = shape
            children = self.children(node, "List" if op is None else "Callable", len(args), op)
            for child, expected in zip(children, args):
                self.tree(child, expected)

    def configured_udf(self, node, name, callable_type, cached, options):
        atom, config, user, extra, ty, config_type, tail, settings = self.children(node, "Callable", 8, "Udf")
        _annotation(self.nodes[node], 12, callable_type)
        _annotation(self.nodes[ty], 9, f"Type<{callable_type}>")
        for actual, expected in ((atom, name), (user, ("VoidType",)), (extra, ""), (tail, ""),
                                 (ty, cached), (settings, options)):
            self.tree(actual, expected)
        return config, config_type

    def re2_predicate(self, node_id, operand, name, *, kernel=False):
        """Check the UDF signature and both copies of the RE2 configuration."""
        fn, data = self.children(node_id, "Callable", 2, "Apply")
        signature = "Callable<(String?)->Bool>"
        if name == "Like":
            _annotation(self.nodes[fn], 12, signature)
            fn, = self.children(fn, "Callable", 1, "AssumeStrict")
        if self.nodes[node_id]["type"] is not None:
            _value_type(self.nodes[node_id], "Bool")
        config, name = self._re2_pattern(fn, name, signature)
        pattern = operand(config)
        require(pattern.signature == ("String", False), "expected required String RE2 pattern")
        if pattern.expression["kind"] != "literal":
            version = self.lowerer.raw.get("language_version")
            require(version and name in regexp.OPERATIONS and pattern.expression["kind"] in {"column", "parameter"},
                    "dynamic RE2 pattern requires a captured language version and a direct input")
            value = operand(data)
            require(value.signature == ("String", True), f"{name} needs Optional<String>")
            # A malformed pattern can raise, including at initialization.
            # Admission checks the complete short-circuit expression, the
            # read and evaluation location before relating successful calls.
            return Scalar({"kind": "opaque", "fingerprint": f"{RE2_FILTER_PREFIX}{version}:{name}",
                           "args": [value.expression, pattern.expression], "type": "Bool", "nullable": False},
                          "Bool", False)
        text = pattern.expression["value"]
        if name in {"Like", "ILike"}:
            require(re.fullmatch(regexp.LIKE_PATTERN, text), "unsupported compiled LIKE pattern")
        else:
            parsed = regexp.parse(text)
            if parsed is None and regexp.unbalanced_groups(text):
                version = self.lowerer.raw.get("language_version")
                value = operand(data)
                require(version and value.signature == ("String", True) and value.expression["kind"] == "column",
                        "unsupported RE2 pattern without a language version and a direct String column")
                # ShouldFailOnInvalidRegexp with the default pre-2025.03
                # failure probability (zero). A failed RE2 matches nothing.
                if (COLUMN_KERNEL_LANGUAGE_VERSION if kernel else version) < 202503:
                    return Scalar({"kind": "literal", "type": "Bool", "value": False}, "Bool", False)
                return Scalar({"kind": FILTER_INIT_ERROR}, "Bool", False)
            require(parsed is not None,
                    "unsupported RE2 pattern: invalid expressions can fail differently after OLAP pushdown")
            # With no alternation or mode flags, ^ and $ anchor the
            # entire expression to the exact start and end of input.
            if parsed.start and parsed.end:
                name = "Re2.Match"
        value = operand(data)
        require(value.signature == ("String", True), f"{name} needs Optional<String>")
        return Scalar({"kind": "text_call", "name": name, "args": [value.expression, pattern.expression],
                       "type": "Bool", "nullable": False}, "Bool", False)

    def _re2_pattern(self, fn, name, signature):
        """Recover the configuration only after checking the mode and options."""

        def desc(name):
            if name.endswith("?"):
                return ("OptionalType", desc(name[:-1]))
            return ("DataType", name)

        empty = (None,)
        cached_match = ("CallableType", empty, (None, desc("Bool")), (None, desc("String?")))
        operation = "Re2.Match" if name == "Like" else name
        config, config_type = self.configured_udf(fn, operation, signature, cached_match, empty)
        fields = ("Utf8", "PosixSyntax", "LongestMatch", "LogErrors", "MaxMem", "Literal", "NeverNl", "DotNl",
                  "NeverCapture", "CaseSensitive", "PerlClasses", "WordBoundary", "OneLine")
        types = {f: "Uint64" if f == "MaxMem" else "Bool" for f in fields}
        struct = ("StructType", *((None, f, desc(types[f])) for f in sorted(fields)))
        printed = "Struct<" + ",".join(f"'{f}':{types[f]}" for f in sorted(fields)) + ">"
        config_name = f"Tuple<String,{printed}?>"
        self.tree(config_type, ("TupleType", desc("String"), ("OptionalType", struct)))
        _annotation(self.nodes[config_type], 9, f"Type<{config_name}>")
        _annotation(self.nodes[config], 2, config_name)
        pattern_call, optional = self.children(config, "List", 2)
        _annotation(self.nodes[optional], 8, f"Optional<{printed}>")
        item = self.nodes[optional]["type"]["item"]
        require(item["kind"] == 3 and item["text"] == printed and len(item["items"]) == len(types),
                "RE2 options struct differs from the configuration type")
        for field, key in zip(item["items"], sorted(types)):
            require(unhex(field["name_hex"]) == key, "RE2 option name differs from the configuration type")
            _value_type(field, types[key])
        if name != "Like":
            # ValidateRegexp can turn an invalid pattern into an error.
            # ColumnShard can run a different language version. Share a
            # total function only for default settings and checked syntax.
            descriptor, = self.children(optional, "Callable", 1, "Nothing")
            self.tree(descriptor, ("OptionalType", struct))
            _annotation(self.nodes[descriptor], 9, f"Type<{printed}?>")
            callee = unhex(self.nodes[pattern_call]["content_hex"])
            require(callee in {"String", "Member", "Parameter"}, "unsupported RE2 pattern source")
            self.children(pattern_call, "Callable", 1 if callee == "String" else 2, callee)
            _value_type(self.nodes[pattern_call], "String")
            return pattern_call, name

        # Compiled LIKE instead supplies explicit CaseSensitive options
        # and a Re2.PatternFromLike application as its pattern.
        options_call, = self.children(optional, "Callable", 1, "Just")
        opt, positional, named = self.children(options_call, "Callable", 3, "NamedApply")
        _annotation(self.nodes[options_call], 3, printed)
        opt_signature = "Callable<([" + ",".join(f"'{f}':{types[f]}?" for f in fields) + "])->" + printed + ">"
        opt_cached = ("CallableType", (None, str(len(fields))), (None, struct),
                      *((None, desc(types[f] + "?"), f) for f in fields))
        void, void_type = self.configured_udf(opt, "Re2.Options", opt_signature, opt_cached, (None, (None, "strict")))
        for actual, expected in ((void, ("Void",)), (void_type, ("VoidType",)), (positional, empty)):
            self.tree(actual, expected)
        field, = self.children(named, "Callable", 1, "AsStruct")
        key, option = self.children(field, "List", 2)
        require(self.lowerer.atom(key) == "CaseSensitive", "unexpected RE2 option")
        flag, = self.children(option, "Callable", 1, "Just")
        value, = self.children(flag, "Callable", 1, "Bool")
        sensitive = self.lowerer.atom(value)
        require(sensitive in ("true", "false"), "invalid RE2 CaseSensitive value")

        pattern_fn, literal = self.children(pattern_call, "Callable", 2, "Apply")
        _value_type(self.nodes[pattern_call], "String")
        pattern_cached = ("CallableType", (None, "1"), (None, desc("String")), (None, desc("String")),
                          (None, desc("String?")))
        void, void_type = self.configured_udf(pattern_fn, "Re2.PatternFromLike", "Callable<(String,[String?])->String>", pattern_cached, empty)
        self.tree(void, ("Void",))
        self.tree(void_type, ("VoidType",))
        return literal, "Like" if sensitive == "true" else "ILike"

    def round_call(self, node_id, operand, *, named=False):
        """Check both copies of the optional, named Precision parameter."""
        if named:
            fn, positional, options = self.children(node_id, "Callable", 3, "NamedApply")
            source, = self.children(positional, "List", 1)
            _annotation(self.nodes[positional], 2, "Tuple<Double>")
            pair, = self.children(options, "Callable", 1, "AsStruct")
            _annotation(self.nodes[options], 3, "Struct<'Precision':Int32?>")
            fields = self.nodes[options]["type"]["items"]
            require(len(fields) == 1 and unhex(fields[0]["name_hex"]) == "Precision",
                    "unexpected Math.Round option descriptor")
            _value_type(fields[0], "Int32?")
            name, precision = self.children(pair, "List", 2)
            require(self.lowerer.atom(name) == "Precision", "unexpected Math.Round parameter")
        else:
            count = len(self.nodes[node_id]["children"])
            require(count in (2, 3), "Math.Round expects a number and optional precision")
            fn, source, *extra = self.children(node_id, "Callable", count, "Apply")
            precision = extra[0] if extra else None
        signature = "Callable<(Double{Flags:AutoMap},['Precision':Int32?])->Double>"
        double = ("DataType", "Double")
        cached = ("CallableType", (None, "1"), (None, double), (None, double, "", "1"),
                  (None, ("OptionalType", ("DataType", "Int32")), "Precision"))
        config, config_type = self.configured_udf(fn, "Math.Round", signature, cached, (None, (None, "strict")))
        self.tree(config, ("Void",))
        self.tree(config_type, ("VoidType",))
        _value_type(self.nodes[node_id], "Double")
        _value_type(self.nodes[source], "Double")
        if precision is None:
            shift = {"kind": "literal", "type": "Int32", "value": 0}
        else:
            _value_type(self.nodes[precision], "Int32?")
            supplied = operand(precision)
            shift = supplied.guaranteed_value or supplied.expression
        return Scalar({"kind": "round_double", "left": operand(source).expression, "right": shift,
                       "type": "Double", "nullable": False}, "Double", False)

    def automap_user_type(self, udf, source):
        # AutoMap retains the original optional user type after moving
        # the required call into a Map. The full descriptor is checked below.
        user_type = self.nodes[udf]["children"][2]
        annotation = self.nodes[user_type]["type"] or {}
        optional = annotation.get("text") == f"Type<Tuple<Tuple<{source}?>,Struct<>,Tuple<>>>"
        return (source + ("?" if optional else ""),)

    def calendar_field(self, node_id, name, operand):
        # A TM may carry a non-UTC timezone. Only consume a directly
        # checked Split of one of the three timezone-free instant types.
        udf, split = self.children(node_id, "Callable", 2, "Apply")
        _, src = self.children(split, "Callable", 2, "Apply")
        arg = operand(src)
        require(arg.type in UTC_TYPES and not arg.nullable, "expected required UTC input to Split")
        self.application(split, "DateTime2.Split", (arg.type,), TM, user=(arg.type,), blocks=True)
        if name in CALENDAR_FIELDS:
            kind = CALENDAR_FIELDS[name]
            settings = {"user": self.automap_user_type(udf, arg.type)}
        else:
            kind = MAKE_UTC[name]
            settings = {"blocks": True}
        result = temporal_result(kind, arg.type)
        self.application(node_id, name, (TM,), result, **settings)
        return Scalar({"kind": kind, "arg": arg.expression, "type": result, "nullable": False}, result, False)

    def time_conversion(self, node_id, name, operand):
        udf, src = self.children(node_id, "Callable", 2, "Apply")
        arg = operand(src)
        kind = CLOCK_FIELDS.get(name) or READ_UNITS.get(name) or BUILD_TIME[name]
        result = temporal_result(kind, arg.type)
        require(result is not None, f"invalid {name} source")
        source = arg.type + ("?" if arg.nullable else "")
        nullable = arg.nullable or kind in FROM_UNITS
        if kind in FROM_UNITS:
            require(not arg.nullable, "time constructor expects AutoMap of its input")
            self.application(node_id, name, (source,), result + "?", blocks=True)
            if (kind == "interval_from_days" and arg.expression["kind"] == "literal"
                    and abs(arg.expression["value"]) < MAX_DATE):
                interval = Scalar({"kind": "literal", "type": "Interval",
                                   "value": arg.expression["value"] * MICROS_PER_UNIT["Date"]}, "Interval", False)
                return DEFAULT_SCALAR_HANDLERS["Just"]("Just", [interval])
        elif kind in TO_UNITS and TO_UNITS[kind] not in EPOCH_UNITS:
            require(not arg.nullable, "interval conversion expects AutoMap of its input")
            self.application(node_id, name, (source,), result, user=self.automap_user_type(udf, source))
        else:
            self.application(node_id, name, (source,), result + ("?" if nullable else ""),
                             user=(source,), blocks=True, automap=False)
        return Scalar({"kind": kind, "arg": arg.expression, "type": result, "nullable": nullable}, result, nullable)

    def unicode_substring(self, node_id, operand, *, infer):
        src, *bounds = self.application(node_id, "Unicode.Substring", ("Utf8", "Uint64?", "Uint64?"),
                                        "Utf8", blocks=True, optional_last=True, infer=infer)
        args = [operand(src).expression]
        for bound in bounds:
            value = operand(bound)
            args.append(value.guaranteed_value or value.expression)
        if len(bounds) == 1:
            args.append({"kind": "null", "type": "Uint64"})
        if args[0]["kind"] == "literal" and all(a["kind"] in {"literal", "null"} for a in args[1:]):
            text = args[0]["value"]
            start = args[1].get("value", 0)
            size = args[2].get("value", len(text))
            return Scalar({"kind": "literal", "type": "Utf8", "value": text[start:start + size]}, "Utf8", False)
        return Scalar({"kind": "text_call", "name": "Unicode.Substring", "args": args,
                       "type": "Utf8", "nullable": False}, "Utf8", False)

    def named(self, node_id, operand):
        name = self.name(node_id, application="NamedApply")
        if name == "Math.Round":
            return self.round_call(node_id, operand, named=True)
        require(name in STRING_PREDICATES or name in ASCII_STRING_PREDICATES, "unsupported named Udf")
        return self.string_predicate(node_id, name, operand, named=True)

    def string_predicate(self, node_id, name, operand, *, named=False, infer=None):
        signature = ("String?", "String")
        blocks = name == "String.Contains" or name in ASCII_STRING_PREDICATES
        if named:
            fn, positional, options = self.children(node_id, "Callable", 3, "NamedApply")
            self.check(fn, name, signature, "Bool", automap=False, blocks=blocks)
            self.children(options, "Callable", 0, "AsStruct")
            _annotation(self.nodes[options], 3, "Struct<>")
            src, pattern = self.children(positional, "List", 2)
            if self.nodes[node_id]["type"] is not None:
                _value_type(self.nodes[node_id], "Bool")
            if self.nodes[node_id]["type"] is not None or self.nodes[positional]["type"] is not None:
                _annotation(self.nodes[positional], 2, "Tuple<String?,String>")
        else:
            src, pattern = self.application(node_id, name, signature, "Bool", automap=False, blocks=blocks, infer=infer)
        text, needle = operand(src), operand(pattern)
        require(text.signature == ("String", True) and needle.signature == ("String", False),
                "string predicate operands disagree with the callable signature")
        if name in ASCII_STRING_PREDICATES:
            op = ASCII_STRING_PREDICATES[name]
            return DEFAULT_SCALAR_HANDLERS[op](op, [text, needle])
        if text.guaranteed_value is not None:
            text = Scalar(text.guaranteed_value, "String", False)
        op = STRING_PREDICATES[name]
        result = DEFAULT_SCALAR_HANDLERS[op](op, [text, needle])
        if not result.nullable:
            return result
        # Unlike the builtins, the UDFs return false for an absent haystack.
        no_match = Scalar({"kind": "literal", "type": "Bool", "value": False}, "Bool", False)
        return DEFAULT_SCALAR_HANDLERS["Coalesce"]("Coalesce", [result, no_match])

    def scalar(self, node_id, operand, *, kernel=False):
        if kernel:
            # Signature inference and evaluation must share the same lowered
            # arguments. Keep this cache local to the current lambda scope.
            operand = cache(operand)
        infer = operand if kernel else None
        fn = self.nodes[self.nodes[node_id]["children"][0]] if self.nodes[node_id]["children"] else None
        if fn and fn["kind"] == "Callable" and unhex(fn["content_hex"]) == "AssumeStrict":
            return self.re2_predicate(node_id, operand, "Like")
        name = self.name(node_id)
        if name in regexp.OPERATIONS:
            return self.re2_predicate(node_id, operand, name, kernel=kernel)
        if name == "Math.Round":
            return self.round_call(node_id, operand)
        contract = REVIEWED.get(name) or self.lowerer.assumed_udfs.get(name)
        if contract is not None:
            operands = self.application(node_id, name, contract.args, contract.result,
                                        automap=contract.automap, blocks=contract.blocks, strict=contract.strict)
            values = [operand(child) for child in operands]
            require(tuple(v.type + ("?" if v.nullable else "") for v in values) == contract.args,
                    "Udf operand types differ from the contract")
            if name == "String.HexDecode":
                value = values[0]
                if value.expression["kind"] == "null":
                    return value
                literal = value.guaranteed_value
                if literal and literal["kind"] == "literal":
                    encoded = literal["value"]
                    if not re.fullmatch(r"(?:[0-9a-fA-F]{2})*", encoded):
                        return Scalar({"kind": "null", "type": "String"}, "String", True)
                    try:
                        decoded = bytes.fromhex(encoded).decode("utf-8")
                    except UnicodeDecodeError:
                        pass  # The IR text literal carrier only represents UTF-8 bytes.
                    else:
                        text = Scalar({"kind": "literal", "type": "String", "value": decoded}, "String", False)
                        return DEFAULT_SCALAR_HANDLERS["Just"]("Just", [text])
            return total_call(name, values, contract.result)
        if name in STRING_PREDICATES:
            return self.string_predicate(node_id, name, operand, infer=infer)
        if name == "Unicode.Substring":
            return self.unicode_substring(node_id, operand, infer=infer)
        if name in UNICODE_TEXT:
            result = "Uint64" if name == "Unicode.GetLength" else "Utf8"
            args = self.application(node_id, name, ("Utf8",) * UNICODE_TEXT[name], result, blocks=True, infer=infer)
            return Scalar({"kind": "text_call", "name": name, "args": [operand(a).expression for a in args],
                           "type": result, "nullable": False}, result, False)
        if name in UNICODE_CASE or name in ASCII_CASE:
            carrier = "Utf8" if name in UNICODE_CASE else "String"
            src, = self.application(node_id, name, (carrier,), carrier, blocks=True)
            arg = operand(src)
            if (name in {"Unicode.ToUpper", "Unicode.ToLower"} and arg.expression["kind"] == "literal"
                    and arg.expression["value"].isascii()):
                convert = str.upper if name == "Unicode.ToUpper" else str.lower
                return Scalar({**arg.expression, "value": convert(arg.expression["value"])}, "Utf8", False)
            return Scalar({"kind": "text_call", "name": name, "args": [arg.expression],
                           "type": carrier, "nullable": False}, carrier, False)
        if name in CALENDAR_FIELDS or name in MAKE_UTC:
            return self.calendar_field(node_id, name, operand)
        if name in CLOCK_FIELDS or name in READ_UNITS or name in BUILD_TIME:
            return self.time_conversion(node_id, name, operand)
        require(name in DOUBLE_FUNCTIONS, f"unsupported scalar Udf {name!r}")
        kind = DOUBLE_FUNCTIONS[name]
        result = "Bool" if kind in DOUBLE_TESTS else "Double"
        src, = self.application(node_id, name, ("Double",), result)
        return Scalar({"kind": kind, "arg": operand(src).expression,
                       "type": result, "nullable": False}, result, False)

    def period_start(self, source, handler, *, operand):
        """Check the complete Split -> StartOf -> MakeTzTimestamp resource path."""
        lam, bound, body = self.lowerer.lambda_body(handler)
        _value_type(lam, TZ_TIMESTAMP)
        _value_type(bound, TM)
        final, = self.application(body, "DateTime2.MakeTzTimestamp", (TM,), TZ_TIMESTAMP, blocks=True)
        require(final == bound["id"], "period output does not consume its own resource")
        _value_type(self.nodes[source], TM + "?")

        # Optional input is lowered to FlatMap(input, x -> StartOf(Split(x))).
        optional = unhex(self.nodes[source]["content_hex"]) == "FlatMap"
        if optional:
            src, inner = self.children(source, "Callable", 2, "FlatMap")
            handler, bound, source = self.lowerer.lambda_body(inner)
            _value_type(handler, TM + "?")
        name = self.name(source)
        require(name in START_PERIOD, "unreviewed calendar period boundary")
        _, split = self.children(source, "Callable", 2, "Apply")
        _, value = self.children(split, "Callable", 2, "Apply")
        if optional:
            require(value == bound["id"], "period Split does not consume its own input")
        else:
            src = value
        arg = operand(src)
        require(arg.type in UTC_TYPES and arg.nullable == optional, "period boundary needs a UTC input")
        self.application(split, "DateTime2.Split", (arg.type,), TM, user=(arg.type,), blocks=True)
        self.application(source, name, (TM,), TM + "?", user=(arg.type + ("?" if optional else ""),))
        return Scalar({"kind": START_PERIOD[name], "arg": arg.expression, "type": TZ_TIMESTAMP,
                       "nullable": True}, TZ_TIMESTAMP, True)

    def calendar_source(self, source, *, kernel):
        """Recognize optional TM inputs. The producer and consumer are checked together below."""
        node = self.nodes[source]
        ty = node["type"]
        if ty is not None:
            return ty["kind"] == 8 and ty["item"]["kind"] == 14
        if kernel and unhex(node["content_hex"]) == "Apply" and node["children"]:
            factory = self.nodes[node["children"][0]]
            return factory["kind"] == "Callable" and unhex(factory["content_hex"]) == "Apply"
        return False

    def calendar_operands(self, source, handler, missing=None, *, kernel=False):
        lam, bound, body = self.lowerer.lambda_body(handler)
        _value_type(bound, TM)
        if lam["type"] is not None:
            _value_type(lam, "Date?" if missing is not None else "Date")
        if missing is not None:
            _value_type(self.nodes[body], "Date?")
            body, = self.children(body, "Callable", 1, "Just")
            _value_type(self.nodes[missing], "Date?")
            descriptor, = self.children(missing, "Callable", 1, "Nothing")
            self.descriptor(descriptor, "Date?")
        arg, = self.application(body, "DateTime2.MakeDate", (TM,), "Date", blocks=True)
        require(arg == bound["id"], "MakeDate must consume the bound calendar resource")
        children = self.nodes[source]["children"]
        require(children, "expected a calendar resource producer")
        fn = self.nodes[children[0]]
        if fn["kind"] == "Callable" and unhex(fn["content_hex"]) == "Apply":
            factory, text = self.children(source, "Callable", 2, "Apply")
            udf, pattern = self.children(factory, "Callable", 2, "Apply")
            signature = f"Callable<(String{{Flags:AutoMap}})->{TM}?>"
            parse = ("CallableType", (None,), (None, ("OptionalType", ("ResourceType", "DateTime2.TM"))),
                     (None, ("DataType", "String"), "", "1"))
            cached = ("CallableType", (None, "1"), (None, parse), (None, ("DataType", "String")),
                      (None, ("OptionalType", ("DataType", "Uint16"))))
            config, ty = self.configured_udf(udf, "DateTime2.Parse", f"Callable<(String,[Uint16?])->{signature}>", cached, (None,))
            self.children(config, "Callable", 0, "Void")
            _annotation(self.nodes[config], 11, "Void")
            self.descriptor(ty, "Void")
            _annotation(self.nodes[factory], 12, signature)
            # ColumnShard can remove annotations from the application and
            # its data argument. The factory still declares both types and
            # calendar_date checks the inferred operand before translation.
            if not kernel or self.nodes[source]["type"] is not None:
                _value_type(self.nodes[source], TM + "?")
            if not kernel or self.nodes[text]["type"] is not None:
                _value_type(self.nodes[text], "String")
            _value_type(self.nodes[pattern], "String")
            return "DateTime2.Parse", pattern, text
        name = self.name(source)
        require(name in {"DateTime2.ShiftMonths", "DateTime2.ShiftYears"}, "unsupported calendar resource producer")
        split, amount = self.application(source, name, (TM, "Int32"), TM + "?", user=("Date", "Int32"))
        day, = self.application(split, "DateTime2.Split", ("Date",), TM, user=("Date",), blocks=True)
        return name, day, amount

    def calendar_date(self, source, handler, missing=None, *, operand, kernel=False):
        name, first, second = self.calendar_operands(source, handler, missing, kernel=kernel)
        if name == "DateTime2.Parse":
            pattern, text = operand(first), operand(second)
            require(pattern.signature == text.signature == ("String", False), "calendar parser expects two Strings")
            return _parsed_date(pattern, text, self.lowerer.raw.get("language_version", 0), kernel=kernel)
        day, amount = operand(first).expression, operand(second).expression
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
