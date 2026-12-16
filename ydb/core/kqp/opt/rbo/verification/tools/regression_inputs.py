"""Materialize read-only regression SQL for the native capture command."""

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re


RBO = Path(__file__).resolve().parents[4] / "ut/rbo"


def section(source, begin, end):
    return source.split(begin, 1)[1].split(end, 1)[0]


def literals(source):
    return [s.strip() for s in re.findall(r'R"\((.*?)\)"', source, re.S)]


def _literal_concat(expression, definitions):
    """Resolve C++ strings and named literals joined by +. Reject other code."""
    term = r'"[^"\\]*"|\w+'
    if not re.fullmatch(rf'(?:{term})(?:\s*\+\s*(?:{term}))*', expression):
        raise ValueError(f"unsupported query construction: {expression}")
    parts = []
    for token in re.findall(term, expression):
        if token.startswith('"'):
            parts.append(token[1:-1])
        elif token in definitions:
            parts.append(definitions[token])
        else:
            raise ValueError(f"unknown SQL fragment: {token}")
    return "".join(parts)


def set_operation_examples(source):
    """Expand only the literal concatenations in the successful check() calls."""
    body = section(source, "Y_UNIT_TEST(ByNameAlignmentAndNullEqualSets)", "Y_UNIT_TEST(ReplaceAliasKeeps")
    table = literals(body)[0]
    if not table.startswith("CREATE TABLE `/Root/SetValues`") or not table.endswith(");"):
        raise ValueError("unexpected set operation fixture DDL")
    definitions = dict(re.findall(r'const TString (\w+) = "([^"\\]*)";', body))
    queries = []
    for arg in re.findall(r'check\((.*?),\s*"\[', body, re.S):
        if arg.startswith('R"(') and arg.endswith(')"'):
            sql, = literals(arg)
        else:
            sql = _literal_concat(arg, definitions)
        if not sql.startswith("SELECT ") or not sql.endswith(";"):
            raise ValueError("unexpected set operation query")
        queries.append("PRAGMA YqlSelect = 'force';\n" + sql)
    if not queries or len(queries) != body.count("check("):
        raise ValueError("not all successful set operation checks were extracted")
    return table[:-1] + " WITH (Store = Column);", queries


def decimal_range_examples(source, *, column_store):
    """Expand literal comparisons and one symbolic comparison per operator."""
    table, = [ddl for ddl in literals(source) if ddl.startswith("CREATE TABLE ")]
    tests = re.findall(r'fixture\.Check\("([!=<>]+)", "([^"]+)",', source)
    if (not table.startswith("CREATE TABLE `/Root/DecimalRanges`") or not table.endswith(");")
            or not tests or len(tests) != source.count("fixture.Check(")):
        raise ValueError("unexpected Decimal range fixture")
    prefix = "PRAGMA YqlSelect = 'force';\n"
    select = "SELECT Id FROM `/Root/DecimalRanges` WHERE K "
    queries = [prefix + select + f'{op} Decimal("{value}", 10, 0);' for op, value in tests]
    operators = dict.fromkeys(op for op, _ in tests)
    queries.extend(prefix + "DECLARE $p AS Decimal(10,0);\n" + select + op + " $p;" for op in operators)
    if column_store:
        table = table[:-1] + " WITH (Store = Column);"
    return table, queries


def exclusive_range_examples():
    """Cover both key widths and all distinct predicates in KqpRboExclusiveRanges."""
    for dtype in ("Int32", "Int64"):
        point = f'{dtype}("42")'
        reversed_pair = (f'{dtype}("43")', f'{dtype}("41")')
        for composite in (False, True):
            name = "ExclusiveRange" + dtype + ("Pair" if composite else "")
            table = f"`/Root/{name}`"
            columns = "subkey Int32 NOT NULL, PRIMARY KEY (k, subkey)" if composite else "PRIMARY KEY (k)"
            ddl = f"CREATE TABLE {table} (k {dtype} NOT NULL, {columns});"
            if composite:
                predicates = ["k >= $p AND k <= $p", "k > $p AND k < $p",
                              "k = $p AND subkey >= 0 AND subkey <= 0", "k = $p AND subkey > 0 AND subkey < 0"]
            else:
                predicates = [f"k {lo} {x} AND k {hi} {x}" for x in (point, "$p")
                              for lo, hi in ((">", "<"), (">=", "<="), (">=", "<"), (">", "<="))]
                predicates += [f"k {lo} {x} AND k {hi} {y}" for x, y in (("$lo", "$hi"), reversed_pair)
                               for lo, hi in ((">", "<"), (">=", "<="))]
            queries = []
            for predicate in predicates:
                parameters = "".join(f"DECLARE {p} AS {dtype};\n" for p in ("$p", "$lo", "$hi") if p in predicate)
                queries.append(f"PRAGMA YqlSelect = 'force';\n{parameters}SELECT k FROM {table} WHERE {predicate};")
            yield name, ddl, queries


def decimal_join_examples(source):
    """Generate the two hash-join pragma variants of the Decimal regression SQL."""
    tables = [block for block in literals(source) if block.startswith("CREATE TABLE ")]
    if len(tables) != 3 or sum(t.count("CREATE TABLE ") for t in tables) != 7:
        raise ValueError("unexpected Decimal join fixture DDL")
    schema = [re.sub(r'\)\s*;', ') WITH (Store = Column);', t) for t in tables]
    queries = []
    ordinary = "l.K = r.K"
    required = "l.KR = r.KR"
    for mode in ("grace", "map"):
        prefix = ("PRAGMA YqlSelect='force'; PRAGMA ydb.CostBasedOptimizationLevel='0'; "
                  f"PRAGMA ydb.HashJoinMode='{mode}'; ")
        cases = [(kind, key) for key in (ordinary, required)
                 for kind in ("LEFT", "INNER", "LEFT SEMI", "LEFT ONLY")]
        cases.extend([("LEFT", ordinary + " AND l.N = r.N"), ("LEFT", ordinary + " AND l.K = r.K2"),
                      ("LEFT SEMI", "l.KR != r.KR"), ("LEFT ONLY", "l.KR != r.KR")])
        if mode == "grace":
            cases.extend([("RIGHT", ordinary), ("FULL", ordinary), ("LEFT", ordinary + " AND l.Marker < 20")])
        for kind, condition in cases:
            semi = kind in ("LEFT SEMI", "LEFT ONLY")
            marker = "CAST(NULL AS Int32)" if semi else "r.Marker"
            lhs = "CAST(l.KR AS Decimal(10,0)?)" if "l.KR" in condition else "l.K"
            rhs = "CAST(NULL AS Decimal(10,0))" if semi else lhs.replace("l.", "r.")
            query = (prefix + f"SELECT l.Marker AS zeta, {marker} AS alpha, {lhs} AS left_key, "
                     f"{rhs} AS right_key FROM `/Root/DecimalDirectLeft` AS l ")
            table = "`/Root/DecimalDirectRight` AS r"
            if semi:
                negated = "NOT " if kind == "LEFT ONLY" else ""
                query += f"WHERE {negated}EXISTS (SELECT 1 FROM {table} WHERE {condition});"
            else:
                query += f"{kind} JOIN {table} ON {condition};"
            queries.append(query)
            if (kind, condition) == ("LEFT", ordinary):
                queries.append(query.replace("DecimalDirectRight", "DecimalEmptyRight"))
        for outer, inner in (("Low", "High"), ("High", "Low")):
            for negated in ("", "NOT "):
                queries.append(prefix + f"SELECT l.Id AS id, l.K AS original_key FROM `/Root/DecimalDomain{outer}` AS l "
                               f"WHERE {negated}EXISTS (SELECT 1 FROM `/Root/DecimalDomain{inner}` AS r WHERE r.K=l.K);")
        prefix += "PRAGMA ydb.WindowFunctionsV2='true'; "
        queries.append(prefix + "SELECT Id AS id, KR AS original_key, COUNT(*) OVER (PARTITION BY KR) "
                       "AS value FROM `/Root/DecimalIdentityLeft`;")
        queries.append(prefix + "SELECT l.Id AS id, l.KR AS original_key, r.Marker AS value "
                       "FROM `/Root/DecimalIdentityLeft` AS l LEFT JOIN `/Root/DecimalIdentityRight` AS r "
                       "ON l.Id=r.N AND l.Marker<r.Marker AND l.Id!=4;")
    return schema, queries


def decimal_sum_examples():
    """Compare preserved sides and copying a shared mixed-sign Decimal SUM."""
    tables = [f"CREATE TABLE `/Root/{name}` (id Int64 NOT NULL, k Int64, v Decimal(34, 0), "
              "PRIMARY KEY(id)) WITH (Store = COLUMN);" for name in ("a", "b", "c")]
    prefix = "PRAGMA ydb.CostBasedOptimizationLevel='0';\nPRAGMA ydb.HashJoinMode='grace';\n"
    a, b = "`/Root/a` AS a", "`/Root/b` AS b"
    joins = [
        prefix + f"SELECT {result} FROM {left} {kind} JOIN {right} ON a.k = b.k;"
        for kind in ("LEFT", "RIGHT", "FULL")
        for left, right in ((a, b), (b, a))
        for result in ("SUM(a.v) AS x", "a.v AS x, b.v AS y")
    ]
    terms = (f"SELECT CAST(1 AS Decimal(35,0)) AS v FROM {a} CROSS JOIN {b} "
             "UNION ALL SELECT CAST(-1 AS Decimal(35,0)) AS v FROM `/Root/c`")
    reduction = f"SELECT SUM(v) AS x FROM ({terms})"
    shared = [
        prefix + reduction + ";",
        prefix + f"$s = ({reduction});\nSELECT x FROM $s UNION ALL SELECT x FROM $s;",
        prefix + f"{reduction} UNION ALL {reduction};",
    ]
    return tables, joins, shared


def integral_average_examples(kind):
    """Three-row AVG inputs near the limit of exact binary64 addition."""
    suffix = "ul" if kind == "Uint64" else "l"
    limit = 1 << 53
    predicates = [
        f"v BETWEEN 1{suffix} AND {limit // 2}{suffix}",
        f"v BETWEEN 1{suffix} AND 2{suffix} OR (id = 1 AND v = {limit - 2}{suffix})",
        f"v BETWEEN 1{suffix} AND 2{suffix} OR (id = 1 AND v = {limit}{suffix})",
    ]
    if kind == "Int64":
        predicates.extend((
            f"v BETWEEN -2l AND -1l OR (id = 1 AND v = {limit}l)",
            f"v BETWEEN -2l AND -1l OR (id = 1 AND v = -{limit - 2}l)",
            f"v BETWEEN -2l AND -1l OR (id = 1 AND v = -{limit}l)",
        ))
    for predicate in predicates:
        for key, group in (("", ""), ("k, ", " GROUP BY k")):
            yield (f"PRAGMA YqlSelect='force';\nSELECT {key}AVG(v) AS mean "
                   f"FROM `/Root/t{kind}` WHERE {predicate}{group};")


def distinct_deviation_examples(kind):
    """Compare direct and expanded integer STDDEV_SAMPLE over the same value set."""
    for column in ("v", "required_v"):
        for key, group in (("", ""), ("k, ", " GROUP BY k")):
            for predicate in ("", f" WHERE {column} BETWEEN 1 AND 3", f" WHERE {column} BETWEEN 1 AND 4"):
                yield ("PRAGMA YqlSelect='force';\n"
                       f"SELECT {key}STDDEV_SAMPLE(DISTINCT {column}) AS sd FROM `/Root/t{kind}`{predicate}{group};")


def integer_text_examples(integers):
    """Include nullable inputs, either byte carrier and cross-width round trips."""
    def select(term):
        return f"PRAGMA YqlSelect='force';\nSELECT {term} AS result FROM `/Root/t` WHERE k > 0 AND id > 3;"

    for column, target in integers.items():
        for source, carrier in (("s", "String"), ("t", "Utf8")):
            yield select(f"CAST({source} AS {target})")
            yield select(f"CAST({column} AS {carrier})")
            yield select(f"CAST(CAST({column} AS {carrier}) AS {target})")
            yield select(f"CAST(CAST(id AS {carrier}) AS {target})")
            yield (f"PRAGMA YqlSelect='force';\nSELECT id FROM `/Root/t` "
                   f"WHERE k > 0 AND CAST({source} AS {target}) IS NULL;")
    for source in ("s", "t", "r"):
        for op in ("Lower", "Upper", "Title"):
            yield select(f"String::AsciiTo{op}({source})")


CAST_SOURCES = ("Int32", "Uint64", "Double", "String", "Utf8", "Decimal(12,2)", "Bool", "Date", "Datetime", "Timestamp")


def scalar_cast_examples():
    """Nonidentity conversions accepted by SQL, with and without a NULL input."""
    targets = CAST_SOURCES + ("Int8", "Int64", "Float", "Decimal(20,4)", "Decimal(9,1)")
    time = {"Date", "Datetime", "Timestamp"}
    for form in ("optional", "required", "filter"):
        for i, source in enumerate(CAST_SOURCES):
            for target in targets:
                if source == target or (target in time and source in {"Double", "Bool", "Decimal(12,2)"}):
                    continue
                if target.startswith("Decimal") and source in time | {"Double", "Bool"}:
                    continue
                if target == "Bool" and source in time | {"Decimal(12,2)"}:
                    continue
                field = f"required{i}" if form == "required" else f"x{i}"
                value = f"CAST({field} AS {target})"
                if form == "filter":
                    query = f"SELECT id FROM `/Root/t1` WHERE {value} IS NULL OR id > 0l;"
                else:
                    query = f"SELECT id, {value} AS ans FROM `/Root/t1` WHERE id > 0l;"
                yield "PRAGMA YqlSelect = 'force';\n" + query


def double_cast_examples():
    """Narrow a Double before or after a checked rounding operation."""
    for column in ("x", "y"):
        for width in (8, 16, 32, 64):
            for kind in ("Int", "Uint"):
                cast = f"CAST({column} AS {kind}{width})"
                for term in (cast, f"CAST(Math::Round({column}) AS {kind}{width})"):
                    yield (f"PRAGMA YqlSelect='force';\nSELECT {term} AS result FROM `/Root/t` "
                           "WHERE k > 0 AND id > 3;")
                yield f"PRAGMA YqlSelect='force';\nSELECT id FROM `/Root/t` WHERE k > 0 AND {cast} IS NULL;"
        for precision in ("", ", 0", ", 2", ", -2", ", p", ", q", ", 1 AS Precision"):
            yield (f"PRAGMA YqlSelect='force';\nSELECT Math::Round({column}{precision}) AS result "
                   "FROM `/Root/t` WHERE k > 0 AND id > 3;")


def some_examples(table):
    """Keep row choice shared between required and optional arguments."""
    for keys, suffix in (("", ""), ("k, ", " GROUP BY k")):
        for terms in ("SOME(x) AS a", "SOME(z) AS a", "SOME(y) AS a",
                      "SOME(x) AS a, SOME(y) AS b, SOME(z) AS c",
                      "SOME(x) AS a, SOME(y) AS b, COUNT(x) AS n",
                      "SOME(x) AS a, SOME(id) AS b, MIN(k) AS m"):
            yield (f"PRAGMA YqlSelect='force';\nSELECT {keys}{terms} FROM `/Root/{table}` "
                   f"WHERE k > 0 AND id > 3{suffix};")


def extrema_examples(table):
    """Scalar, NULL-propagating extrema over common and mixed integer inputs."""
    for fn in ("GREATEST", "LEAST"):
        for args in ("x, y", "x, z", "x, y, z", "y, x, z, y"):
            yield (f"PRAGMA YqlSelect='force';\nSELECT {fn}({args}) AS result FROM `/Root/{table}` "
                   "WHERE k > 0 AND id > 3;")
        yield (f"PRAGMA YqlSelect='force';\nSELECT id FROM `/Root/{table}` "
               f"WHERE k > 0 AND {fn}(x, y, z) = z;")


def bitwise_examples(widths):
    """Cover both directions, out-of-range counts and mixed unsigned widths."""
    def select(term):
        return f"PRAGMA YqlSelect='force';\nSELECT {term} AS result FROM `/Root/t` WHERE k > 0 AND id > 3;"

    for width in widths:
        for column in (f"u{width}", f"i{width}"):
            for op in ("<<", ">>", "|<<", ">>|"):
                for count in (0, width - 1, width, "n"):
                    yield select(f"{column} {op} {count}")
        yield select(f"~u{width}")
        for other in widths:
            for op in ("&", "|", "^"):
                yield select(f"u{width} {op} v{other}")
        for term in (f"(u{width} |<< n) >>| n", f"(u{width} ^ v{width}) ^ v{width}",
                     f"(i{width} >> n) & 7u", f"~(u{width} & v{width})"):
            yield select(term)
            yield f"PRAGMA YqlSelect='force';\nSELECT id FROM `/Root/t` WHERE k > 0 AND ({term}) = 0u;"


def temporal_examples(periods=False):
    """Capture Split/Make, direct block calls and signed interval conversions."""
    calendar = ("GetYear", "GetMonth", "GetDayOfMonth", "GetDayOfWeek", "GetDayOfYear",
                "GetWeekOfYear", "GetWeekOfYearIso8601")
    clock = ("GetHour", "GetMinute", "GetSecond", "GetMillisecondOfSecond", "GetMicrosecondOfSecond")
    units = ("Seconds", "Milliseconds", "Microseconds")
    interval_units = ("Days", "Hours", "Minutes", *units)
    expressions = []
    for column in ("d", "dt", "ts", "a", "b", "c"):
        if periods:
            for period in ("Year", "Quarter", "Month", "Week", "Day"):
                expressions.append(f"DateTime::StartOf{period}({column})")
            continue
        for fn in (*calendar, *clock, "MakeDate", "MakeDatetime", "MakeTimestamp"):
            expressions.append(f"DateTime::{fn}({column})")
        for unit in units:
            expressions.append(f"DateTime::To{unit}({column})")
        for target in ("Date", "Datetime", "Timestamp", "Uint16", "Uint32", "Uint64", "Int64", "String"):
            expressions.append(f"CAST({column} AS {target})")
    if not periods:
        for field in ("iv", "required_iv"):
            for unit in interval_units:
                expressions.append(f"DateTime::To{unit}({field})")
        for prefix in ("", "required_"):
            for unit in interval_units:
                field = "i" if unit not in units else "k"
                expressions.append(f"DateTime::IntervalFrom{unit}({prefix}{field})")
            for unit in units:
                field = "u" if unit == "Seconds" else "w"
                expressions.append(f"DateTime::From{unit}({prefix}{field})")
    for term in expressions:
        yield f"PRAGMA YqlSelect='force';\nSELECT {term} AS result FROM `/Root/t` WHERE id > 3 AND k > 0;"


def unary_examples(columns):
    """Exercise sign operations at each width, nullable predicates and Math AutoMap."""
    numbers = [term for name in columns for term in (f"+{name}", f"-{name}", f"Abs({name})")]
    tests = ["a XOR b", "a XOR (id > 3)", "a XOR b XOR a", "(id > 3) XOR (k > 5)"]
    for arg in ("x", "y"):
        numbers.extend(f"Math::{op}({arg})" for op in ("Abs", "Floor", "Ceil", "Trunc", "Sqrt"))
        tests.extend(f"Math::{op}({arg})" for op in ("IsNaN", "IsFinite", "IsInf"))
        tests.extend(f"{arg} IS {negation}DISTINCT FROM {other}" for negation in ("", "NOT ")
                     for other in ("x", "y"))
        tests.extend([f"{arg} IN (0.0, 1.5)", f"{arg} NOT IN (0.0, 1.5)"])
    for term in numbers + tests:
        yield f"PRAGMA YqlSelect='force';\nSELECT {term} AS result FROM `/Root/t` WHERE k > 0 AND id > 3;"
    for term in [f"{number} > 0" for number in numbers] + tests:
        yield f"PRAGMA YqlSelect='force';\nSELECT id FROM `/Root/t` WHERE k > 0 AND ({term});"


def double_average_examples():
    """Keep stored and computed binary64 arguments separate from integer AVG."""
    for column in ("v", "required_v"):
        for argument in (column, f"({column} + 1.0)", f"({column} * 0.5)"):
            for key, group in (("", ""), ("k, ", " GROUP BY k")):
                for predicate in ("", " WHERE k > 0"):
                    for extra in ("", f", COUNT({column}) AS n", f", STDDEV_SAMPLE({column}) AS sd"):
                        yield ("PRAGMA YqlSelect='force';\n"
                               f"SELECT {key}AVG({argument}) AS mean{extra} FROM `/Root/t`{predicate}{group};")


def mixed_average_examples():
    """Split integer averages with and without a second binary64 reduction."""
    for first, second in (
        ("COUNT(DISTINCT id)", "AVG(w)"),
        ("AVG(DISTINCT w)", "AVG(v)"),
        ("AVG(DISTINCT v)", "AVG(w)"),
        ("AVG(DISTINCT v)", "AVG(DISTINCT w)"),
        ("AVG(DISTINCT x)", "AVG(w)"),
        ("SUM(DISTINCT x)", "AVG(v)"),
        ("MIN(DISTINCT x)", "AVG(DISTINCT w)"),
        ("AVG(DISTINCT w)", "AVG(x)"),
        ("AVG(DISTINCT v)", "SUM(DISTINCT x)"),
        ("AVG(DISTINCT v)", "MIN(x)"),
    ):
        for key, group in (("", ""), ("k, ", " GROUP BY k")):
            for predicate in ("", " WHERE x = 2.0"):
                for suffix in ("", " IS NULL"):
                    yield ("PRAGMA YqlSelect='force';\n"
                           f"SELECT {key}{first} AS a, {second}{suffix} AS b FROM `/Root/t`{predicate}{group};")


def filtered_average_examples():
    """Exercise required ranges, multiplicities and escaping alternatives."""
    for first, second, fixed in (
        ("AVG(DISTINCT v)", "SUM(DISTINCT x)", "x = 2.0"),
        ("AVG(v)", "MIN(DISTINCT x)", "x > 0.0"),
        ("AVG(v)", "AVG(DISTINCT x)", "x = 2.0"),
    ):
        for key, group in (("", ""), ("k, ", " GROUP BY k")):
            for predicate in (
                "v BETWEEN -100 AND 100",
                "v >= 0 AND 100000000 >= v",
                "v BETWEEN 1 AND 1000000000",
                "v = 0",
                "v = 1",
                "v = 7 OR v = 12",
                "v BETWEEN 1 AND 3 OR k = 1",
                "NOT (v < 1 OR v > 3)",
                "id BETWEEN 1 AND 2",
                "id BETWEEN 1 AND 3",
                "id BETWEEN 1 AND 3 AND v BETWEEN -100 AND 100",
                "id BETWEEN 1 AND 3 AND v = 9007199254740993",
            ):
                yield ("PRAGMA YqlSelect='force';\n"
                       f"SELECT {key}{first} AS a, {second} AS b FROM `/Root/t` "
                       f"WHERE {fixed} AND ({predicate}){group};")


def mixed_double_examples():
    """Split one or two sets across nullable and required floating arguments."""
    for reduced in ("COUNT", "SUM", "AVG", "MIN", "MAX"):
        for extra in ("COUNT", "SUM", "MIN", "AVG"):
            for first, second in (("v", "required_v"), ("required_v", "v")):
                for key, group in (("", ""), ("k, ", " GROUP BY k")):
                    for distinct in ("", "DISTINCT "):
                        select = (f"SELECT {key}{reduced}(DISTINCT {first}) AS reduced, "
                                  f"{extra}({distinct}{second}) AS extra FROM `/Root/t`")
                        # Extrema can observe many distinct nonzero values.
                        # Sums and averages can have one surviving argument.
                        left = "> 0.0" if reduced in {"MIN", "MAX", "COUNT"} else "= 2.0"
                        right = "> 0.0" if extra in {"MIN", "COUNT"} else "= 4.0"
                        for predicate in ("", f" WHERE {first} {left} AND {second} {right}"):
                            yield f"PRAGMA YqlSelect='force';\n{select}{predicate}{group};"


def double_presence_examples():
    """Distinguish observing an aggregate's presence from comparing its payload."""
    for op in ("SUM", "AVG", "MIN", "MAX"):
        reduction = f"{op}(DISTINCT v)"
        for extra in ("COUNT(required_v)", "COUNT(DISTINCT required_v)",
                      "SUM(required_v) IS NULL", "AVG(DISTINCT required_v) IS NULL"):
            for key, group in (("", ""), ("k, ", " GROUP BY k")):
                for test in ("IS NULL", "IS NOT NULL"):
                    yield ("PRAGMA YqlSelect='force';\n"
                           f"SELECT {key}{reduction} {test} AS observed, {extra} AS extra FROM `/Root/t`{group};")
            yield ("PRAGMA YqlSelect='force';\n"
                   f"SELECT id, {reduction} AS observed, {extra} AS extra FROM `/Root/t` GROUP BY id;")
        for predicate in ("IS NULL", "> 0.0"):
            yield ("PRAGMA YqlSelect='force';\n"
                   f"SELECT k, COUNT(required_v) AS n FROM `/Root/t` GROUP BY k HAVING {reduction} {predicate};")


def double_distinct_examples():
    """Include classes with tied payloads and predicates that make them impossible."""
    for column in ("v", "required_v"):
        for key, group in (("", ""), ("k, ", " GROUP BY k")):
            for predicate in ("", f" WHERE {column} > 0.0", f" WHERE {column} = 2.0"):
                for op in ("COUNT", "SUM", "MIN", "MAX", "AVG", "STDDEV_SAMPLE"):
                    yield ("PRAGMA YqlSelect='force';\n"
                           f"SELECT {key}{op}(DISTINCT {column}) AS reduced FROM `/Root/t`{predicate}{group};")
            yield f"PRAGMA YqlSelect='force';\nSELECT DISTINCT {key}{column} FROM `/Root/t`;"
            yield (f"PRAGMA YqlSelect='force';\nSELECT {key}{column}, COUNT(*) AS n FROM `/Root/t` "
                   f"GROUP BY {key}{column};")


def double_reduction_examples():
    """Include changed arguments, mixed folds and groups with no contributing value."""
    for column in ("v", "required_v"):
        for key, group in (("", ""), ("k, ", " GROUP BY k")):
            for predicate in ("", " WHERE k > 0"):
                for argument in (column, f"({column} + 1.0)", f"IF(k > 1, {column}, NULL)"):
                    lanes = [f"{op}({argument}) AS {name}" for op, name in
                             (("SUM", "s"), ("MIN", "mn"), ("MAX", "mx"), ("AVG", "mean"))]
                    for fields in (*lanes[:3], ", ".join(lanes) + f", COUNT({argument}) AS n"):
                        yield ("PRAGMA YqlSelect='force';\n"
                               f"SELECT {key}{fields} FROM `/Root/t`{predicate}{group};")


def mixed_moment_examples():
    """Keep the average of a narrow column alongside a wider, order-sensitive reduction."""
    for aggregate in ("AVG", "STDDEV_SAMP"):
        for observed, gate in (
            ("small_mean, m", ""),
            ("small_mean, m IS NULL AS missing", ""),
            ("small_mean, m IS NOT NULL AS present", ""),
            ("small_mean, n", ""),
            ("small_mean IS NOT NULL AS has_x, m IS NULL AS missing", ""),
            ("n", " WHERE m IS NOT NULL"),
        ):
            for suffix in ("", " ORDER BY k", " ORDER BY k LIMIT 1"):
                yield ("PRAGMA YqlSelect='force';\n"
                       f"SELECT k, {observed} FROM (\n"
                       f" SELECT d.k AS k, AVG(f.x) AS small_mean, {aggregate}(f.v) AS m, COUNT(f.x) AS n\n"
                       " FROM `/Root/facts` AS f JOIN `/Root/dims` AS d ON f.d = d.id\n"
                       " WHERE d.k > 0 GROUP BY d.k\n"
                       f") AS g{gate}{suffix};")


def joined_moment_examples():
    """A many-to-many join can wrap a private count with 2**32 rows on each side."""
    for aggregate in ("AVG", "STDDEV_SAMP"):
        for observed, gate in (
            ("n, m", ""),
            ("n", ""),
            ("n, m IS NULL AS missing", ""),
            ("n, m IS NOT NULL AS present", ""),
            ("n", " WHERE m IS NULL"),
            ("n", " WHERE m IS NOT NULL"),
        ):
            for suffix in ("", " ORDER BY k", " ORDER BY k LIMIT 1"):
                yield ("PRAGMA YqlSelect='force';\n"
                       f"SELECT k, {observed} FROM (\n"
                       f" SELECT d.k AS k, {aggregate}(f.v) AS m, COUNT(f.x) AS n\n"
                       " FROM `/Root/facts` AS f JOIN `/Root/dims` AS d ON f.d = d.k\n"
                       " WHERE d.k > 0 GROUP BY d.k\n"
                       f") AS g{gate}{suffix};")


def repeated_triple_examples():
    """Limit joined rows and distinct quantities independently via primary keys."""
    for source in ("f", "d"):
        facts, dims = "`/Root/facts` AS f", "`/Root/dims` AS d"
        left, right = (facts, dims) if source == "f" else (dims, facts)
        for rows, values in ((3, 2), (3, 3), (4, 2)):
            for output in ("STDDEV_SAMP(d.k) AS dev", "AVG(d.k) AS mean, STDDEV_SAMP(d.k) AS dev"):
                for suffix in ("", " ORDER BY k", " ORDER BY k LIMIT 1"):
                    yield ("PRAGMA YqlSelect='force';\n"
                           f"SELECT f.x AS k, {output}\n"
                           f"FROM {left} INNER JOIN {right} ON f.d = d.id\n"
                           f"WHERE f.id BETWEEN 1l AND {rows}l AND d.id BETWEEN 1l AND {values}l\n"
                           f" AND d.k BETWEEN 1l AND 100l GROUP BY f.x{suffix};")


def decimal_boundary_examples(precision, function="SUM"):
    """Direct and shared Decimal reductions on raw and computed inputs."""
    for argument in ("v", "v + v", "ABS(v)"):
        for key, group in (("", ""), ("k, ", " GROUP BY k")):
            query = f"SELECT {key}{function}({argument}) AS total FROM `/Root/t{precision}` WHERE k > 0{group}"
            prefix = "PRAGMA YqlSelect='force';\n"
            yield prefix + query + ";"
            yield prefix + f"$s = ({query});\nSELECT * FROM $s UNION ALL SELECT * FROM $s;"


def grouping_examples():
    for group in ("ROLLUP(a, b)", "CUBE(a, b)", "GROUPING SETS ((a, b), (a), (), ())"):
        for columns in ("a, b", "a, b, GROUPING(a,b) AS g", "a, b, COUNT(*) AS n",
                        "a, b, COUNT(DISTINCT id) AS n", "a, b, SUM(id) AS s, MAX(id) AS m"):
            yield f"PRAGMA YqlSelect = 'force';\nSELECT {columns} FROM `/Root/GroupingKeys` GROUP BY {group};"
    # Unlike id, b can repeat under different values of a. A grand total
    # must deduplicate b again when a disappears from the grouping keys.
    for group in ("ROLLUP(a)", "CUBE(a, b)", "GROUPING SETS ((a), (), ())"):
        yield ("PRAGMA YqlSelect = 'force';\nSELECT a, COUNT(DISTINCT b) AS n "
               f"FROM `/Root/GroupingKeys` GROUP BY {group};")


def global_scalar_schema():
    return [f"CREATE TABLE `/Root/{table}` (id Int64 NOT NULL, x Int64, PRIMARY KEY (id)) "
            "PARTITION BY HASH(id) WITH (STORE=COLUMN);" for table in ("lhs", "rhs")]


def global_scalar_examples():
    """Vary the source of the probe, the lookup's nullability and the observed prefix."""
    for field in ("id", "x"):
        scalar = f"(SELECT {field} FROM `/Root/rhs`)"
        prefix = "PRAGMA YqlSelect = 'force';\nSELECT "
        yield prefix + scalar + " AS k;"
        for select in (
            f"id AS k, {scalar} AS v FROM `/Root/lhs`",
            f"id AS k, {scalar} AS v FROM `/Root/rhs`",
            *(f"id AS k FROM `/Root/lhs` WHERE x {op} {scalar}" for op in ("=", "!=", "<")),
            f"id AS k FROM `/Root/rhs` WHERE x = {scalar}",
            f"k FROM (SELECT 1l AS k) AS t WHERE {scalar} = 7l",
        ):
            for suffix in ("", " ORDER BY k", " ORDER BY k LIMIT 1"):
                yield prefix + select + suffix + ";"


@dataclass(frozen=True)
class FilteredScalar:
    sql: str
    field: str
    probe_filter: str = ""
    lookup_filter: str = ""


def filtered_scalar_cases(*, distinct=False):
    """A missing probe can hide a scalar error only if it can miss two lookup rows."""
    select = "SELECT DISTINCT" if distinct else "SELECT"
    for field in ("id", "x"):
        scalar = f"({select} {field} FROM `/Root/rhs`)"
        for gate in ("id != 7l", "id != 7l AND id != 8l", "x IS NOT NULL"):
            for suffix in ("", " ORDER BY k", " ORDER BY k LIMIT 1"):
                sql = ("PRAGMA YqlSelect = 'force';\n"
                       f"SELECT id AS k, {scalar} AS v FROM `/Root/rhs` WHERE {gate}{suffix};")
                yield FilteredScalar(sql, field, probe_filter=gate)
    for gate in ("x IS NOT NULL", "x > 0l", "id > 0l"):
        for op in ("=", "!=", "<"):
            sql = ("PRAGMA YqlSelect = 'force';\n"
                   f"SELECT id AS k FROM `/Root/rhs` WHERE x {op} ({select} id FROM `/Root/rhs` WHERE {gate});")
            yield FilteredScalar(sql, "id", lookup_filter=gate)
    if distinct:
        for op in ("=", "!=", "<"):
            for gate in ("", "x IS NOT NULL", "x IS NULL"):
                where = f" WHERE {gate}" if gate else ""
                sql = ("PRAGMA YqlSelect='force';\n"
                       f"SELECT id AS k FROM `/Root/rhs` WHERE x {op} (SELECT DISTINCT x FROM `/Root/rhs`{where});")
                yield FilteredScalar(sql, "x", lookup_filter=gate)
        for gate in ("x IS NOT NULL", "x IS NULL", "x != 7l", "id != 7l", "x != 7l OR x IS NULL"):
            for field in ("id", "x"):
                sql = ("PRAGMA YqlSelect='force';\n"
                       f"SELECT DISTINCT x AS k, (SELECT DISTINCT {field} FROM `/Root/rhs`) AS v "
                       f"FROM `/Root/rhs` WHERE {gate};")
                yield FilteredScalar(sql, field, probe_filter=gate)


def filtered_scalar_examples(*, distinct=False):
    return (case.sql for case in filtered_scalar_cases(distinct=distinct))


def joined_scalar_examples():
    """Vary the rows needed to obtain two lookup occurrences without a probe."""
    lhs, rhs = "`/Root/lhs`", "`/Root/rhs`"
    prefix = "PRAGMA YqlSelect='force';\nSELECT "
    for table in (lhs, rhs):
        lookup = f"FROM {rhs} AS a INNER JOIN {table} AS b ON a.x = b.id"
        for field in ("a.id", "DISTINCT b.id"):
            for gate in ("x IS NOT NULL", "id != 7l", "id != 7l AND id != 8l", "id < 0l"):
                yield f"{prefix}id AS k, (SELECT {field} {lookup}) AS v FROM {rhs} WHERE {gate};"
        for suffix in ("", " ORDER BY k", " ORDER BY k LIMIT 1"):
            yield f"{prefix}id AS k FROM {rhs} WHERE x = (SELECT a.id {lookup}){suffix};"
        for gate in ("a.x IS NOT NULL", "a.id > 0l", "a.id > 0l AND b.id > 0l"):
            yield f"{prefix}a.id AS k, (SELECT id FROM {rhs} WHERE id > 0l) AS v {lookup} WHERE {gate};"

    lookup = f"FROM {rhs} AS a INNER JOIN {rhs} AS b ON a.x = b.id WHERE a.id < 0l AND b.id > 0l"
    for field in ("a.id", "DISTINCT b.id"):
        for gate in ("id = 0l", "id > 0l AND id != 7l", "id < 0l AND id != -7l", "x IS NOT NULL"):
            yield f"{prefix}id AS k, (SELECT {field} {lookup}) AS v FROM {rhs} WHERE {gate};"

    for table in (lhs, rhs):
        union = f"SELECT id FROM {rhs} WHERE id > 0l UNION ALL SELECT id FROM {table} WHERE id > 0l"
        for gate in ("x IS NOT NULL", "id != 7l", "id != 7l AND id != 8l", "id > 0l"):
            yield f"{prefix}id AS k, ({union}) AS v FROM {rhs} WHERE {gate};"


def olap_predicates(source, suite):
    """Keep the original order and skip commented C++ fixture lines."""
    block = section(source, "Y_UNIT_TEST(PredicatePushdown)", "Y_UNIT_TEST(PredicatePushdown_Datetime_QS)")
    data = section(block, "testData = {", "};")
    predicates = literals(re.sub(r"(?m)^\s*//.*$", "", data))
    if len(predicates) != 93 or len(set(predicates)) != 93:
        raise ValueError("unexpected PredicatePushdown fixture")
    push = "false" if suite.endswith("-off") else "true"
    for predicate in predicates:
        if suite.endswith("-not"):
            predicate = f"NOT ({predicate})"
        yield (f"PRAGMA Kikimr.OptEnableOlapPushdown = '{push}';\n"
               f"SELECT `timestamp` FROM `/Root/olapStore/olapTable` WHERE {predicate} ORDER BY `timestamp`;")


def mixed_datetime_predicates():
    instants = {"dt": "Date", "dt32": "Date32", "dtm": "Datetime", "dtm64": "Datetime64",
                "ts": "Timestamp", "ts64": "Timestamp64"}
    intervals = ("inter64", "CAST(inter64 AS Interval)")
    for column in instants:
        for other, target in instants.items():
            if column != other:
                yield f"CAST({column} AS {target}) = {other}"
            yield f"{column} > {other}"
            yield f"inter64 < {column} - {other}"
        for interval in intervals:
            yield f"{column} <= {column} + {interval}"
            yield f"{column} <= {interval} + {column}"
            yield f"{column} <= {column} - {interval}"
    for left in intervals:
        for right in intervals:
            for op in ("+", "-"):
                yield f"inter64 = {left} {op} {right}"


def olap_datetime(source, suite):
    """Keep the original numbers, including three predicates repeated in the block group."""
    block = section(source, "Y_UNIT_TEST(PredicatePushdown_Datetime_QS)", "Y_UNIT_TEST(")
    schema = re.sub(r"(?m)^\s*--.*$", "", literals(block)[0])
    predicates = []
    for name, count in (("testData", 28), ("testDataBlocks", 36)):
        data = section(block, name + " = {", "};")
        group = literals(re.sub(r"(?m)^\s*//.*$", "", data))
        if len(group) != count:
            raise ValueError(f"unexpected PredicatePushdown_Datetime_QS {name} fixture")
        predicates.extend(group)
    prefix, = literals(section(block, "auto queryPrefix =", "for (const auto& predicate"))
    if suite.endswith("-generated"):
        predicates = mixed_datetime_predicates()
    push = "false" if suite.endswith("-off") else "true"
    queries = []
    for predicate in predicates:
        if suite.endswith("-not"):
            predicate = f"NOT ({predicate})"
        queries.append(f"PRAGMA Kikimr.OptEnableOlapPushdown = '{push}';\n{' '.join(prefix.split())} {predicate};")
    return schema, queries


def regexp_examples():
    patterns = (".*foo.*", "foo.ar", "nomatch", "foo", "^foo$", "^.$", "foo..ar", ".*", "a.*b",
                "a$", "foo.+ar", "foox?ar", "[a-z]", "f[Oo]o", "[^a]", r"foo\.foo", "é")
    for full in (False, True):
        for column in ("str", "u_str"):
            for pattern in patterns:
                literal = json.dumps(pattern, ensure_ascii=False)
                predicate = f"Re2::Match({literal})({column})" if full else f"{column} REGEXP {literal}"
                yield ('PRAGMA Kikimr.OptEnableOlapPushdownRegexp = "true";\n'
                       f'SELECT id FROM `/Root/foo` WHERE {predicate} ORDER BY id;')


def unicode_examples():
    """Keep character indices distinct from byte offsets and exercise AutoMap on V."""
    for column in ("S", "V"):
        for expression in (
            "Unicode::GetLength({x})", "Unicode::Substring({x}, 1ul)", "Unicode::Substring({x}, 1ul, 2ul)",
            "Unicode::Substring({x}, Unicode::GetLength({x}) - 8)",
            "Unicode::Substring({x}, NULL, 0ul)", "Unicode::Substring({x}, 18446744073709551615ul)",
            'Unicode::ReplaceAll({x}, D, ""u)', 'Unicode::ReplaceAll({x}, "é"u, "xy"u)',
            'Unicode::ReplaceAll({x}, "a"u, "b"u)', "Unicode::Strip({x})",
            *("Unicode::To" + case + "({x})" for case in ("Lower", "Upper", "Title")),
            *("Unicode::Is" + prop + "({x})" for prop in
              ("Ascii", "Space", "Upper", "Lower", "Digit", "Alpha", "Alnum", "Hex")),
            *("String::" + fn + '({x}, "abc")' for fn in ("Contains", "StartsWith", "EndsWith")),
        ):
            yield (f"SELECT {expression.format(x=column)} AS result FROM `/Root/test` "
                   'WHERE D != "skip"u ORDER BY D, S;')


def keyed_self_scalar_examples():
    """Test whether every group with two lookup rows must reach a probe."""
    prefix = "PRAGMA YqlSelect='force';\nSELECT "
    for key in ("r.b = s.b", "r.d = s.d", "r.b = s.b AND r.c = s.c"):
        for project in (False, True):
            # With r.a > 0 a probe can miss at most one lookup row if
            # s.a > 1, but can miss a whole failing pair if s.a > 2.
            for table, outer, inner in (
                ("t1", "", ""), ("t1", "", "r.a > 0l"),
                ("t1", "s.a > 0l", "r.a > 0l"), ("t1", "s.a > 0l", "r.a > 1l"),
                ("t1", "s.a > 1l", "r.a > 0l"), ("t1", "s.a > 2l", "r.a > 0l"),
                ("t2", "", ""),
            ):
                body = key + (f" AND {inner}" if inner else "")
                scalar = f"(SELECT r.e FROM `/Root/{table}` AS r WHERE {body})"
                fields = f"s.a, {scalar} AS v" if project else "s.a"
                predicates = [p for p in (outer, "" if project else f"s.c > {scalar}") if p]
                where = " WHERE " + " AND ".join(predicates) if predicates else ""
                yield f"{prefix}{fields} FROM `/Root/t1` AS s{where} ORDER BY s.a;"

    # Each matching pair needs a distinct negative and positive primary key.
    scalar = ("(SELECT r.e FROM `/Root/t1` AS r INNER JOIN `/Root/t1` AS q "
              "ON r.c = q.a AND r.a = q.c WHERE r.a < 0l AND q.a > 0l AND r.b = s.b)")
    for where in ("", " WHERE s.a = 0l"):
        yield f"{prefix}s.a, {scalar} AS v FROM `/Root/t1` AS s{where} ORDER BY s.a;"


def keyed_page_examples():
    """Only keys 1 and 2 can cause an error. Earlier rows can hide them."""
    for group in ("r.b=s.b", "r.d=s.d", "r.b=s.b AND r.c=s.c"):
        for op, end, direction, sign in ((">", "<", "ASC", 1), ("<", ">", "DESC", -1)):
            for outer, offset in ((0, 0), (0, 1), (0, 2), (-1, 0), (-1, 1), (-2, 1), (1, 0), (1, 1)):
                yield f"""PRAGMA YqlSelect='force';
SELECT s.a, (SELECT r.e FROM `/Root/t1` AS r
             WHERE {group} AND r.a {op} 0l AND r.a {end} {3 * sign}l) AS v
FROM `/Root/t1` AS s WHERE s.a {op} {outer * sign}l ORDER BY s.a {direction} LIMIT 1 OFFSET {offset};"""


def text_size_cases():
    """Vary the byte check independently of the two-byte separator in the output."""
    for coalesce in (False, True):
        x, y = (f"COALESCE({v}, '')" if coalesce else v for v in ("a.x", "a.y"))
        left, right = f"LENGTH({x})", f"LENGTH({y})"
        pair = f"{left} + {right}"
        wide = f"CAST({left} AS Uint64) + CAST({right} AS Uint64)"
        for cond in (
            f"{pair} <= 4294967293u",
            f"{pair} <= 4294967294u",
            f"{left} + {left} <= 4294967293u",
            f"{left} + {left} <= 4294967292u",
            f"{left} + LENGTH(a.z) <= 4294967293u",
            f"{pair} + 2u <= 4294967295u",
            f"{wide} + 2ul <= 4294967295ul",
            f"{wide} + 3ul < 4294967297ul",
            f"4294967294ul > {right} + {left}",
            f"{pair} < 4294967294u OR {left} <= 10u",
            f"{pair} < 4294967294u OR a.id = 7l",
            f"{pair} <= 4294967293u AND a.id != 7l",
            f"{pair} + 1u <= 4294967294u",
            f"{left} + 2u + {right} <= 4294967295u",
            f"{left} + 1u + {right} <= 4294967294u",
            f"{left} + 1u + {right} <= 4294967295u",
            f"{left} + {right} + {right} <= 4294967293u",
            f"{left} + CAST({right} AS Uint64) + {right} <= 4294967293ul",
        ):
            yield ("PRAGMA YqlSelect = 'force';\n"
                   "SELECT a.id AS k, COALESCE(a.x, '') || ', ' || COALESCE(a.y, '') AS v\n"
                   "FROM `/Root/names` AS a CROSS JOIN `/Root/keys` AS b\n"
                   f"WHERE a.id = b.id AND ({cond}) ORDER BY k LIMIT 5;")


@dataclass(frozen=True)
class ScalarCase:
    sql: str
    required: bool
    null_safe_key: str | None = None
    sample_value: int | None = None
    required_after_decorrelation: bool | None = None


def global_page_cases():
    """Whether two lookup rows force a read of one shared scalar."""
    for field in ("id", "x", "DISTINCT x"):
        for probe in ("self", "other", "positive", "hide", "comparison", "nullable", "guarded"):
            table = "lhs" if probe == "other" else "rhs"
            lookup = " WHERE id > 0l" if probe == "positive" else ""
            scalar = f"(SELECT {field} FROM `/Root/rhs`{lookup})"
            select = f"id AS k, {scalar} AS v"
            condition = " WHERE id != 3l" if probe == "hide" else ""
            if probe in ("comparison", "nullable", "guarded"):
                select = "id AS k"
                operand = "x" if probe == "nullable" else "id"
                condition = f" WHERE {operand} > {scalar}"
                if probe == "guarded":
                    condition += " AND x IS NOT NULL"
            for skip in range(3):
                # Two distinct x values cannot both be NULL. A full sort
                # needs every filter result, even if the offset skips them all.
                required = {
                    "self": skip < 2, "other": False, "positive": skip < 2, "hide": skip == 0,
                    "comparison": True, "nullable": field == "DISTINCT x", "guarded": field == "DISTINCT x",
                }[probe]
                yield ScalarCase(f"PRAGMA YqlSelect = 'force';\nSELECT {select} FROM `/Root/{table}`"
                                 f"{condition} ORDER BY k LIMIT 1 OFFSET {skip};", required)


def global_gate_cases():
    """Conjuncts that retain at least one failing probe, or can hide them all."""
    # The sample uses keys 1 and 2. Positive keys are distinct, but
    # two different keys can have the same x, including NULL.
    for lookup, operand, gate, required, x in (
        ("id>0l", "id", "id>1l", True, None),
        ("id>0l", "id", "id>2l", False, None),
        ("id>0l", "id", "id!=2l AND id>0l", True, None),
        ("id>0l", "id", "id!=2l AND id>1l", False, None),
        ("id>0l", "id", "x>0l", False, None),
        ("x>0l", "id", "x>0l", True, 1),
        ("x>0l", "id", "x>1l", False, 1),
        ("x>0l", "x", "id!=2l", True, 1),
        ("id>0l", "x", "id!=2l", False, None),
        ("id>0l", "id", "x IS NULL OR x>0l", False, 0),
        ("x>0l", "id", "x IS NULL OR x>0l", True, 1),
        ("x>0l", "x", "x>0l", True, 1),
    ):
        test = f"{operand} > (SELECT x FROM `/Root/rhs` WHERE {lookup})"
        for condition in (f"{test} AND ({gate})", f"({gate}) AND {test}"):
            for skip in (0, 2):
                sql = ("PRAGMA YqlSelect = 'force';\n"
                       f"SELECT id AS k FROM `/Root/rhs` WHERE {condition} ORDER BY k LIMIT 1 OFFSET {skip};")
                yield ScalarCase(sql, required, sample_value=x)


def keyed_gate_cases():
    """Keep the filter with the scalar or push it down before the reattachment."""
    for key, lookup, operand, gate, required in (
        ("b", "r.a>0l", "s.a", "s.a>1l", True),
        ("b", "r.a>0l", "s.a", "s.a>2l", False),
        ("b", "r.a>0l", "s.a", "s.a!=2l AND s.a>0l", True),
        ("b", "r.a>0l", "s.a", "s.a!=2l AND s.a>1l", False),
        ("b", "r.e>0l", "s.e", "s.a!=2l", True),
        ("b", "r.a>0l", "s.e", "s.a!=2l", False),
        ("b", "r.e>0l", "s.a", "s.e>0l", True),
        ("b", "r.a>0l", "s.a", "s.e>0l", False),
        ("d", "r.a>0l", "s.a", "s.d IS NOT NULL", True),
        ("d", "r.a>0l", "s.a", "s.d>0l", False),
        ("d", "r.a>0l", "s.d", "s.a>1l", True),
        ("d", "r.a>0l", "s.d", "s.a>2l", False),
    ):
        test = f"{operand} > (SELECT r.e FROM `/Root/t1` AS r WHERE r.{key}=s.{key} AND {lookup})"
        for condition in (f"{test} AND ({gate})", f"({gate}) AND {test}"):
            for suffix in ("", " ORDER BY k LIMIT 1 OFFSET 2"):
                sql = ("PRAGMA YqlSelect = 'force';\n"
                       f"SELECT s.a AS k FROM `/Root/t1` AS s WHERE {condition}{suffix};")
                yield ScalarCase(sql, required, sample_value=1 if lookup == "r.e>0l" else None)


def scalar_branch_cases():
    """Mix OR, AND and NOT around a global or correlated scalar comparison."""
    # For the two-row controls use primary keys 1 and 2. At most one
    # row can bypass the comparison through a=1, but both can via a<=2.
    for key in ("", "r.b=s.b AND "):
        for lookup, operand, test, gate, required in (
            ("r.a>0l", "s.a", "{}", "s.a=1l", True),
            ("r.a>0l", "s.a", "{}", "s.a<=2l", False),
            ("r.e>0l", "s.e", "{}", "s.e IS NULL", True),
            ("r.a>0l", "s.e", "{}", "s.e IS NULL", False),
            ("r.e>0l", "s.a", "NOT ({})", "s.e<=0l", True),
            ("r.a>0l", "s.a", "NOT ({})", "s.e<=0l", False),
            ("r.a>0l", "s.a", "({} AND s.a>0l)", "s.a=1l", True),
            ("r.a>0l", "s.a", "({} AND s.a>2l)", "s.a=1l", False),
            ("r.e>0l", "s.e", "({} AND s.e IS NOT NULL)", "s.a=1l", True),
            ("r.a>0l", "s.e", "({} AND s.e IS NOT NULL)", "s.a=1l", False),
            ("r.a>0l", "s.a", "({} OR s.a=0l)", "s.a=1l", True),
            ("r.a>0l", "s.a", "({} OR s.a=2l)", "s.a=1l", False),
        ):
            scalar = f"{operand} > (SELECT r.e FROM `/Root/t1` AS r WHERE {key}{lookup})"
            branch = test.format(scalar)
            for condition in (f"{branch} OR {gate}", f"{gate} OR {branch}"):
                for suffix in ("", " ORDER BY k LIMIT 1 OFFSET 2"):
                    sql = ("PRAGMA YqlSelect = 'force';\n"
                           f"SELECT s.a AS k FROM `/Root/t1` AS s WHERE {condition}{suffix};")
                    yield ScalarCase(sql, required, sample_value=1 if lookup == "r.e>0l" else None)


def scalar_boolean_cases():
    """Use a required or nullable Bool directly as a filter decision."""
    for key in ("", "r.b = s.b AND "):
        for field in ("r.c", "r.d"):
            scalar = f"(SELECT {field} FROM `/Root/t1` AS r WHERE {key}r.a > 0l)"
            # Two positive primary keys cannot both equal 1. Keys 3 and
            # 4 can both avoid the scalar in every optional-read case.
            for predicate, required in (
                ("{}", True),
                ("NOT ({})", True),
                ("COALESCE({}, false)", True),
                ("COALESCE({}, true)", True),
                ("s.a != 1l AND {}", True),
                ("s.a < 3l AND {}", False),
                ("{} OR s.a = 1l", True),
                ("{} OR s.a > 0l", False),
                ("IF(s.a != 1l, {}, false)", True),
                ("IF(s.a = 1l, {}, false)", False),
                ("s.d AND {}", False),
                ("{} OR s.c", False),
                ("NOT (s.a = 1l OR ({} AND s.a > 0l))", True),
                ("NOT (s.a != 1l OR ({} AND s.a > 0l))", False),
                ("IF({} ?? false, s.a > 0l, s.a < 0l)", True),
                ("IF({} ?? false, s.c, s.d)", False),
                ("IF({} ?? false, s.a > 0l, CAST(NULL AS Bool?))", True),
                ("NOT IF({} ?? false, s.a > 0l, CAST(NULL AS Bool?))", False),
                ("IF({} ?? false, s.a < 0l, CAST(NULL AS Bool?))", False),
                ("NOT IF({} ?? false, s.a < 0l, CAST(NULL AS Bool?))", True),
            ):
                sql = ("PRAGMA YqlSelect = 'force';\n"
                       f"SELECT s.a AS k FROM `/Root/t1` AS s WHERE {predicate.format(scalar)};")
                yield ScalarCase(sql, required, sample_value=predicate == "{} OR s.c")


def scalar_integer_cases():
    """Only one of two distinct positive probe keys can equal 1. Both can exceed 2."""
    for key in ("", "r.b = s.b AND "):
        for column in ("r.c", "r.e"):
            scalar = f"(SELECT {column} FROM `/Root/t1` AS r WHERE {key}r.a > 0l)"
            for predicate in (
                "{} + 1l = 7l", "{} - 5l < 0l", "{} * 2l = 6l", "{} / 2l = 5l", "{} % 7l = 2l",
                "100l / {} > 0l", "s.a % {} = 0l", "{} IN (7l, 11l)", "{} BETWEEN 8l AND 23l",
                "CAST({} AS Int32) = 2", "s.a > ({} + 1l)", "s.a + {} = 7l", "{} + s.b = s.c",
                "IF({} > 2l, s.a > 0l, CAST(NULL AS Bool?))",
            ):
                for gate, required in (("s.a != 1l", True), ("s.a < 3l", False)):
                    sql = ("PRAGMA YqlSelect = 'force';\n"
                           f"SELECT s.a AS k FROM `/Root/t1` AS s WHERE ({predicate.format(scalar)}) AND {gate};")
                    yield ScalarCase(sql, required)


def scalar_cast_read_cases():
    """Compare computed scalar results on two positive, distinct primary keys."""
    predicates = {
        "d": ('CAST({} AS Uint16) = 7us', 'CAST({} AS Int64) < 401l',
              'CAST({} AS Utf8) = "1970-01-02"u', 'COALESCE({}, Date("2000-01-01")) = Date("2001-01-01")',
              'IF({} = Date("2001-01-01"), s.a > 0l, CAST(NULL AS Bool?))'),
        "f": ('CAST({} AS Int32) = 7', 'CAST({} AS Int64) > 5l',
              'COALESCE({}, ""u) = "yes"u', '{} IN ("maybe"u, "yes"u)',
              'IF({} = "key"u, s.a > 0l, CAST(NULL AS Bool?))'),
        "j": ('CAST({} AS Int64) = 7l', 'CAST({} AS Int8) < 0t',
              'COALESCE({}, Decimal("0",12,2)) = Decimal("1.23",12,2)',
              'IF({} > Decimal("1",12,2), s.a > 0l, CAST(NULL AS Bool?))'),
        "x": ('CAST({} AS Date) = Date("1970-01-02")', 'CAST({} AS Date) IS NULL'),
    }
    for key in ("", "r.b = s.b AND "):
        for suffix in ("", "_req"):
            for name, tests in predicates.items():
                scalar = f"(SELECT r.{name}{suffix} FROM `/Root/t1` AS r WHERE {key}r.a > 0l)"
                for predicate in tests:
                    for gate, required in (("s.a != 1l", True), ("s.a < 3l", False)):
                        sql = ("PRAGMA YqlSelect = 'force';\n"
                               f"SELECT s.a AS k FROM `/Root/t1` AS s WHERE ({predicate.format(scalar)}) AND {gate};")
                        yield ScalarCase(sql, required)


def returned_scalar_cases():
    """Two sibling scalar projections, optionally repeating the first one."""
    for first_key, second_key in (("", ""), ("r.b=s.b AND ",) * 2, ("", "r.b=s.b AND "), ("r.b=s.b AND ", "")):
        for field in ("x", "y"):
            first = f"(SELECT r.{field} FROM `/Root/t1` AS r WHERE {first_key}r.a > 0l)"
            second = f"(SELECT r.b FROM `/Root/t1` AS r WHERE {second_key}r.a < 0l)"
            for gate in ("", " WHERE s.a < 1l"):
                # Only a global positive lookup can fail without a probe.
                required = bool(first_key) or not gate
                for extra in ("", f", {first} AS h"):
                    sql = ("PRAGMA YqlSelect = 'force';\n"
                           f"SELECT s.a, {first} AS f, {second} AS g{extra} FROM `/Root/t1` AS s{gate};")
                    yield ScalarCase(sql, required, required_after_decorrelation=not gate)


def scalar_choice_cases():
    """Force or bypass a scalar check with IF, CASE, COALESCE and nullable arithmetic."""
    for key in ("", "r.b=s.b AND "):
        for required in (True, False):
            # Use two positive primary keys, 1 and 2, for mutation checks.
            # At least one of any two positive keys is greater than 1.
            limit = "1l" if required else "2l"
            operand = "s.a" if required else "s.e"
            positive = "r.e>0l" if required else "r.a>0l"
            missing = "r.e IS NULL" if required else "r.a>0l"

            def scalar(lookup="r.a>0l"):
                return f"(SELECT r.e FROM `/Root/t1` AS r WHERE {key}{lookup})"

            for condition, sample in (
                (f"IF(s.a>{limit},s.a>{scalar()},s.b=2l)", None),
                (f"CASE WHEN s.a<={limit} THEN s.b=2l ELSE s.a>{scalar()} END", None),
                (f"IF(s.e>0l,s.a>{scalar(positive)},s.b=2l)", 1 if required else None),
                (f"CASE WHEN s.e<=0l THEN s.b=2l ELSE s.a>{scalar(missing)} END", None if required else 0),
                (f"s.a>IF(s.a>{limit},{scalar()},s.b)", None),
                (f"IF(s.a<={limit},s.e,s.a)>{scalar()}", None),
                (f"s.a+{operand}>{scalar()}", None),
                (f"COALESCE(s.e>1l,s.a>{scalar(missing)})", None if required else 0),
                (f"COALESCE({operand}>{scalar()},s.b=1l)", None),
                (f"{operand}>COALESCE({scalar()},0l)", None),
                (f"IF(s.a>{scalar()},s.a>{limit},s.a<0l)", None),
                (f"s.a % s.e > {scalar(positive)}", 1 if required else 0),
            ):
                for suffix in ("", " ORDER BY k LIMIT 1 OFFSET 2"):
                    sql = ("PRAGMA YqlSelect = 'force';\n"
                           f"SELECT s.a AS k FROM `/Root/t1` AS s WHERE {condition}{suffix};")
                    yield ScalarCase(sql, required, sample_value=sample)


def nullable_scalar_cases():
    """Vary whether a nonempty scalar invocation requires a present operand."""
    for predicate, required in (
        ("t2.b = t1.e", True),
        ("t2.b = t1.b AND t1.e IS NOT NULL", True),
        ("t2.e IS NOT DISTINCT FROM t1.e", False),
        ("t2.b = t1.b", False),
    ):
        for body in ("", " GROUP BY t2.c", " ORDER BY t2.c"):
            for page in ("", " ORDER BY t1.a", " ORDER BY t1.a LIMIT 1", " ORDER BY t1.a LIMIT 1 OFFSET 1"):
                query = ("SELECT t1.a FROM `/Root/t1` AS t1\n"
                         f"WHERE t1.e > (SELECT t2.c FROM `/Root/t2` AS t2 WHERE {predicate}{body}){page};")
                yield ScalarCase(query, required)


def scalar_predicate_cases():
    """Vary the use of a checked scalar independently of its lookup keys."""
    for keyed in (True, False):
        body = " FROM `/Root/t2` AS t2 WHERE t2.b = t1.b" if keyed else " FROM `/Root/t1` AS t2"
        for field in ("c", "e"):
            scalar = f"(SELECT t2.{field}{body})"
            # A global MIN can be empty. A keyed MIN over c is present on
            # every match, so the join flag alone can answer a NULL test.
            needs_payload = not keyed or field == "e"
            for predicate, required in (
                ("t1.c != {}", True), ("NOT (t1.c = {})", True),
                ("{} != 0l", True), ("{} > 0l", True),
                ("{} IS NULL", needs_payload), ("{} IS NOT NULL", needs_payload),
                ("t1.e IS NOT DISTINCT FROM {}", needs_payload), ("t1.e IS DISTINCT FROM {}", needs_payload),
                ("t1.e != {}", False), ("t1.e IS NOT NULL AND t1.e != {}", False),
                ("IF(t1.a == t1.a, true, t1.c != {})", False),
            ):
                yield ScalarCase(f"SELECT t1.a FROM `/Root/t1` AS t1 WHERE {predicate.format(scalar)};", required)


SCALAR_FIELDS = {"f": "Utf8", "g": "Bool", "h": "Date", "j": "Decimal(12,2)"}


def scalar_type_cases():
    """Vary the payload type and the parameter type independently."""
    for field in SCALAR_FIELDS:
        scalar = f"(SELECT t2.{field} FROM `/Root/t2` AS t2 WHERE t2.b = t1.b)"
        for predicate, required in ((f"{scalar} IS NULL", True),
                                    (f"t1.{field} IS NOT DISTINCT FROM {scalar}", True),
                                    (f"t1.{field} = {scalar}", False)):
            yield ScalarCase(f"SELECT t1.a FROM `/Root/t1` AS t1 WHERE {predicate};", required)
        for key in (field, f"required_{field}"):
            for op in ("=", "IS NOT DISTINCT FROM"):
                scalar = f"(SELECT t2.e FROM `/Root/t2` AS t2 WHERE t2.{key} {op} t1.{key})"
                for predicate in (f"{scalar} IS NULL", f"t1.b <> {scalar}"):
                    yield ScalarCase(f"SELECT t1.a FROM `/Root/t1` AS t1 WHERE {predicate};",
                                     True, key if op == "IS NOT DISTINCT FROM" else None)


SCALAR_SUITES = {
    "global-gates": ("GeneratedGate", global_gate_cases),
    "keyed-gates": ("GeneratedGate", keyed_gate_cases),
    "scalar-branches": ("GeneratedBranch", scalar_branch_cases),
    "scalar-booleans": ("GeneratedBoolean", scalar_boolean_cases),
    "scalar-integers": ("GeneratedIntegerRead", scalar_integer_cases),
    "scalar-cast-reads": ("GeneratedCastRead", scalar_cast_read_cases),
    "returned-scalars": ("GeneratedReturned", returned_scalar_cases),
    "scalar-choices": ("GeneratedChoice", scalar_choice_cases),
    "global-pages": ("GeneratedPage", global_page_cases),
    "nullable-scalars": ("GeneratedNullable", nullable_scalar_cases),
    "scalar-predicates": ("GeneratedPredicate", scalar_predicate_cases),
    "scalar-types": ("GeneratedType", scalar_type_cases),
}


def window_range_examples():
    predicates = (
        "a >= 0 AND a < 2", "0 <= a AND 3 > a",
        "a >= 0 AND a < 1000 AND e BETWEEN 1 AND 100",
        "a >= 1 AND a <= 1000000000 AND e >= -100 AND e < 100",
        "a > 8 AND a < 4", "e = 0", "e = 1", "a = 1 OR a = 2", "a >= 1 OR a < 2",
        "a BETWEEN 0 AND 1 AND e IS NOT NULL", "NOT (a < 0 OR a >= 2)",
        "a >= 0 AND a <= 2 AND e = 9007199254740993",
    )
    for fields, tail in (("a, AVG(e)", "ORDER BY a"), ("a, AVG(f)", "ORDER BY a"),
                         ("b, c, SUM(e) AS s, AVG(SUM(e))", "GROUP BY b, c ORDER BY b, c")):
        for predicate in predicates:
            yield (f"PRAGMA YqlSelect='force';\nSELECT {fields} OVER (PARTITION BY b) AS v "
                   f"FROM `/Root/t1` WHERE {predicate} {tail} LIMIT 10;")


def remainder_examples():
    expressions = (
        "x % 2", "x % -3", "x % y", "id % x", "id % 0", "id % -1", "p % q", "p % 2u", "q % q",
        "z % id", "id % z", "(x % 10) % 3", "(y % 7) % (id % 5)", "id % 3l", "id % 2u", "p % x", "z % 3",
    )
    table = "`/Root/ints`"
    prefix = "PRAGMA YqlSelect='force';\n"
    for expr in expressions:
        yield prefix + f"SELECT id, {expr} AS r FROM {table} WHERE id >= 0 ORDER BY id LIMIT 7;"
        yield prefix + f"SELECT id FROM {table} WHERE ({expr}) = 0 AND id <> 1 ORDER BY id;"
        yield prefix + f"$v=SELECT id, {expr} AS k FROM {table}; SELECT k, COUNT(*) AS n FROM $v GROUP BY k ORDER BY k;"


def numeric_remainder_examples():
    expressions = (
        "x % y", "x % id", "x % 2", "x % 0", "x % -3", "x % 100000", "x % i", "x % u", "x % z", "z % x",
        'x % CAST("1.11" AS Decimal(7,2))', "(x % 12) % y", "x % (y % 4)", "(x % 3) + y", "x % (id % 3)",
        "f % g", "f % 2", "f % 0.0", "id % g", "u % f",
        'x % CAST("inf" AS Decimal(7,2))', 'CAST("nan" AS Decimal(7,2)) % id',
    )
    table = "`/Root/rem`"
    prefix = "PRAGMA YqlSelect='force';\n"
    for expr in expressions:
        yield prefix + f"SELECT id, {expr} AS r FROM {table} WHERE id >= 0 ORDER BY id LIMIT 7;"
        yield prefix + f"SELECT id FROM {table} WHERE ({expr}) > 0 AND id <> 1 ORDER BY id;"
        yield prefix + f"SELECT COUNT({expr}) AS n FROM {table} WHERE id<>1;"


def decimal_reduction_examples():
    # At 10^18 rows, 10^15 is the largest integer divisor whose strict
    # remainder bound by itself guarantees a Decimal(35,2) sum fits.
    expressions = (
        "x % 3", "x % -12", 'x % CAST("5.51" AS Decimal(35,2))', "x % 0", "x % y", "x % id",
        "x % 1000000000000000l", "x % 1000000000000001l", "x % 999999999999999l",
    )
    for expr in expressions:
        for op in ("SUM", "AVG"):
            yield ("PRAGMA YqlSelect='force';\n"
                   f"SELECT k, {op}({expr}) AS v FROM `/Root/rem` WHERE id >= 0 GROUP BY k;")


def table_parameter_examples():
    prefix = "PRAGMA YqlSelect='force';\n"
    t = "`/Root/q`"
    for tag in ("", "?"):
        decl = f"DECLARE $param AS List<Struct<id:Int32{tag},value:String{tag}>>;\n"
        other = decl.replace("$param", "$other")
        for sql in (
            "SELECT id, value FROM AS_TABLE($param);",
            "SELECT id FROM AS_TABLE($param) WHERE id = 2;",
            "SELECT id FROM AS_TABLE($param) WHERE id > 0 ORDER BY id LIMIT 2;",
            "SELECT COUNT(*) AS n FROM AS_TABLE($param);",
            "SELECT id,MIN(value) AS v FROM AS_TABLE($param) GROUP BY id;",
            "SELECT id FROM AS_TABLE($param) UNION ALL SELECT id FROM AS_TABLE($param);",
            f"SELECT p.id,q.v FROM AS_TABLE($param) AS p JOIN {t} AS q ON p.id=q.id;",
            "SELECT p.id,q.value FROM AS_TABLE($param) AS p JOIN AS_TABLE($param) AS q ON p.id=q.id;",
            "DECLARE $other AS List<Struct<id:Int32,value:String>>; "
            "SELECT p.id,q.value FROM AS_TABLE($param) AS p JOIN AS_TABLE($other) AS q ON p.id=q.id;",
            "SELECT DISTINCT id FROM AS_TABLE($param);",
            'SELECT id, value || "!" AS v FROM AS_TABLE($param);',
            "SELECT * FROM AS_TABLE($param);",
            'SELECT id, value FROM AS_TABLE($param) WHERE value = "marked";',
            f"SELECT id FROM {t} WHERE id IN (SELECT id FROM AS_TABLE($param));",
            "SELECT id,SUM(id) AS x FROM AS_TABLE($param) GROUP BY id HAVING COUNT(*) > 1;",
            "SELECT id, value FROM AS_TABLE($param) ORDER BY value LIMIT 2;",
            "SELECT id FROM AS_TABLE($param);",
            "SELECT id FROM AS_TABLE($param) WHERE id <> 2;",
            "SELECT id FROM AS_TABLE($param) WHERE id IS NOT NULL;",
            "SELECT id FROM AS_TABLE($param) WHERE id = id;",
            "SELECT id, COUNT(*) AS n FROM AS_TABLE($param) GROUP BY id;",
            "SELECT id, COUNT(value) AS n FROM AS_TABLE($param) GROUP BY id;",
            "SELECT id FROM AS_TABLE($param) WHERE id >= 2;",
            "SELECT id FROM AS_TABLE($param) WHERE id > 2;",
            other + "SELECT id FROM AS_TABLE($param) UNION ALL SELECT id FROM AS_TABLE($other);",
            other + "SELECT id FROM AS_TABLE($other) UNION ALL SELECT id FROM AS_TABLE($param);",
            other + "SELECT id FROM AS_TABLE($param) UNION ALL SELECT id FROM AS_TABLE($other) WHERE id > 2;",
            other + "SELECT id FROM AS_TABLE($other) UNION ALL SELECT id FROM AS_TABLE($param) WHERE id > 2;",
            f"SELECT p.id,q.v FROM AS_TABLE($param) AS p LEFT JOIN {t} AS q ON p.id=q.id;",
            "DECLARE $x AS Int32; SELECT id FROM AS_TABLE($param) WHERE id = $x;",
            "DECLARE $x AS Int32; SELECT id FROM AS_TABLE($param) WHERE id <> $x;",
            "SELECT p.id FROM AS_TABLE($param) AS p;",
        ):
            yield prefix + decl + sql
        for label in ("p.id", "p.id AS id"):
            for join in ("CROSS JOIN AS_TABLE($param) AS q", "JOIN AS_TABLE($param) AS q ON p.id=q.id"):
                yield prefix + decl + f"SELECT {label} FROM AS_TABLE($param) AS p {join};"
        for window in ("COUNT(*) OVER (PARTITION BY id)", "SUM(id) OVER (ORDER BY id)", "DENSE_RANK() OVER (ORDER BY id)"):
            yield prefix + decl + f"SELECT id, {window} AS n FROM AS_TABLE($param) WHERE id >= 0 ORDER BY id;"
    for dtype in ("Bool", "Int8", "Int16", "Int32", "Int64", "Uint8", "Uint16", "Uint32", "Uint64", "Double",
                  "String", "Utf8", "Decimal(15,3)", "Date", "Datetime", "Timestamp", "Interval", "JsonDocument", "DyNumber"):
        yield (prefix + f"DECLARE $rows AS List<Struct<z:{dtype},a:{dtype}?,keyid:Uint64>>;\n"
               "SELECT a,z,keyid FROM AS_TABLE($rows) WHERE keyid > 0u;")


def prepare(directory, suite="subqueries"):
    queries = directory / "queries"
    queries.mkdir(parents=True, exist_ok=False)
    manifest = {}

    def add(family, path, texts, *, keep_repeats=False):
        for i, sql in enumerate(texts if keep_repeats else dict.fromkeys(texts), 1):
            name = f"{family}-{i:02}.sql"
            data = (sql + "\n").encode()
            (queries / name).write_bytes(data)
            manifest[name] = {"source": str(path.relative_to(RBO)) if path else "tools/regression_inputs.py",
                              "sha256": hashlib.sha256(data).hexdigest(),
                              "generated_control": family.startswith("Generated")}

    def finish(schema):
        if not manifest or not schema:
            raise ValueError(f"no SQL fixtures for {suite}")
        (directory / "schema.sql").write_text("\n".join(schema) + "\n")
        (directory / "inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")

    if suite == "table-parameters":
        path = RBO / "basic/kqp_rbo_yql_basic_ut.cpp"
        body = section(path.read_text(), "Y_UNIT_TEST_TWIN(AsTable,", "Y_UNIT_TEST_TWIN(SqlInScalarListParameters,")
        queries_sql = [s for s in literals(body) if s.startswith("DECLARE")]
        if not queries_sql or not all("AS_TABLE($param)" in sql for sql in queries_sql):
            raise ValueError("unexpected AS_TABLE queries")
        add("AsTable", path, queries_sql)
        add("GeneratedTableParameter", None, table_parameter_examples())
        return finish(["CREATE TABLE `/Root/q` (id Int32 NOT NULL, v String, PRIMARY KEY (id)) WITH (STORE=COLUMN);"])

    if suite == "numeric-remainders":
        add("GeneratedNumericRemainder", None, numeric_remainder_examples())
        return finish(["CREATE TABLE `/Root/rem` (id Int64 NOT NULL, x Decimal(7,2), y Decimal(7,2), "
                       "z Decimal(12,4), u Uint64, i Int32, f Double, g Double, PRIMARY KEY(id)) WITH (STORE=COLUMN);"])

    if suite == "decimal-reductions":
        add("GeneratedDecimalReduction", None, decimal_reduction_examples())
        return finish(["CREATE TABLE `/Root/rem` (id Int64 NOT NULL, x Decimal(35,2), y Decimal(35,2), "
                       "k Int32, PRIMARY KEY(id)) WITH (STORE=COLUMN);"])

    if suite == "remainders":
        path = RBO / "physical/kqp_rbo_yql_physical_ut.cpp"
        body = section(path.read_text(), "void TestReplicateBranchPushdown(", "RunReplicateAggregationQueries(")
        branches = re.findall(r'\{R"\((.*?)\)"', body, re.S)
        if not branches:
            raise ValueError("missing replicate branch queries")
        prefix = "PRAGMA YqlSelect='force';\n$input = SELECT COALESCE(a % 2, 0) AS k, b FROM `/Root/replicate`;\n"
        add("ReplicateBranch", path, (prefix + query for query in branches))
        add("GeneratedRemainder", None, remainder_examples())
        return finish([
            "CREATE TABLE `/Root/replicate` (a Int64 NOT NULL, b Int64 NOT NULL, PRIMARY KEY(a)) WITH (Store = Column);",
            "CREATE TABLE `/Root/ints` (id Int64 NOT NULL, x Int64, y Int64, z Int32, p Uint64, q Uint32, "
            "PRIMARY KEY(id)) WITH (Store = Column);",
        ])

    if suite in ("olap-predicates", "olap-predicates-off", "olap-predicates-not"):
        path = RBO / "olap/kqp_rbo_olap_ut.cpp"
        add("PredicatePushdown", path, olap_predicates(path.read_text(), suite))
        # THelper::PROTO_SCHEMA from ydb/core/testlib/cs_helper.h, with
        # ordinary column storage and sharding by the required key.
        return finish([
            "CREATE TABLE `/Root/olapStore/olapTable` (",
            "    `timestamp` Timestamp NOT NULL, resource_id Utf8, uid Utf8, level Int32, message Utf8,",
            "    PRIMARY KEY (`timestamp`)",
            ") PARTITION BY HASH(`timestamp`) WITH (STORE = COLUMN);",
        ])

    if suite in ("olap-datetime", "olap-datetime-off", "olap-datetime-not", "olap-datetime-generated"):
        path = RBO / "olap/kqp_rbo_olap_ut.cpp"
        schema, queries_sql = olap_datetime(path.read_text(), suite)
        if suite.endswith("-generated"):
            add("GeneratedDatetime", None, queries_sql)
        else:
            add("PredicatePushdown_Datetime_QS", path, queries_sql, keep_repeats=True)
        return finish([schema])

    if suite == "regexp":
        path = RBO / "olap/kqp_rbo_olap_ut.cpp"
        body = section(path.read_text(), "Y_UNIT_TEST(PredicatePushdown_Regexp)",
                       "Y_UNIT_TEST(PredicatePushdown_MixStrictAndNotStrict)")
        ddl, _, enabled, default, invalid = literals(body)
        conditions = re.findall(r'"([^"]*REGEXP[^"]*)"', section(body, "predicates = {", "};"))
        if len(conditions) != 6 or "REGEXP '('" not in invalid:
            raise ValueError("unexpected PredicatePushdown_Regexp fixture")
        add("PredicatePushdown_Regexp", path,
            [f"{prefix} {condition} ORDER BY id;" for prefix in (enabled, default) for condition in conditions])
        add("InvalidRegexp", path, [invalid])
        add("GeneratedRegexp", None, regexp_examples())
        return finish([ddl])

    if suite in ("ilike", "ilike-indexed"):
        if suite == "ilike":
            path = RBO / "olap/kqp_rbo_olap_ut.cpp"
            family = "PredicatePushdown_SimpleAsciiILike"
            body = section(path.read_text(), f"Y_UNIT_TEST({family})", "Y_UNIT_TEST(PredicatePushdown_Regexp)")
            ddl, _, prefix = literals(body)[:3]
            conditions = re.findall(r'"([^"]*ILIKE[^"]*)"', section(body, "predicates = {", "};"))
            sql = [prefix + " " + predicate for predicate in conditions]
            count = 18
        else:
            path = RBO / "olap/olap_json_ilike_ut.cpp"
            family = "SimpleILikeSameAsOldOptimizer"
            body = section(path.read_text(), f"Y_UNIT_TEST({family})", "Y_UNIT_TEST(ReadColumnsSameAsOldOptimizer)")
            ddl = literals(body)[0]
            sql = re.findall(r'R"q\((.*?)\)q"', body, re.S)
            count = 28
        if len(set(sql)) != count or not all("PRAGMA OptimizeSimpleILike;" in s and " ILIKE " in s for s in sql):
            raise ValueError(f"unexpected {family} fixture")
        add(family, path, [s + ";" for s in sql])
        return finish([ddl])

    if suite == "unicode":
        path = RBO / "olap/kqp_rbo_olap_ut.cpp"
        ddl, query = literals(path.read_text().split("Y_UNIT_TEST(OlapFilterPeephole)", 1)[1])[:2]
        if not ddl.startswith("CREATE TABLE `/Root/test`") or "Unicode::ReplaceAll" not in query:
            raise ValueError("unexpected OlapFilterPeephole fixture")
        add("OlapFilterPeephole", path, [query])
        add("GeneratedUnicode", None, unicode_examples())
        return finish([ddl])

    keyed_fields = "a Int64 NOT NULL, b Int64 NOT NULL, c Int64 NOT NULL, d Int64, e Int64"
    if suite == "keyed-pages":
        add("GeneratedPage", None, keyed_page_examples())
        return finish([f"CREATE TABLE `/Root/t1` ({keyed_fields}, PRIMARY KEY (a)) WITH (STORE=COLUMN);"])
    if suite == "keyed-self-scalars":
        add("GeneratedKeyed", None, keyed_self_scalar_examples())
        return finish([f"CREATE TABLE `/Root/{table}` ({keyed_fields}, PRIMARY KEY (a)) WITH (STORE=COLUMN);"
                       for table in ("t1", "t2")])

    if suite in SCALAR_SUITES:
        family, cases = SCALAR_SUITES[suite]
        add(family, None, (case.sql for case in cases()))
        if suite in ("global-pages", "global-gates"):
            return finish(global_scalar_schema())
        if suite in ("keyed-gates", "scalar-branches", "scalar-choices", "scalar-integers"):
            return finish([f"CREATE TABLE `/Root/t1` ({keyed_fields}, PRIMARY KEY (a)) WITH (STORE=COLUMN);"])
        if suite == "returned-scalars":
            return finish(["CREATE TABLE `/Root/t1` (a Int64 NOT NULL, b Int64 NOT NULL, x Int64, "
                           "y Int64 NOT NULL, PRIMARY KEY (a)) WITH (STORE=COLUMN);"])
        if suite == "scalar-booleans":
            return finish(["CREATE TABLE `/Root/t1` (a Int64 NOT NULL, b Int64 NOT NULL, c Bool NOT NULL, "
                           "d Bool, PRIMARY KEY (a)) WITH (STORE=COLUMN);"])
        if suite == "scalar-cast-reads":
            return finish(["CREATE TABLE `/Root/t1` (a Int64 NOT NULL, b Int64 NOT NULL, d Date, d_req Date NOT NULL, "
                           "f Utf8, f_req Utf8 NOT NULL, j Decimal(12,2), j_req Decimal(12,2) NOT NULL, "
                           "x Int64, x_req Int64 NOT NULL, PRIMARY KEY (a)) WITH (STORE=COLUMN);"])
        fields = "a Int64 NOT NULL, b Int64 NOT NULL, c Int64 NOT NULL, e Int64"
        if suite == "scalar-types":
            for name, dtype in SCALAR_FIELDS.items():
                fields += f", {name} {dtype}, required_{name} {dtype} NOT NULL"
        return finish([f"CREATE TABLE `/Root/{table}` ({fields}, PRIMARY KEY (a)) WITH (STORE=COLUMN);"
                       for table in ("t1", "t2")])

    if suite == "text-sizes":
        add("GeneratedBytes", None, text_size_cases())
        return finish(["CREATE TABLE `/Root/names` (id Int64 NOT NULL, x Utf8, y Utf8, z Utf8, PRIMARY KEY (id)) "
                       "PARTITION BY HASH(id) WITH (STORE=COLUMN);",
                       "CREATE TABLE `/Root/keys` (id Int64 NOT NULL, PRIMARY KEY (id)) "
                       "PARTITION BY HASH(id) WITH (STORE=COLUMN);"])

    if suite in ("global-scalars", "filtered-scalars", "distinct-scalars", "joined-scalars"):
        if suite == "global-scalars":
            add("GeneratedGlobal", None, global_scalar_examples())
        elif suite == "joined-scalars":
            add("GeneratedJoined", None, joined_scalar_examples())
        else:
            add("GeneratedFiltered", None, filtered_scalar_examples(distinct=suite == "distinct-scalars"))
        return finish(global_scalar_schema())

    if suite == "json-reads":
        path = RBO / "reads/kqp_rbo_yql_reads_ut.cpp"
        source = path.read_text()
        body = section(source, "void TestOlapProjectionPushdown(", "const std::vector<TString> results")
        live = section(source, "Y_UNIT_TEST(OlapProjectionPreservesLiveSourceColumn)", "Y_UNIT_TEST(")
        schema = [next(s for s in literals(part) if s.startswith("CREATE TABLE")) for part in (body, live)]
        for name, part in (("Reads", body), ("Live", live)):
            add(name, path, (s for s in literals(part) if "SELECT" in s and "JSON_VALUE(" in s))
        add("GeneratedJson", None, (
            'PRAGMA Kikimr.OptEnableOlapPushdownProjections = "true";\nSELECT ' + fields + ' FROM `/Root/foo`;'
            for fields in ('a, JSON_VALUE(jsonDoc, "$.k") AS x',
                           'JSON_VALUE(jsonDoc, "$.k") AS x, JSON_VALUE(jsonDoc1, "$.m") AS y',
                           'JSON_VALUE(jsonDoc, "$.k") AS x, JSON_VALUE(jsonDoc, "$.m") AS y')
        ))
        return finish(schema)

    if suite == "exclusive-ranges":
        schema = []
        for name, ddl, examples in exclusive_range_examples():
            schema.append(ddl)
            add(name, RBO / "kqp_rbo_exclusive_range_ut.cpp", examples)
        return finish(schema)

    if suite in ("decimal-ranges-row", "decimal-ranges-column"):
        path = RBO / "kqp_rbo_decimal_ranges_ut.cpp"
        table, examples = decimal_range_examples(path.read_text(), column_store=suite == "decimal-ranges-column")
        add("DecimalRange", path, examples)
        return finish([table])

    if suite in ("mixed-moments", "joined-moments", "repeated-triples"):
        if suite == "repeated-triples":
            add("GeneratedTriple", None, repeated_triple_examples())
        elif suite == "joined-moments":
            add("GeneratedMany", None, joined_moment_examples())
        else:
            add("GeneratedMixed", None, mixed_moment_examples())
        return finish([
            "CREATE TABLE `/Root/facts` (id Int64 NOT NULL, d Int64, x Int16, v Int64, "
            "PRIMARY KEY(id)) WITH (Store = COLUMN);",
            "CREATE TABLE `/Root/dims` (id Int64 NOT NULL, k Int64, PRIMARY KEY(id)) WITH (Store = COLUMN);",
        ])

    if suite == "integer-text":
        integers = {f"{kind[0].lower()}{w}": f"{kind}{w}" for w in (8, 16, 32, 64) for kind in ("Int", "Uint")}
        fields = ", ".join(f"{column} {t}" for column, t in integers.items())
        add("GeneratedIntText", None, integer_text_examples(integers))
        return finish(["CREATE TABLE `/Root/t` (id Int64 NOT NULL, k Int64, s String, t Utf8, r String NOT NULL, "
                       + fields + ", PRIMARY KEY(id)) WITH (Store = COLUMN);"])

    if suite in ("temporal", "temporal-periods"):
        periods = suite == "temporal-periods"
        add("GeneratedPeriod" if periods else "GeneratedTemporal", None, temporal_examples(periods))
        fields = ", ".join(f"{name} {ty}, required_{name} {ty} NOT NULL" for name, ty in (
            ("iv", "Interval"), ("i", "Int32"), ("u", "Uint32"), ("k", "Int64"), ("w", "Uint64")))
        return finish(["CREATE TABLE `/Root/t` (id Int64 NOT NULL, d Date, dt Datetime, ts Timestamp, "
                       "a Date NOT NULL, b Datetime NOT NULL, c Timestamp NOT NULL, "
                       + fields + ", PRIMARY KEY(id)) WITH (Store = COLUMN);"])

    if suite == "scalar-casts":
        add("GeneratedCast", None, scalar_cast_examples())
        columns = ", ".join(f"x{i} {t}, required{i} {t} NOT NULL" for i, t in enumerate(CAST_SOURCES))
        return finish([f"CREATE TABLE `/Root/t1` (id Int64 NOT NULL, {columns}, PRIMARY KEY (id)) WITH (STORE=COLUMN);"])

    if suite == "double-casts":
        add("GeneratedDoubleCast", None, double_cast_examples())
        return finish(["CREATE TABLE `/Root/t` (id Int64 NOT NULL, k Int64, x Double, y Double NOT NULL, "
                       "p Int32, q Int32 NOT NULL, PRIMARY KEY(id)) WITH (Store = COLUMN);"])

    if suite in ("extrema", "some"):
        schema = []
        types = ("Int8", "Int16", "Int32", "Int64", "Uint8", "Uint16", "Uint32", "Uint64",
                 "Double", "Decimal(12,2)", "String", "Utf8", "Bool", "Date", "Datetime", "Timestamp", "Interval")
        pairs = [(t, t) for t in types]
        if suite == "extrema":
            pairs.append(("Int32", "Int64"))
        for i, (x, t) in enumerate(pairs):
            table = f"t{i}"
            schema.append(f"CREATE TABLE `/Root/{table}` (id Int64 NOT NULL, k Int64, x {x}, y {t}, z {t} NOT NULL, "
                          "PRIMARY KEY(id)) WITH (Store = COLUMN);")
            if suite == "some":
                add(f"GeneratedSome{i:02}", None, some_examples(table))
            else:
                add(f"GeneratedExtrema{i:02}", None, extrema_examples(table))
        return finish(schema)

    if suite == "bitwise":
        widths = (8, 16, 32, 64)
        fields = [f"i{w} Int{w}, u{w} Uint{w}, v{w} Uint{w} NOT NULL" for w in widths]
        add("GeneratedBits", None, bitwise_examples(widths))
        return finish(["CREATE TABLE `/Root/t` (id Int64 NOT NULL, k Int64, n Uint8 NOT NULL, "
                       + ", ".join(fields) + ", PRIMARY KEY(id)) WITH (Store = COLUMN);"])

    if suite == "unary":
        columns = {"id": "Int64 NOT NULL", "k": "Int64", "d": "Decimal(12,2)", "x": "Double", "y": "Double NOT NULL"}
        for width in (8, 16, 32, 64):
            columns[f"i{width}"] = f"Int{width}"
            columns[f"u{width}"] = f"Uint{width}"
        add("GeneratedUnary", None, unary_examples(columns))
        fields = ", ".join(f"{name} {kind}" for name, kind in columns.items())
        return finish([f"CREATE TABLE `/Root/t` ({fields}, a Bool, b Bool, PRIMARY KEY(id)) WITH (Store = COLUMN);"])

    if suite in ("mixed-averages", "filtered-averages"):
        if suite == "mixed-averages":
            add("GeneratedAverage", None, mixed_average_examples())
        else:
            add("GeneratedFilteredAverage", None, filtered_average_examples())
        return finish(["CREATE TABLE `/Root/t` (id Int64 NOT NULL, k Int64, w Int16, v Int64, x Double, "
                       "PRIMARY KEY(id)) WITH (Store = COLUMN);"])

    if suite in ("double-averages", "double-reductions", "double-distinct", "mixed-double", "double-presence"):
        if suite == "double-averages":
            add("GeneratedDoubleAverage", None, double_average_examples())
        elif suite == "double-distinct":
            add("GeneratedDoubleDistinct", None, double_distinct_examples())
        elif suite == "mixed-double":
            add("GeneratedMixedDouble", None, mixed_double_examples())
        elif suite == "double-presence":
            add("GeneratedDoublePresence", None, double_presence_examples())
        else:
            add("GeneratedDoubleReduction", None, double_reduction_examples())
        return finish(["CREATE TABLE `/Root/t` (id Int64 NOT NULL, k Int64, v Double, required_v Double NOT NULL, "
                       "PRIMARY KEY(id)) WITH (Store = COLUMN);"])

    if suite == "distinct-deviations":
        schema = []
        for kind in ("Int8", "Uint8", "Int16", "Uint16", "Int32", "Uint32", "Int64", "Uint64"):
            schema.append(f"CREATE TABLE `/Root/t{kind}` (id Int64 NOT NULL, k Int64, v {kind}, required_v {kind} NOT NULL, "
                          "PRIMARY KEY(id)) WITH (Store = COLUMN);")
            add(f"GeneratedDeviation{kind}", None, distinct_deviation_examples(kind))
        return finish(schema)

    if suite == "integer-averages":
        schema = []
        for kind in ("Int64", "Uint64"):
            schema.append(f"CREATE TABLE `/Root/t{kind}` (id Int64 NOT NULL, k Int64, v {kind}, "
                          "PRIMARY KEY(id)) WITH (Store = COLUMN);")
            add(f"GeneratedAvg{kind}", None, integral_average_examples(kind))
        return finish(schema)

    if suite in ("decimal-boundaries", "decimal-averages"):
        function = "AVG" if suite == "decimal-averages" else "SUM"
        schema = []
        for precision in (35, 34):
            schema.append(f"CREATE TABLE `/Root/t{precision}` (id Int64 NOT NULL, k Int64, v Decimal({precision}, 2), "
                          "PRIMARY KEY(id)) WITH (Store = COLUMN);")
            add(f"Generated{function.title()}{precision}", None, decimal_boundary_examples(precision, function))
        return finish(schema)

    if suite == "decimal-sums":
        schema, joins, shared = decimal_sum_examples()
        add("GeneratedOuterSum", None, joins)
        add("GeneratedSharedSum", None, shared)
        return finish(schema)

    if suite == "decimal-joins":
        path = RBO / "kqp_rbo_decimal_join_ut.cpp"
        schema, examples = decimal_join_examples(path.read_text())
        add("DecimalJoin", path, examples)
        return finish(schema)

    if suite == "sets":
        path = RBO / "kqp_rbo_set_operations_ut.cpp"
        table, examples = set_operation_examples(path.read_text())
        add("SetOperations", path, examples)
        return finish([table])

    if suite == "grouped-distinct":
        path = RBO / "kqp_rbo_grouped_distinct_ut.cpp"
        source = path.read_text()
        table, *examples = literals(source)
        if not table.startswith("CREATE TABLE `/Root/GroupedDistinct`") or not table.endswith(");"):
            raise ValueError("unexpected grouped DISTINCT fixture DDL")
        # Two tests prepend SELECT with and without DISTINCT to a raw
        # expression. A third assembles three ORDER BY variants.
        queries_sql = []
        for example in examples:
            if example.startswith("CAST("):
                queries_sql.extend("SELECT " + modifier + example for modifier in ("", "DISTINCT "))
            elif example.startswith(("SELECT ", "PRAGMA ")):
                queries_sql.append(example)
            else:
                raise ValueError("unexpected grouped DISTINCT query")
        ordered = section(source, "Y_UNIT_TEST(GroupedDistinctSortBindsSelectedAliasesAndExpressions)",
                          "fixture.CheckInt64Sequence(sql,")
        choices = re.findall(r'"([^"]+)"', section(ordered, "order : {", "}"))
        prefix = "".join(re.findall(r'"([^"]+)"', section(ordered, "TStringBuilder()", "<< order")))
        if not choices or not prefix.startswith("SELECT DISTINCT ") or '<< order << " DESC;"' not in ordered:
            raise ValueError("unexpected grouped DISTINCT sort fixture")
        queries_sql.extend(prefix + item + " DESC;" for item in choices)
        # Empty and populated executions share a single symbolic input.
        add("GroupedDistinct", path, ("PRAGMA YqlSelect = 'force';\n" + re.sub(r"\n +", "\n", sql)
                                      for sql in queries_sql))
        return finish([table[:-1] + " WITH (Store = Column);"])

    if suite in {"filtered-aggregates", "filtered-windows"}:
        if suite == "filtered-windows":
            calls = ("ROW_NUMBER()", "RANK()", "DENSE_RANK()", "SUM(a)", "AVG(a)", "MIN(b)", "MAX(a)", "COUNT(*)")
            add("GeneratedWindow", None, (
                f"PRAGMA YqlSelect='force';\nSELECT id, {call} OVER (PARTITION BY k{order}) AS m "
                "FROM `/Root/q` WHERE b > 0 ORDER BY id LIMIT 10;"
                for order in (" ORDER BY id", "") for call in calls))
        else:
            calls = ("SUM(IF(a > 0, b, 0))", "COUNT(IF(a > 0, k))", "SOME(a)", "STDDEV(a)",
                     "AVG(DISTINCT a)", "SUM(DISTINCT a)", "AVG(CAST(a AS Double))", "SUM(CAST(a AS Decimal(16, 0)))")
            add("GeneratedAggregate", None, (
                f"PRAGMA YqlSelect='force';\nSELECT {key}COUNT(*) AS n, {call} AS m FROM `/Root/q` WHERE b > 0{tail};"
                for key, tail in (("", ""), ("k, ", " GROUP BY k ORDER BY n LIMIT 5")) for call in calls))
        return finish(["CREATE TABLE `/Root/q` (id Int64 NOT NULL, k Int64, a Int64, b Int64 NOT NULL, "
                       "c Int16 NOT NULL, PRIMARY KEY (id)) WITH (STORE=COLUMN);"])

    if suite in {"windows", "window-ranges"}:
        path = RBO / "aggregation/kqp_rbo_yql_aggregation_ut.cpp"
        body = section(path.read_text(), "void RunWindowFunctionsTest(", "const THashSet<TString> WindowQueriesNotLoweredYet")
        table, *examples = literals(body)
        if not table.startswith("CREATE TABLE `/Root/t1`") or not examples or not all(
                s.startswith(("PRAGMA", "SELECT")) and s.endswith(";") for s in examples):
            raise ValueError("unexpected window fixture DDL or queries")
        if suite == "window-ranges":
            add("GeneratedWindowRange", None, window_range_examples())
        else:
            add("Window", path, examples)
        return finish([table + " WITH (Store = Column);"])

    if suite == "grouping":
        grouping = RBO / "kqp_rbo_grouping_ut.cpp"
        source = grouping.read_text()
        schema, prefix, *_ = literals(source)
        suffixes = re.findall(r'check\("(GROUP BY [^"]+)"', source)
        scope = RBO / "kqp_rbo_aggregate_scope_ut.cpp"
        tables, outer, end, nested, correlated, shared, sibling = literals(scope.read_text())
        if (len(suffixes) != 3 or not schema.startswith("CREATE TABLE") or not tables.startswith("CREATE TABLE")
                or not all(sql.startswith("PRAGMA") for sql in (prefix, outer, shared, sibling))):
            raise ValueError("unexpected grouping or aggregate scope fixtures")
        add("Grouping", grouping, (prefix + " " + suffix for suffix in suffixes))
        add("Scope", scope, [f"{outer} {inner} {end}" for inner in (nested, correlated)] + [shared, sibling])
        add("GeneratedGroups", None, grouping_examples())
        return finish([schema, tables])

    if suite == "aggregation":
        path = RBO / "aggregation/kqp_rbo_yql_aggregation_ut.cpp"
        body = section(path.read_text(), "void TestAggregation(bool", "void RunWindowFunctionsTest")
        store, left, right, *examples = literals(body)
        if not store.startswith("WITH ") or not all(s.startswith("CREATE TABLE") for s in (left, right)):
            raise ValueError("unexpected aggregation fixture DDL")
        add("Aggregation", path, (s for s in examples if s.lower().startswith(("select", "pragma"))))
        return finish([left + " " + store, right + " " + store])

    if suite == "joins":
        path = RBO / "joins/kqp_rbo_yql_joins_ut.cpp"
        body = section(path.read_text(), "void BasicHashJoinTest(", "std::vector<std::string> results")
        schema, prefix, *examples = literals(body)
        if schema.count("CREATE TABLE") != 3 or "PRAGMA" not in prefix:
            raise ValueError("unexpected join fixture DDL or pragmas")
        add("HashJoin", path, (prefix + "\n" + s for s in examples))
        return finish([schema])

    if suite == "functions":
        calls = [f"Digest::{name}(data)" for name in (
            "Crc32c", "Md5Hex", "Md5HalfMix", "Md5Raw", "FarmHashFingerprint32",
            "FarmHashFingerprint64", "Sha1", "Sha256")]
        calls.extend(f"Digest::{name}(id)" for name in ("IntHash64", "NumericHash", "FarmHashFingerprint"))
        for expr in calls:
            family = "Generated" + expr.split("::")[1].split("(")[0]
            add(family, None, (
                f"SELECT {expr} AS h FROM `/Root/messages` WHERE bucket > 3;",
                f"SELECT DISTINCT {expr} AS h FROM `/Root/messages` WHERE bucket IS NOT NULL;",
                f"SELECT id FROM `/Root/messages` WHERE {expr} = {expr} AND bucket < 5;",
                f"SELECT h FROM (SELECT id, bucket, {expr} AS h FROM `/Root/messages`) AS t "
                "WHERE bucket > 0 ORDER BY id LIMIT 2;",
            ))
        return finish(["CREATE TABLE `/Root/messages` (id Uint64 NOT NULL, data String NOT NULL, "
                       "bucket Int32, PRIMARY KEY (id)) WITH (STORE=COLUMN);"])

    sub = RBO / "subqueries/kqp_rbo_yql_subqueries_ut.cpp"
    source = sub.read_text()
    # These are the self-contained SQL literals exercised by the helpers. The
    # concatenated negative queries for volatile functions have no complete literal.
    for family, end in (("Decorrelation", "const std::vector<std::string> nondeterministicPredicates"),
                        ("SubqueryInProjection", "Y_UNIT_TEST")):
        body = section(source, "void Test" + family + "(", end)
        add(family, sub, (s for s in literals(body) if s.startswith("SELECT ") and s.endswith(";") and "<<" not in s))
    defs = section(source, 'for (const auto* table : {"t1", "t2", "t3"})', 'auto schemeResult')
    columns = section(defs, '<< table << R"(` (', '))"')
    schema = [f"CREATE TABLE `/Root/t{i}` ({columns}) WITH (STORE=COLUMN);" for i in range(1, 4)]
    basic = RBO / "basic/kqp_rbo_yql_basic_ut.cpp"
    source = basic.read_text()
    ddl = re.findall(r'"(CREATE TABLE `/Root/[RS]` \([^"]+\))"', source)
    if len(ddl) != 2:
        raise ValueError("could not identify both constant-folding fixture tables")
    schema.extend(sql + " WITH (STORE=COLUMN);" for sql in ddl)
    folds = section(source, "Y_UNIT_TEST_TWIN(UdfConstantFold,", "Y_UNIT_TEST(OrderBy)")
    add("UdfConstantFold", basic, (s for s in literals(folds) if s.startswith("SELECT")))
    olap = RBO / "olap/kqp_rbo_olap_distinct_ut.cpp"
    body = section(olap.read_text(), "Y_UNIT_TEST(JsonValueDistinctWithLimit_PushesProjectionsAndDistinct)", "Y_UNIT_TEST(")
    schema.append(next(s for s in literals(body) if s.startswith("CREATE TABLE")))
    add("JsonValueDistinct", olap, (s for s in literals(body) if "SELECT DISTINCT" in s))
    add("GeneratedDigest", sub, (
        "SELECT Digest::IntHash64(CAST(a AS Uint64)) AS h FROM `/Root/t1` WHERE b > 3;",
        "SELECT Digest::IntHash64(CAST(a AS Uint64)) AS h FROM `/Root/t1` ORDER BY b LIMIT 2;",
        "SELECT Digest::IntHash64(CAST(e AS Uint64)) AS h FROM `/Root/t1`;",
    ))
    finish(schema)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--suite", choices=("subqueries", "aggregation", "grouping", "windows", "filtered-windows",
                                            "filtered-aggregates", "window-ranges", "remainders",
                                            "numeric-remainders", "decimal-reductions", "table-parameters",
                                            "joins", "functions",
                                            "grouped-distinct", "sets", "decimal-joins", "decimal-sums", "decimal-ranges-row",
                                            "decimal-ranges-column", "exclusive-ranges", "json-reads", "global-scalars",
                                            "filtered-scalars", "distinct-scalars", "joined-scalars", "keyed-self-scalars", "keyed-pages",
                                            "mixed-moments",
                                            "decimal-boundaries", "integer-averages", "text-sizes", "joined-moments",
                                            "repeated-triples", "distinct-deviations", "decimal-averages", "double-averages",
                                            "double-reductions", "double-distinct", "mixed-double", "mixed-averages",
                                            "filtered-averages", "double-presence",
                                            "unary", "bitwise", "extrema", "integer-text", "some", "double-casts", "scalar-casts",
                                            "temporal", "temporal-periods", "unicode", "ilike", "ilike-indexed", "regexp",
                                            "olap-predicates", "olap-predicates-off", "olap-predicates-not",
                                            "olap-datetime", "olap-datetime-off", "olap-datetime-not", "olap-datetime-generated",
                                            *SCALAR_SUITES),
                        default="subqueries")
    options = parser.parse_args()
    prepare(options.directory, options.suite)
