"""Materialize read-only column-store regression SQL for the native capture command."""

import argparse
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


def prepare(directory, suite="subqueries"):
    queries = directory / "queries"
    queries.mkdir(parents=True, exist_ok=False)
    manifest = {}

    def add(family, path, texts):
        for i, sql in enumerate(dict.fromkeys(texts), 1):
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

    if suite == "windows":
        path = RBO / "aggregation/kqp_rbo_yql_aggregation_ut.cpp"
        body = section(path.read_text(), "void RunWindowFunctionsTest(", "const THashSet<TString> WindowQueriesNotLoweredYet")
        table, *examples = literals(body)
        if not table.startswith("CREATE TABLE `/Root/t1`") or not examples or not all(
                s.startswith(("PRAGMA", "SELECT")) and s.endswith(";") for s in examples):
            raise ValueError("unexpected window fixture DDL or queries")
        add("Window", path, examples)
        return finish([table + " WITH (Store = Column);"])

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
    parser.add_argument("--suite", choices=("subqueries", "aggregation", "windows", "joins", "functions",
                                            "grouped-distinct", "sets"), default="subqueries")
    options = parser.parse_args()
    prepare(options.directory, options.suite)
