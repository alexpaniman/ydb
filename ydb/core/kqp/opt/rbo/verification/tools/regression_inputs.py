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


def prepare(directory):
    queries = directory / "queries"
    queries.mkdir(parents=True, exist_ok=False)
    manifest = {}

    def add(family, path, texts):
        for i, sql in enumerate(dict.fromkeys(texts), 1):
            name = f"{family}-{i:02}.sql"
            data = (sql + "\n").encode()
            (queries / name).write_bytes(data)
            manifest[name] = {"source": str(path.relative_to(RBO)), "sha256": hashlib.sha256(data).hexdigest(),
                              "generated_control": family == "GeneratedDigest"}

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
    (directory / "schema.sql").write_text("\n".join(schema) + "\n")
    (directory / "inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    prepare(parser.parse_args().directory)
