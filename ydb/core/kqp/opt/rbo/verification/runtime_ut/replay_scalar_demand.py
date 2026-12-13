"""Replay a small input and its control in both optimizer modes."""

import argparse
import csv
from itertools import islice
import json
from pathlib import Path
import re
import subprocess

from replay_tpcds_shuffle import BENCHMARK, KQPRUN, ROOT


DATES = {
    "q6": ("d_year,d_moy,d_month_seq", "2000l,2l,{i}l"),
    "q14": ("d_year,d_moy,d_dom,d_week_seq", "1999l,12l,16l,{i}l"),
    "q54": ("d_year,d_moy,d_month_seq", "1999l,3l,{i}l"),
    "q58": ("d_date,d_week_seq", '"1998-02-19"u,{i}l'),
}
INNER = "(SELECT DISTINCT b.v FROM inner_rows AS b)"
JOIN_IDS = "SELECT a.id FROM outer_rows AS a INNER JOIN inner_rows AS b ON a.v = b.id"
MATCHED_LIMITS = {"join_offset_zero": JOIN_IDS + " LIMIT 0 OFFSET 1",
                  "join_offset_one": JOIN_IDS + " LIMIT 1 OFFSET 1",
                  "join_sorted_zero": JOIN_IDS + " ORDER BY a.id LIMIT 0"}
GENERATED = {
    **MATCHED_LIMITS,
    "join_limit_zero": JOIN_IDS + " LIMIT 0",
    "join_limit_one": JOIN_IDS + " LIMIT 1",
    "projected": f"SELECT a.id, {INNER} AS scalar_value FROM outer_rows AS a",
    "filtered": f"SELECT a.id FROM outer_rows AS a WHERE a.v = {INNER}",
    "joined": f"SELECT a.id FROM outer_rows AS a JOIN inner_rows AS c ON c.id = a.v WHERE c.v = {INNER}",
    "terminal": f"SELECT {INNER} AS scalar_value",
    "conditional_filter": "SELECT a.id FROM outer_rows AS a "
                          "WHERE IF(a.v = 0, a.v = (SELECT b.v FROM inner_rows AS b), TRUE)",
}
SIGNED_ZERO = {
    "zero_distinct": "SELECT DISTINCT a.fp FROM inputs AS a",
    "zero_scalar": "SELECT (SELECT DISTINCT a.fp FROM inputs AS a) AS scalar_value",
}


COLUMN_LIMITS = {
    "column_limit_width": ("", 2**32 + 1),
    "column_limit_boundary": ("", 2**32),
    "ordered_column_limit_width": (" ORDER BY id", 2**32 + 1),
    "ordered_column_limit_boundary": (" ORDER BY id", 2**32),
}
VARIANCE_CASES = ("constant_variance", "constant_variance_frontier")
GROUPING_CASES = {
    "distinct_rollup": "ROLLUP(a)",
    "distinct_cube": "CUBE(a, b)",
    "distinct_grouping_sets": "GROUPING SETS ((a), (), ())",
}
KEYED_SCALAR_CASES = ("unused_scalar_projection", "unused_scalar_filter", "rejected_scalar_filter")


def clickbench_q4_setup():
    schema = (BENCHMARK / "schema/clickbench.sql").read_text()
    fields = re.findall(r"^\s+(\w+)\s+(\w+)\s+NOT NULL", schema, flags=re.MULTILINE)
    schema = schema.replace("\n);", "\n) WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16);")
    query = "PRAGMA YqlSelect = 'force';\n" + (BENCHMARK / "yql-clickbench/q4.yql").read_text()
    return schema, query, fields, ROOT / "ydb/tests/functional/clickbench/data/hits.csv"


def clickbench_q4_inputs(count):
    schema, query, fields, fixture = clickbench_q4_setup()

    def literal(scalar_type, value):
        if scalar_type in {"String", "Bytes"}:
            # Latin-1 maps CSV bytes one-to-one, including invalid UTF-8.
            payload = (chr(b) if 32 <= b < 127 and b not in (34, 92) else f"\\x{b:02x}" for b in value.encode("latin-1"))
            return '"' + "".join(payload) + '"'
        if scalar_type == "Timestamp":
            return f'Timestamp("{value.replace(" ", "T")}Z")'
        if scalar_type == "Date":
            return f'Date("{value}")'
        return str(int(value)) + {"Int16": "s", "Int32": "", "Int64": "l"}[scalar_type]

    with fixture.open(encoding="latin-1", newline="") as stream:
        rows = ["(" + ",".join(literal(t, v) for (_, t), v in zip(fields, row, strict=True)) + ")"
                for row in islice(csv.reader(stream, strict=True), count)]
    if len(rows) != count:
        raise ValueError(f"expected {count} ClickBench fixture rows")
    seed = "UPSERT INTO hits (" + ", ".join(name for name, _ in fields) + ") VALUES\n" + ",\n".join(rows) + ";"
    return schema, query, seed


def inputs(case, count):
    if case in GROUPING_CASES:
        schema = "CREATE TABLE `/Root/GroupingKeys` (id Int64 NOT NULL, a String, b String, PRIMARY KEY (id));"
        query = ("PRAGMA YqlSelect = 'force';\nSELECT a, COUNT(DISTINCT b) AS n "
                 f"FROM `/Root/GroupingKeys` GROUP BY {GROUPING_CASES[case]};")
        rows = ("(1l,'x','same')", "(2l,'y','same')")[:count]
        seed = "UPSERT INTO `/Root/GroupingKeys` (id,a,b) VALUES " + ",".join(rows) + ";"
        return schema, query, seed
    if case in KEYED_SCALAR_CASES:
        # Generated 00-scalar-12 and 00-scalar-13. Both queries leave the
        # duplicate group unconsumed. One inner row is the success control.
        schema = "\n".join(f"CREATE TABLE `/Root/{name}` (id Int64 NOT NULL, k Int64, v Int64, "
                           "PRIMARY KEY (id)) WITH (STORE=COLUMN);" for name in ("lhs", "rhs"))
        scalar = "(SELECT r.v FROM `/Root/rhs` AS r WHERE l.id = r.k AND r.v IS NOT NULL)"
        projection = case == "unused_scalar_projection"
        select = f"l.id, {scalar} AS x" if projection else "l.id"
        tail = "" if projection else f" AND l.v > {scalar}"
        query = f"PRAGMA YqlSelect = 'force';\nSELECT {select} FROM `/Root/lhs` AS l WHERE l.v IS NOT NULL{tail};"
        rows = ("(0l,0l,0l)", "(1l,0l,0l)")[:count]
        seed = "UPSERT INTO `/Root/rhs` (id,k,v) VALUES " + ",".join(rows) + ";"
        if case == "rejected_scalar_filter":
            seed += "\nUPSERT INTO `/Root/lhs` (id,k,v) VALUES (0l,0l,NULL);"
        return schema, query, seed
    if case == "outer_join_schema":
        schema = "\n".join(f"CREATE TABLE {name} (id Int64 NOT NULL, k Int64, PRIMARY KEY (id)) "
                           "WITH (STORE=COLUMN);" for name in ("lhs", "rhs"))
        query = ("SELECT l.id AS a, r.id AS b FROM lhs AS l LEFT JOIN rhs AS r ON l.id = r.k "
                 "WHERE r.id > 0 ORDER BY l.id;")
        # A miss must never reach the output. With one inner row even the
        # entire result is empty, so the client sees only the column types.
        right = ", ".join(("(-1l,1l)", "(2l,1l)")[:count])
        seed = ("UPSERT INTO lhs (id,k) VALUES (0l,0l),(1l,1l);\n"
                f"UPSERT INTO rhs (id,k) VALUES {right};")
        return schema, query, seed
    if case == "filtered_correlated_lookup":
        schema = "\n".join(f"CREATE TABLE {name} (id Int64 NOT NULL, k Int64, v Int64, "
                           "amount Decimal(9,3), PRIMARY KEY (id)) WITH (STORE=COLUMN);"
                           for name in ("detail", "lookup", "gate"))
        query = Path(__file__).with_name("generated_correlated_scalar_filter.yql").read_text()
        lookup = ("(-1l,0l,0l)", "(0l,0l,0l)")[:count]
        seed = ("UPSERT INTO detail (id,k,v) VALUES (0l,0l,8l);\n"
                "UPSERT INTO gate (id,k,v) VALUES (0l,0l,3l);\n"
                "UPSERT INTO lookup (id,k,v) VALUES " + ",".join(lookup) + ";")
        return schema, query, seed
    if case == "clickbench_q4":
        return clickbench_q4_inputs(count)
    if case in VARIANCE_CASES:
        schema = ("CREATE TABLE samples (id Int64 NOT NULL, v Int64 NOT NULL, grp Int32 NOT NULL, "
                  "seq Int32 NOT NULL, PRIMARY KEY (id)) WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16);")
        if case == "constant_variance_frontier":
            keys = (6657243955857192272, 8930327148264942513, 7055818653147882523, 3543325315892103824)
            rows = [f"({key}l,3002399751580331l,7,{i})" for i, key in enumerate(keys[:count], 1)]
            query = ("PRAGMA YqlSelect = 'force';\n"
                     "SELECT grp, COUNT(*) AS n, STDDEV_SAMPLE(v) AS s FROM samples GROUP BY grp;\n"
                     "SELECT grp, COUNT(*) AS n FROM samples GROUP BY grp HAVING STDDEV_SAMPLE(v)>0.0;")
        else:
            query = ("PRAGMA YqlSelect = 'force';\n"
                     "SELECT COUNT(*), STDDEV_SAMPLE(v), MIN(v), MAX(v) FROM samples WHERE seq <= 4;\n"
                     "SELECT COUNT(*) FROM samples WHERE seq <= 4 HAVING STDDEV_SAMPLE(v) > 0.0;")
            rows = [f"({i * 3870849312110101}l,6755399441055746l,1,{i})" for i in range(1, count + 1)]
        return schema, query, "UPSERT INTO samples (id,v,grp,seq) VALUES " + ",".join(rows) + ";"
    if case in COLUMN_LIMITS:
        schema = ("CREATE TABLE outer_rows (id Int64 NOT NULL, v Int64, PRIMARY KEY (id)) "
                  "WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=1);")
        order, limit = COLUMN_LIMITS[case]
        sql = f"PRAGMA YqlSelect = 'force';\nSELECT id FROM outer_rows{order} LIMIT {limit}ul;"
        values = ("(1l,0l)", "(0l,0l)")[:count]
        return schema, sql, "UPSERT INTO outer_rows (id,v) VALUES " + ",".join(values) + ";"
    if case in SIGNED_ZERO:
        schema = ("CREATE TABLE inputs (id Int32 NOT NULL, fp Double, PRIMARY KEY (id)) "
                  "WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=4);")
        values = ('(1,CAST("-0.0" AS Double))', '(2,CAST("0.0" AS Double))')[:count]
        seed = "UPSERT INTO inputs (id,fp) VALUES " + ", ".join(values) + ";"
        return schema, "PRAGMA YqlSelect = 'force';\n" + SIGNED_ZERO[case] + ";", seed
    if case in GENERATED:
        key_type = "Int64" if case in MATCHED_LIMITS or case in {"join_limit_zero", "join_limit_one"} else "Int32"
        schema = "\n".join(f"CREATE TABLE {name} (id {key_type} NOT NULL, v {key_type}, PRIMARY KEY (id)) "
                           "WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=4);"
                           for name in ("outer_rows", "inner_rows"))
        rows = ", ".join(f"({i},{i})" for i in range(1, count + 1))
        seed = f"UPSERT INTO inner_rows (id,v) VALUES {rows};"
        if case in MATCHED_LIMITS:
            seed += "\nUPSERT INTO outer_rows (id,v) VALUES (10l,1l),(20l,2l);"
        if case == "conditional_filter":
            seed += "\nUPSERT INTO outer_rows (id,v) VALUES (10,7);"
        return schema, "PRAGMA YqlSelect = 'force';\n" + GENERATED[case] + ";", seed

    if case == "top_payload":
        source = Path(__file__).with_name("generated_top_payload.yql")
    elif case == "membership_limit_zero":
        source = Path(__file__).with_name("generated_membership_limit_zero.yql")
    else:
        source = BENCHMARK / f"yql-tpcds/{'q58' if case == 'q58_filtered' else case}.yql"
    sql = source.read_text()
    if case == "q58_filtered":
        sql, changes = re.subn(r"WHERE(\s+)d_week_seq == \(", r"WHERE\1d_year == 1999l AND d_week_seq == (", sql)
        if changes != 3:
            raise ValueError("expected the three week membership predicates in Q58")
    tables = set(re.findall(r"`(\w+)`", sql))
    definitions = dict((name, ddl) for ddl, name in re.findall(
        r"(CREATE TABLE `/Root/test/ds/(\w+)` \([^;]*\));", (BENCHMARK / "schema/tpcds.sql").read_text()
    ))
    schema = "\n".join(definitions[name] + " WITH (STORE=COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT=16);"
                       for name in sorted(tables))
    if case == "top_payload":
        # One shard keeps both competing rows on a single local TopSort.
        schema = schema.replace("PARTITIONS_COUNT=16", "PARTITIONS_COUNT=1")
        names = ["(1l, 'a'u, 'Ann'u, 1l)", "(2l, 'z'u, NULL, 1l)"][:count]
        seed = """PRAGMA TablePathPrefix = '/Root/test/ds';
UPSERT INTO household_demographics (hd_demo_sk, hd_income_band_sk) VALUES (1l, 1l);
UPSERT INTO income_band (ib_income_band_sk, ib_lower_bound, ib_upper_bound) VALUES (1l, 32287l, 50000l);
UPSERT INTO customer (c_customer_sk, c_customer_id, c_first_name, c_current_hdemo_sk) VALUES """
        return schema, sql, seed + ", ".join(names) + ";"
    if case == "membership_limit_zero":
        fields, values = "d_year,d_week_seq", "2000l,7l"
    else:
        fields, values = DATES["q58" if case == "q58_filtered" else case]
    rows = ", ".join(f'({i}l,"d{i}"u,{values.format(i=i)})' for i in range(1, count + 1))
    seed = f"UPSERT INTO `/Root/test/ds/date_dim` (d_date_sk,d_date_id,{fields}) VALUES {rows};"
    return schema, "PRAGMA TablePathPrefix = '/Root/test/ds';\n" + sql, seed


def config(new_rbo, spilling, *, enable_shuffle_elimination=False):
    source = (KQPRUN / "configuration/app_config.conf").read_text()
    fields = {
        "EnableNewRBO": str(new_rbo).lower(), "EnableFallbackOnDML": "false",
        "EnableFallbackToYqlOptimizer": "false", "EnableFallbackOnRowTables": "false",
        "AllowOlapDataQuery": "true", "DefaultLangVer": "202603", "BackportMode": "All",
        "EnableQueryServiceSpilling": str(spilling).lower(),
        "EnableSpillingInHashJoinShuffleConnections": str(spilling).lower(),
        "EnableSpillingNodes": '"All"' if spilling else '"None"',
    }
    if enable_shuffle_elimination:
        fields["DefaultEnableShuffleElimination"] = "true"
    for key in fields:
        source = re.sub(rf"^  {key}:.*\n", "", source, flags=re.MULTILINE)
    return source.replace("TableServiceConfig {", "TableServiceConfig {\n" +
                          "\n".join(f"  {k}: {v}" for k, v in fields.items()))


def replay(work, case, count, new_rbo):
    mode = "new" if new_rbo else "legacy"
    out = work / f"{case}-{mode}-{count}"
    out.mkdir(parents=True)
    schema, query, seed = inputs(case, count)
    full_json = case == "outer_join_schema" or case in GROUPING_CASES
    for name, source in (("schema.yql", schema), ("seed.yql", seed), ("query.yql", query),
                         ("config.conf", config(new_rbo, case == "q14", enable_shuffle_elimination=case in VARIANCE_CASES))):
        (out / name).write_text(source)
    with (out / "run.log").open("w") as log:
        proc = subprocess.run([
            KQPRUN / "kqprun", "--app-config", "config.conf",
            *(("--udf", ROOT / "yql/essentials/udfs/common/math/libmath_udf.so") if case in VARIANCE_CASES else ()),
            "--scheme-query", "schema.yql",
            "--script-query", "seed.yql", "--script-query", "query.yql", "-C", "query", "-C", "query",
            "--node-count", "1", "--stats-mode", "none", "--stats-mode", "profile", "--plan-format", "json",
            "--script-plan-file", "/dev/null", "--script-plan-file", "plan.json",
            "--script-ast-file", "/dev/null", "--script-ast-file", "program.yql",
            "--result-file", "rows.txt", "--result-format", "full-json" if full_json else "full-proto",
        ], cwd=out, stdout=log, stderr=subprocess.STDOUT)
    log = (out / "run.log").read_text()
    if proc.returncode:
        status = re.search(r"Request finished with status: (\w+)", log)
        if (case == "top_payload" and "Executing query 1" in log and status and
                "Failed to unwrap empty optional" in log and "top payload was null" in log):
            return {"error": "null_top_payload", "status": status[1]}
        if case in {"membership_limit_zero", "join_limit_zero", "join_offset_zero", "join_sorted_zero"} and "Executing query 1" in log and status:
            if "Unsupported access to 'WideFetch' method" in log and "TFromFlowWrapper" in log:
                return {"error": "unsupported_wide_fetch", "status": status[1]}
            if "mkql_narrow_map.cpp" in log and "Expected wide flow." in log:
                return {"error": "expected_wide_flow", "status": status[1]}
        if ("Executing query 1" not in log or status is None or
                not any(msg in log for msg in ("Scalar subquery returned more than one row",
                                               "More than one row returned by a subquery used as an expression"))):
            raise RuntimeError(f"unclassified execution failure in {out / 'run.log'}")
        return {"error": "scalar_cardinality", "status": status[1]}
    rows = (out / "rows.txt").read_text()
    if full_json:
        response = json.loads(rows)
        return {"columns": response["columns"], "rows": response.get("rows", [])}
    sets = re.split(r"^Result set \d+:\n", rows, flags=re.MULTILINE)
    bodies = sets[1:] if len(sets) > 1 else sets
    expected_sets = 2 if case == "q14" or case in VARIANCE_CASES else 1
    if len(bodies) != expected_sets or not all(body.startswith("columns {") for body in bodies):
        raise RuntimeError(f"incomplete query response in {out / 'rows.txt'}")
    result = {"rows_per_result": [len(re.findall(r"^rows \{", body, re.MULTILINE)) for body in bodies]}
    if case == "clickbench_q4":
        mean, = re.findall(r"double_value: (\S+)", rows)
        result["mean_binary64"] = float(mean).hex()
    if case in COLUMN_LIMITS and COLUMN_LIMITS[case][0]:
        result["ids"] = [int(value) for value in re.findall(r"int64_value: (-?\d+)", rows)]
    if case in VARIANCE_CASES:
        deviation, = re.findall(r"double_value: (\S+)", bodies[0])
        result["sample_standard_deviation"] = float(deviation)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=(*DATES, *GENERATED, *SIGNED_ZERO, *COLUMN_LIMITS, "top_payload", "q58_filtered",
                                         "membership_limit_zero", "filtered_correlated_lookup", "outer_join_schema",
                                         "clickbench_q4", *VARIANCE_CASES, *KEYED_SCALAR_CASES, *GROUPING_CASES))
    parser.add_argument("--work", type=Path, required=True, help="directory for fresh run subdirectories")
    args = parser.parse_args()
    counts = (3, 4) if args.case in VARIANCE_CASES else (1, 2)
    if args.case == "clickbench_q4":
        counts = (8, 16)
    for count in counts:
        for new in (False, True):
            result = replay(args.work.resolve(), args.case, count, new)
            print(json.dumps({"case": args.case, "inner_rows": count, "new_rbo": new, **result}), flush=True)


if __name__ == "__main__":
    main()
