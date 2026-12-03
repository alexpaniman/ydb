"""Compare native benchmark results with shuffle elimination enabled and disabled."""

import argparse
import json
import re
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
BENCHMARK = ROOT / "ydb/core/kqp/ut/rbo/data"
KQPRUN = ROOT / "ydb/tests/tools/kqprun"


def seed_path(query):
    if query == "clickbench-avg-threshold":
        return HERE / "clickbench_avg_threshold_seed.yql"
    if query == "inventory-variance":
        return HERE / "inventory_variance_seed.yql"
    if query == "q13-positive":
        return HERE / "tpcds_q13_cancellation_seed.yql"
    return HERE / f"tpcds_{'q17' if query == 'q17-threshold' else query}_seed.yql"


def prepare_inputs(work, query, seed=None):
    storage = " WITH (STORE = COLUMN, AUTO_PARTITIONING_MIN_PARTITIONS_COUNT = 16);"
    if query == "clickbench-avg-threshold":
        schema = (BENCHMARK / "schema/clickbench.sql").read_text().rstrip()
        (work / "schema.yql").write_text(schema.removesuffix(";") + storage + "\n")
        (work / "query.yql").write_bytes((HERE / "clickbench_avg_threshold.yql").read_bytes())
        return
    seed = seed or seed_path(query)
    tables = re.findall(r"^UPSERT INTO `/Root/test/ds/(\w+)`", seed.read_text(), re.MULTILINE)
    schema = (BENCHMARK / "schema/tpcds.sql").read_text()
    statements = {name: ddl for ddl, name in re.findall(
        r"(CREATE TABLE `/Root/test/ds/(\w+)` \([^;]*\));", schema
    )}
    if query == "inventory-variance":
        sql_file = HERE / "inventory_variance_threshold.yql"
    elif query == "q17-threshold":
        sql_file = HERE / "tpcds_q17_threshold.yql"
    else:
        sql_file = BENCHMARK / f"yql-tpcds/{query.split('-')[0]}.yql"
    sql = sql_file.read_text()
    # Q35 also reads the empty catalog_sales table.
    tables.extend(name for name in re.findall(r"`(\w+)`", sql) if name in statements)
    (work / "schema.yql").write_text("\n".join(
        statements[name] + storage for name in dict.fromkeys(tables)
    ))
    if query == "q13-positive":
        sql = sql.rstrip().removesuffix(";") + "\nHAVING Avg(ss_quantity) > 0.0;\n"
    (work / "query.yql").write_text("PRAGMA TablePathPrefix = '/Root/test/ds';\n" + sql)


def run(work, query, enabled, seed=None):
    mode = "enabled" if enabled else "disabled"
    config = (KQPRUN / "configuration/app_config.conf").read_text()
    fields = {
        "DefaultEnableShuffleElimination": str(enabled).lower(),
        "EnableNewRBO": "true", "EnableFallbackToYqlOptimizer": "false",
        "EnableFallbackOnRowTables": "false", "EnableFallbackOnDML": "false",
        "AllowOlapDataQuery": "true", "DefaultLangVer": "202603", "BackportMode": "All",
        "EnableQueryServiceSpilling": str(query == "q39").lower(),
        "EnableSpillingInHashJoinShuffleConnections": str(query == "q39").lower(),
        "EnableSpillingNodes": '"All"' if query == "q39" else '"None"',
    }
    for key in fields:
        config = re.sub(rf"^  {key}:.*\n", "", config, flags=re.MULTILINE)
    config = config.replace("TableServiceConfig {", "TableServiceConfig {\n" +
                            "\n".join(f"  {k}: {v}" for k, v in fields.items()))
    (work / f"{mode}.conf").write_text(config)
    result = work / f"{mode}.result"
    with (work / f"{mode}.log").open("w") as log:
        subprocess.run([
            KQPRUN / "kqprun", "--app-config", f"{mode}.conf",
            "--udf", ROOT / "yql/essentials/udfs/common/math/libmath_udf.so",
            "--scheme-query", "schema.yql", "--script-query", seed or seed_path(query),
            "--script-query", "query.yql", "-C", "query", "-C", "query", "--node-count", "1",
            "--stats-mode", "none", "--stats-mode", "profile", "--plan-format", "json",
            "--script-plan-file", "/dev/null", "--script-plan-file", f"{mode}.plan.json",
            "--result-file", result, "--result-format", "full-proto",
        ], cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
    proto = result.read_text()
    if query != "q39" and proto.startswith("columns {") and not re.search(r"^Result set ", proto, re.MULTILINE):
        return [len(re.findall(r"^rows \{", proto, re.MULTILINE))]
    sets = re.split(r"^Result set (\d+):\n", proto, flags=re.MULTILINE)
    if sets[1::2] != (["1", "2"] if query == "q39" else ["1"]):
        raise ValueError(f"{result} did not contain all expected result sets")
    return [len(re.findall(r"^rows \{", body, re.MULTILINE)) for body in sets[2::2]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", choices=("q7", "q13", "q13-positive", "q17", "q17-threshold", "q22",
                                          "q26", "q27", "q35", "q39", "q85", "inventory-variance",
                                          "clickbench-avg-threshold"))
    parser.add_argument("output", type=Path, help="new directory for both plans, full results and logs")
    parser.add_argument("--seed", type=Path, help="use these benchmark table UPSERTs in both runs")
    options = parser.parse_args()
    work = options.output.resolve()
    work.mkdir(parents=True)
    seed = options.seed.resolve() if options.seed else seed_path(options.query)
    prepare_inputs(work, options.query, seed)
    counts = {mode: run(work, options.query, mode == "enabled", seed) for mode in ("enabled", "disabled")}
    different = (work / "enabled.result").read_bytes() != (work / "disabled.result").read_bytes()
    print(json.dumps({"query": options.query, "result_set_row_counts": counts,
                      "results_differ": different, "output": str(work)}))
    raise SystemExit(int(different))
