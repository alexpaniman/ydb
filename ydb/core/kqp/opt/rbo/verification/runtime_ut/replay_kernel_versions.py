"""Replay filter initialization on the first input batch and on an empty scan."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from replay_integer_arithmetic import run_kqprun
from replay_scalar_demand import config


DATE_TABLE = """CREATE TABLE `/Root/R` (
    id Int32 NOT NULL, payload1 String, ts Date, PRIMARY KEY (id)
) WITH (STORE=COLUMN);"""
REGEXP_TABLE = """CREATE TABLE `/Root/foo` (
    id Int64 NOT NULL, str String, u_str Utf8, PRIMARY KEY (id)
) WITH (STORE=COLUMN);"""
DATE_ERROR = "%z specifier is not available before language version 2025.05"
REGEXP_ERROR = "Regexp compilation failed"


def cases():
    # SELECT 1 keeps the two-script invocation identical without writing any rows.
    for label, seed, offset, expected in (
        ("empty", "SELECT 1;", "+0000", []),
        ("null", "UPSERT INTO `/Root/R` (id) VALUES (1);", "+0000", []),
        ("witness", """UPSERT INTO `/Root/R` (id,payload1,ts) VALUES (0,"",Date("1970-01-01"));""", "+0000", []),
        ("match", """UPSERT INTO `/Root/R` (id,ts) VALUES (2,Date("2023-10-20"));""", "+0000", [2]),
        ("east", """UPSERT INTO `/Root/R` (id,ts) VALUES (1,Date("2023-10-19"));""", "+0530", [1]),
    ):
        query = f"""SELECT * FROM `/Root/R` AS R
WHERE R.ts = DateTime::MakeDate(DateTime::Parse('%Y-%m-%d %z')("2023-10-20 {offset}"));"""
        yield "date-" + label, DATE_TABLE, seed, "OptEnableOlapPushdown", query, expected, DATE_ERROR

    for label, seed in (
        ("empty", "SELECT 1;"),
        ("null", "UPSERT INTO `/Root/foo` (id) VALUES (1l);"),
        ("witness", """UPSERT INTO `/Root/foo` (id,str,u_str) VALUES (Int64("-9223372036854775808"),"",""u);"""),
        ("text", """UPSERT INTO `/Root/foo` (id,str) VALUES (1l,"foo");"""),
    ):
        query = "SELECT id FROM `/Root/foo` WHERE str REGEXP '(' ORDER BY id;"
        expected = [] if label == "empty" else REGEXP_ERROR
        yield "regexp-" + label, REGEXP_TABLE, seed, "OptEnableOlapPushdownRegexp", query, expected, REGEXP_ERROR


def replay(work, binary, new, schema, seed, query, error):
    work.mkdir(parents=True)
    for file, text in (("config.conf", config(new, False)), ("schema.yql", schema),
                       ("seed.yql", seed), ("query.yql", query)):
        (work / file).write_text(text)
    try:
        rows = json.loads(run_kqprun(work, binary=binary))
    except subprocess.CalledProcessError:
        if error not in (work / "run.log").read_text():
            raise
        return error
    slot = "int32_value" if schema == DATE_TABLE else "int64_value"
    return [int(row["items"][0][slot]) for row in rows.get("rows", ())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="directory for fresh replay subdirectories")
    parser.add_argument("--kqprun", type=Path, help="override the local kqprun executable")
    args = parser.parse_args()
    binary = args.kqprun.resolve() if args.kqprun else None
    os.environ["YQL_RE2_REGEXP_PROBABILITY_FAIL"] = "0"
    for case, schema, seed, switch, query, expected, error in cases():
        for push in ("false", "true"):
            result = {"case": case, "pushdown": push == "true", "expected": expected}
            sql = f'PRAGMA Kikimr.{switch} = "{push}";\n{query}'
            for mode in ("legacy", "new"):
                dest = args.work / f"{case}-{push}-{mode}"
                result[mode] = replay(dest, binary, mode == "new", schema, seed, sql, error)
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
