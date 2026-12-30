"""Run the original historical SQL with legacy optimization and New RBO.

No edits to the plans. Each engine runs against a fresh database. Report
the two observations next to the reference, even if both engines agree.
"""

import argparse
from decimal import Decimal
import json
import math
from pathlib import Path
import re
import struct
import subprocess

from replay_integer_arithmetic import run_kqprun
from replay_scalar_demand import config
from replay_tpcds_shuffle import KQPRUN

from offline.corpus import digest
from offline.history.native_cases import DATABASES, EXPERIMENTS
from rbo_verifier.decimal import NAN
from tools.regression_inputs import FIXTURES, saved_inputs


# These are SQL answers on the seeds below. Derive neither the answers
# nor the required nullability of the right key from either engine.
EXPECTED = {
    "PullMap-01": [[None, 4]], "Residual-01": [],
    "Hyperedge-01": [], "OuterNull-01": [[1, 9]], "Pair-01": [[1, 1]],
    "Opposite-01": [[1], [4]], "Distinct-01": [[1]], "Semi-01": [[0]],
    "FullGroup-01": [[None, 2]], "Shuffle-01": [[1, 1]],
    "LateCast-01": [[16]], "LateCast-02": [[16]],
    "Scalar-01": [], "Rollup-01": [[None, 1], [1, 1], [2, 1]],
    "Scale-01": [[1]], "Required-01": [[1, 2]], "DecimalNan-01": [], "EmptySum-01": [[1, 0]],
    **{f"Width-{i:02}": [[1], [4]] for i in range(1, 4)},
    **{f"Sharding-{i:02}": [[2, 1], [4, 2]] for i in range(1, 4)},
    "LookupHash-01": [[2, 2, 2], [3, 3, 3]],
    "LookupHash-02": [[2, 2, 2, 2], [3, 3, 3, 3]],
    "LeftFilter-01": [[1, None]], "ExistsFilter-01": [], "ExistsFilter-02": [[1]],
    "GroupedKey-01": [], "FloatClosure-01": [[2**53, 2**53 + 1]], "Coalesced-01": [[7]],
    "FloatClosure-02": [[1, 1]],
    "Unwrap-01": [["present"]], "Unwrap-02": [["present"]], "ScalarType-01": [[1, 0]],
}
OPTIONAL_RESULTS = {"Required-01": "b", "ScalarType-01": "n"}
DECIMALS = {("D", "b"): (10, 0), ("E", "b"): (12, 1), ("Decs", "k"): (22, 2)}


def database(test):
    if test.query.startswith("Sharding"):
        source = "Uni" if test.name == "uniform" else "Mod"
        return {source: [{"a": 2}, {"a": 4}], "Matches": [{"a": 1, "b": 2}, {"a": 2, "b": 4}]}
    if test.query.startswith("Width"):
        return {"A": [{"id": 1}, {"id": 4}]}
    if test.query.startswith("LateCast"):
        # Exercise multiple physical hash destinations, in addition to
        # the single matching key used by the symbolic routing model.
        return {"Nums": [{"k": i} for i in range(1, 17)],
                "Decs": [{"id": i, "k": i * 100} for i in range(1, 17)]}
    if test.query == "Required-01":
        return {"A": [{"id": 1}], "B": [{"id": 2, "b": 1}]}
    if test.query == "ScalarType-01":
        return {"A": [{"id": 1}], "B": []}
    if test.query.startswith("Unwrap"):
        return {"Payload": [{"id": 1, "s": "present"}, {"id": 2, "s": None}]}
    return DATABASES[test.name]


def finite_double(value):
    number, = struct.unpack(">d", bytes.fromhex(value["bits"]))
    if not math.isfinite(number):
        raise ValueError("the SQL replay needs a finite Double key")
    return number


def literal(table, key, value):
    if value is None:
        return "NULL"
    if table == "Payload" and key == "s":
        if not isinstance(value, str) or not value.isascii() or not value.isalpha():
            raise ValueError(f"expected a plain ASCII payload, got {value!r}")
        return f"'{value}'"
    if (table, key) in DECIMALS:
        precision, scale = DECIMALS[table, key]
        text = "nan" if value == NAN else format(Decimal(value).scaleb(-scale), "f")
        cast = f"CAST('{text}' AS Decimal({precision},{scale}))"
        return f"Unwrap({cast})" if table == "Decs" else cast
    if (table, key) == ("DoubleKeys", "k"):
        return repr(finite_double(value))
    wide = table in ("Nums", "Decs", "Payload", "LeftNums", "RightNums") or (table, key) == ("DoubleKeys", "id")
    return str(value) + ("l" if wide else "")


def seed(data):
    for table, rows in data.items():
        if not rows:
            continue
        columns = list(rows[0])
        if any(row.keys() != rows[0].keys() for row in rows):
            raise ValueError(f"inconsistent seed columns for {table}")
        values = ["(" + ", ".join(literal(table, k, row[k]) for k in columns) + ")" for row in rows]
        yield f"UPSERT INTO `/Root/{table}` ({', '.join(columns)}) VALUES {', '.join(values)};"


def result_value(cell):
    (key, value), = cell.items()
    if key == "null_flag_value":
        return None
    if key == "bytes_value" and isinstance(value, str):
        # kqprun --result-format full-json emits the literal String.
        return value
    if key not in {"int32_value", "int64_value", "uint64_value"} or type(value) is not int:
        raise ValueError(f"unexpected result cell {cell}")
    return value


def replay(work, binary, new, query, files):
    work.mkdir(parents=True, exist_ok=False)
    for name, text in {**files, "config.conf": config(new, False)}.items():
        (work / name).write_text(text)
    try:
        result = json.loads(run_kqprun(work, binary=binary))
    except subprocess.CalledProcessError:
        message = {"Scalar-01": "Scalar subquery returned more than one row",
                   "Unwrap-01": "Failed to unwrap empty optional"}.get(query)
        if not message or message not in (work / "run.log").read_text(errors="replace"):
            raise
        return {"error": message}
    rows = [[result_value(c) for c in r["items"]] for r in result.get("rows", [])]
    if query in ("Rollup-01", "LookupHash-01", "LookupHash-02"):
        # These queries have no ORDER BY.
        rows.sort(key=lambda row: (row[0] is not None, row[0]))
    answer = {"rows": rows}
    if key := OPTIONAL_RESULTS.get(query):
        column, = (c for c in result["columns"] if c["name"] == key)
        answer[key + "_nullable"] = "optional_type" in column["type"]
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--kqprun", type=Path, default=KQPRUN / "kqprun")
    parser.add_argument("--case", action="append", choices=[t.name for t in EXPERIMENTS])
    args = parser.parse_args()
    binary = args.kqprun.resolve()
    fixture = FIXTURES / "optimizer-history.sql"
    schema, queries = saved_inputs(fixture)
    tables = {name: ddl for ddl, name in re.findall(r"(CREATE TABLE `/Root/(\w+)`[^;]+;)", schema)}
    report = {"kqprun_sha256": digest(binary), "fixture_sha256": digest(fixture), "results": {}}
    for test in EXPERIMENTS:
        if args.case and test.name not in args.case:
            continue
        data = database(test)
        files = {"schema.yql": "\n".join(tables[t] for t in data), "seed.yql": "\n".join(seed(data)),
                 "query.yql": queries[test.query + ".sql"]}
        expected = {"rows": EXPECTED[test.query]}
        if key := OPTIONAL_RESULTS.get(test.query):
            expected[key + "_nullable"] = True
        entry = {"query": test.query, "expected": expected}
        for mode in ("legacy", "new"):
            work = args.work / f"{test.name}-{mode}"
            entry[mode] = replay(work, binary, mode == "new", test.query, files)
            if mode == "new" and test.query.startswith(("Sharding", "LookupHash")):
                # The hint is a request. Keep the actual exchanges separate
                # from the SQL answer when comparing a future optimizer.
                program = (work / "program.yql").read_text()
                entry["new_hash_exchanges"] = [line.strip() for line in program.splitlines()
                                               if "(DqCnHashShuffle " in line]
        report["results"][test.name] = entry
        print(test.name, json.dumps(entry), flush=True)
    with (args.work / "results.json").open("x") as stream:
        json.dump(report, stream, indent=2)


if __name__ == "__main__":
    main()
