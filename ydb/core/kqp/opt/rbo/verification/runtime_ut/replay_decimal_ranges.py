"""Replay Decimal key predicates against ordinary comparisons on six known keys."""

import argparse
from decimal import Decimal
import json
import operator
from pathlib import Path
import subprocess

from replay_integer_arithmetic import run_kqprun
from replay_scalar_demand import config
from tools.regression_inputs import decimal_range_examples, decimal_range_predicates


KEYS = ("-inf", "-1", "0", "1", "inf", "nan")
COMPARE = {"=": operator.eq, "!=": operator.ne, ">": operator.gt, ">=": operator.ge,
           "<": operator.lt, "<=": operator.le}
SEED = "UPSERT INTO `/Root/DecimalRanges` (K, Id) VALUES " + ", ".join(
    f'(Decimal("{key}", 10, 0), {i})' for i, key in enumerate(KEYS, 1)) + ";"


def expected(op, value):
    def matches(key):
        if "nan" in (key, value):
            return op == "!="
        return COMPARE[op](Decimal(key), Decimal(value))

    return [i for i, key in enumerate(KEYS, 1) if matches(key)]


def replay(work, binary, schema, query, parameter, new):
    work.mkdir(parents=True)
    for file, text in (("config.conf", config(new, False)), ("schema.yql", schema),
                       ("seed.yql", SEED), ("query.yql", query)):
        (work / file).write_text(text)
    if parameter is not None:
        # YQL's NaN sentinel follows positive infinity at 10**35.
        value = {"-1": -1, "nan": 10**35 + 1}[parameter]
        high, low = divmod(value % 2**128, 2**64)
        (work / "p.pb").write_text("type { decimal_type { precision: 10 scale: 0 } } "
                                   f"value {{ low_128: {low} high_128: {high} }}")
    try:
        rows = json.loads(run_kqprun(work, binary=binary, parameters=("p@p.pb",) if parameter is not None else ()))
    except subprocess.CalledProcessError:
        log = (work / "run.log").read_text()
        if "status: BAD_REQUEST" in log and "predicates from/to not intersected" in log:
            return "BAD_REQUEST"
        raise
    if [column["name"] for column in rows["columns"]] != ["Id"]:
        raise ValueError(f"unexpected result schema in {work}")
    # The protobuf JSON printer omits repeated fields with zero elements.
    return sorted(row["items"][0]["int32_value"] for row in rows.get("rows", ()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="directory for fresh replay subdirectories")
    parser.add_argument("--kqprun", type=Path, help="override the local kqprun executable")
    parser.add_argument("--all", action="store_true", help="try every operator and bind both -1 and NaN")
    args = parser.parse_args()
    binary = args.kqprun.resolve() if args.kqprun else None
    for store in ("row", "column"):
        schema, queries = decimal_range_examples(column_store=store == "column")
        for i, ((op, value), query) in enumerate(zip(decimal_range_predicates(), queries, strict=True), 1):
            if not args.all and (op, value) not in {("=", "nan"), (">", "0"), ("<", "0"), (">", None)}:
                continue
            probes = ("-1", "nan") if args.all else ("-1",)
            for parameter in probes if value is None else (None,):
                result = {"store": store, "query": f"DecimalRange-{i:02}.sql", "op": op,
                          "rhs": value or f"$p = {parameter}", "expected": expected(op, value or parameter)}
                suffix = "-nan" if parameter == "nan" else ""
                for mode in ("legacy", "new"):
                    dest = args.work / f"{store}-{i:02}-{mode}{suffix}"
                    result[mode] = replay(dest, binary, schema, query, parameter, mode == "new")
                print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
