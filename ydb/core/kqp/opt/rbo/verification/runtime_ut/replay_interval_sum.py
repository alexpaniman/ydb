"""Replay the three-row Interval SUM discrepancy and its two-row control."""

import argparse
import json
from pathlib import Path

from replay_integer_arithmetic import run_kqprun
from replay_scalar_demand import config
from tools.regression_inputs import FIXTURES, saved_inputs


def total(cell):
    if "null_flag_value" in cell:
        return None
    return int(cell["int64_value"])


def replay(work, binary, schema, query, count, new):
    work.mkdir(parents=True)
    seed = "UPSERT INTO `/Root/t1` (a) VALUES " + ", ".join(f"({k}l)" for k in range(1, count + 1)) + ";"
    for file, text in (("config.conf", config(new, False)), ("schema.yql", schema),
                       ("seed.yql", seed), ("query.yql", query)):
        (work / file).write_text(text)
    response = json.loads(run_kqprun(work, binary=binary))
    return [total(row["items"][-1]) for row in response["rows"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="directory for fresh replay subdirectories")
    parser.add_argument("--kqprun", type=Path, help="override the local kqprun executable")
    args = parser.parse_args()
    binary = args.kqprun.resolve() if args.kqprun else None
    schema, queries = saved_inputs(FIXTURES / "interval-overflow.sql")
    for name, query in queries.items():
        for count in (2, 3):
            # The full sum exceeds the 49,673 day limit at either cardinality.
            rows = count if "OVER ()" in query else 1
            result = {"query": name, "input_rows": count, "expected": [None] * rows}
            for mode in ("legacy", "new"):
                dest = args.work / f"{Path(name).stem}-{count}-{mode}"
                result[mode] = replay(dest, binary, schema, query, count, mode == "new")
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
