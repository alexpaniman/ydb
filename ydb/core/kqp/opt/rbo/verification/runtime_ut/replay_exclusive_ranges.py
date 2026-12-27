"""Replay strict and inclusive row ranges on the single input (k=42, subkey=0)."""

import argparse
import json
import operator
from pathlib import Path
import re

from replay_integer_arithmetic import run_kqprun
from replay_scalar_demand import config
from tools.regression_inputs import exclusive_range_examples


COMPARE = {">": operator.gt, ">=": operator.ge, "<": operator.lt, "<=": operator.le, "=": operator.eq}


def expected(query):
    """Evaluate the fixture's conjunction directly on the seed row."""
    cols = {"k": 42, "subkey": 0}
    params = {"$p": 42, "$lo": 42, "$hi": 42}
    matches = []
    for term in query.split(" WHERE ")[1].removesuffix(";").split(" AND "):
        column, op, rhs = term.split()
        atom = re.fullmatch(r'Int(?:32|64)\("(\d+)"\)', rhs)
        value = params[rhs] if rhs in params else int(atom[1] if atom else rhs)
        matches.append(COMPARE[op](cols[column], value))
    return [42] if all(matches) else []


def replay(work, binary, name, ddl, query, new):
    work.mkdir(parents=True)
    dtype, slot = ("Int32", 1) if "Int32" in name else ("Int64", 3)
    extra, zero = (", subkey", ", 0") if name.endswith("Pair") else ("", "")
    seed = f'UPSERT INTO `/Root/{name}` (k{extra}) VALUES ({dtype}("42"){zero});'
    for file, text in (("config.conf", config(new, False)), ("schema.yql", ddl),
                       ("seed.yql", seed), ("query.yql", query)):
        (work / file).write_text(text)
    parameters = []
    for parameter in re.findall(r"DECLARE \$(\w+) AS", query):
        (work / f"{parameter}.pb").write_text(f"type {{ type_id: {slot} }} value {{ {dtype.lower()}_value: 42 }}")
        parameters.append(f"{parameter}@{parameter}.pb")
    rows = json.loads(run_kqprun(work, binary=binary, parameters=parameters))
    return [int(row["items"][0][dtype.lower() + "_value"]) for row in rows.get("rows", ())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="directory for fresh replay subdirectories")
    parser.add_argument("--kqprun", type=Path, help="override the local kqprun executable")
    args = parser.parse_args()
    binary = args.kqprun.resolve() if args.kqprun else None
    for name, ddl, queries in exclusive_range_examples():
        for i, query in enumerate(queries, 1):
            case = f"{name}-{i:02}"
            result = {"query": case + ".sql", "expected": expected(query)}
            for mode in ("legacy", "new"):
                result[mode] = replay(args.work / f"{case}-{mode}", binary, name, ddl, query, mode == "new")
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
