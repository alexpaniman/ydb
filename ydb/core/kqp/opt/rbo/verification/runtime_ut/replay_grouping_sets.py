"""Replay duplicate empty grouping sets in isolated legacy and new RBO processes."""

import argparse
import json
from pathlib import Path
import resource
import signal
import subprocess

from replay_integer_arithmetic import run_kqprun
from replay_scalar_demand import config


SCHEMA = "CREATE TABLE `/Root/RboEmptyGrouping` (Id Int64 NOT NULL, PRIMARY KEY (Id));"
SEED = "UPSERT INTO `/Root/RboEmptyGrouping` (Id) VALUES (1l), (2l);"
QUERY = """PRAGMA YqlSelect = 'force';
SELECT COUNT(*) AS Groups{projection} FROM (
    SELECT COUNT(*) AS n FROM `/Root/RboEmptyGrouping`
    GROUP BY GROUPING SETS ((), ())
) AS g;"""


def replay(work, binary, new, populated, visible):
    work.mkdir(parents=True, exist_ok=False)
    query = QUERY.format(projection=", SUM(n) AS RowsTotal" if visible else "")
    for name, text in (("config.conf", config(new, False)), ("schema.yql", SCHEMA),
                       ("seed.yql", SEED if populated else "SELECT 1;"), ("query.yql", query)):
        (work / name).write_text(text)
    try:
        rows = json.loads(run_kqprun(work, binary=binary)).get("rows", ())
    except subprocess.CalledProcessError as error:
        # A broken template can abort the optimizer before it returns a status.
        if error.returncode < 0:
            return signal.Signals(-error.returncode).name
        if "Request finished with status: INTERNAL_ERROR" in (work / "run.log").read_text():
            return "INTERNAL_ERROR"
        raise
    return [[field.get("uint64_value") for field in row["items"]] for row in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--kqprun", type=Path, help="override the local kqprun executable")
    args = parser.parse_args()
    binary = args.kqprun.resolve() if args.kqprun else None
    resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
    for visible in (False, True):
        for count in (0, 2):
            case = ("visible" if visible else "unused") + f"-{count}"
            result = {"case": case, "expected": [[2, count * 2]] if visible else [[2]]}
            for mode in ("legacy", "new"):
                result[mode] = replay(args.work / f"{case}-{mode}", binary, mode == "new", count, visible)
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
