"""Replay original ClickBench Q4 on the full checked-in fixture in both optimizer modes."""

import argparse
import csv
import hashlib
import json
import socket
import subprocess
import time
from pathlib import Path

from replay_scalar_demand import KQPRUN, ROOT, clickbench_q4_setup, config


def fixture_control(fixture, fields):
    position = fields.index("UserID")
    count = total = 0
    with fixture.open(encoding="latin-1", newline="") as stream:
        for row in csv.reader(stream, strict=True):
            count += 1
            total += int(row[position])
    with fixture.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return count, total, digest


def replay(work, mode, repeats, schema, query, fixture, fields, control):
    out = work / mode
    out.mkdir(parents=True)
    (out / "schema.yql").write_text(schema)
    (out / "query.yql").write_text(query)
    (out / "config.conf").write_text(config(mode == "new", False))
    with socket.socket() as reserve:
        reserve.bind(("127.0.0.1", 0))
        port = reserve.getsockname()[1]
    client = [ROOT / "ydb/apps/ydb/ydb", "-e", f"grpc://127.0.0.1:{port}", "-d", "/Root",
              "--no-discovery", "--profile-file", out / "profile.yaml"]
    with (out / "server.log").open("w") as log, (out / "client.log").open("w") as errors:
        def run(*args):
            return subprocess.run([*client, *args], cwd=out, check=True, stdout=subprocess.PIPE,
                                  stderr=errors, timeout=600).stdout

        server = subprocess.Popen([KQPRUN / "kqprun", "--app-config", "config.conf", "--scheme-query", "schema.yql",
                                   "--node-count", "1", f"--grpc={port}", "--hold"], cwd=out, stdout=log, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 120
            while "Initialization finished" not in (out / "server.log").read_text():
                if server.poll() is not None or time.monotonic() >= deadline:
                    raise RuntimeError(f"YDB failed to start, see {out / 'server.log'}")
                time.sleep(0.2)
            run("import", "file", "csv", "--path", "/Root/hits", "--columns", ",".join(fields), fixture)
            counts = json.loads(run("sql", "-s", "SELECT COUNT(*) AS n, SUM(CAST(UserID AS Decimal(35,0))) AS total FROM `/Root/hits`",
                                    "--format", "json-unicode"))
            if (int(counts["n"]), int(counts["total"])) != control[:2]:
                raise ValueError(f"{mode}: loaded row count or exact UserID sum differs from the fixture")
            means = []
            for i in range(repeats):
                raw = run("sql", "-f", "query.yql", "--format", "json-unicode")
                (out / f"run-{i + 1}.json").write_bytes(raw)
                mean, = json.loads(raw).values()
                means.append(float(mean).hex())
            plan = run("sql", "-f", "query.yql", "--explain-analyze", "--format", "json-unicode")
            (out / "plan.json").write_bytes(plan)
            if "Plan" not in json.loads(plan):
                raise ValueError(f"{mode}: missing runtime plan")
        finally:
            server.terminate()
            try:
                server.wait(timeout=10)
            except subprocess.TimeoutExpired:
                server.kill()
                server.wait()
    result = {"mode": mode, "rows": control[0], "expected_sum": control[1], "sha256": control[2], "means_hex": means}
    (out / "run.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="directory for fresh new and legacy runs")
    parser.add_argument("--repeats", type=int, default=10)
    args = parser.parse_args()
    if args.repeats <= 0:
        parser.error("--repeats must be positive")
    schema, query, fields, fixture = clickbench_q4_setup()
    names = [name for name, _ in fields]
    control = fixture_control(fixture, names)
    for mode in ("new", "legacy"):
        print(json.dumps(replay(args.work.resolve(), mode, args.repeats, schema, query, fixture, names, control)), flush=True)
