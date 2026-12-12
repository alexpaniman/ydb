"""Capture all roots twice in a single preparation per SQL input."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess

from offline.corpus import atomic_json
from tools.capture_rules import sha


DEFAULT_STAGE = "Inline duplicated definitions"


def identities(inputs):
    queries = inputs / "queries"
    names = sorted(p.name for p in queries.iterdir() if p.suffix in (".sql", ".yql"))
    if not names:
        raise ValueError("no query files")
    return dict(schema_sha256=sha(inputs / "schema.sql"),
                query_sha256={name: sha(queries / name) for name in names})


def capture(binary, inputs, output, revision, *, stage=DEFAULT_STAGE, mode="generic", workers=1):
    if not re.fullmatch(r"[a-f0-9]{40}", revision) or workers < 1:
        raise ValueError("expected full exporter revision and positive worker count")
    source = identities(inputs)
    exporter = sha(binary)
    names = list(source["query_sha256"])
    workers = min(workers, len(names))
    output.mkdir(parents=True)
    (output / "captures").mkdir()

    def run(i):
        shard = output / f"part-{i:03d}"
        selected = names[i::workers]
        queries = shard / "queries"
        queries.mkdir(parents=True)
        for name in selected:
            shutil.copyfile(inputs / "queries" / name, queries / name)
        command = [str(binary), "--schema", str(inputs / "schema.sql"), "--query-dir", str(queries),
                   "--query-mode", mode, "--native-structure", "--rbo-stop-after-stage", stage,
                   "--rbo-transformation-prefix-output", str(shard / "stage")]
        with (shard / "capture.log").open("wb") as stream:
            status = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT).returncode
        files = {}
        for name in selected:
            if sha(queries / name) != source["query_sha256"][name]:
                raise RuntimeError(f"SQL changed during capture: {name}")
            folder = shard / "stage" / name
            if folder.is_dir():
                files[name] = {p.name: sha(p) for p in folder.glob("*.json")}
                folder.rename(output / "captures" / name)
        return {"exit_code": status, "missing": sorted(set(selected) - files.keys())}, files

    with ThreadPoolExecutor(max_workers=workers) as pool:
        runs, files = zip(*pool.map(run, range(workers)))
    if identities(inputs) != source or sha(binary) != exporter:
        raise RuntimeError("exporter or inputs changed during capture")
    manifest = dict(source, stage=stage, query_mode=mode, source_revision=revision, runs=runs,
                    capture_binary_sha256=exporter, files={q: f for part in files for q, f in part.items()})
    atomic_json(output / "campaign.json", manifest)
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--source-revision", required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--stage", default=DEFAULT_STAGE)
    parser.add_argument("--mode", choices=("generic", "generic-spilling", "data"), default="generic")
    opts = parser.parse_args()
    result = capture(opts.capture.resolve(), opts.input.resolve(), opts.output.resolve(), opts.source_revision,
                     workers=opts.workers, stage=opts.stage, mode=opts.mode)
    print(len(result["files"]), "captures for", len(result["query_sha256"]), "queries")
    if any(run["exit_code"] or run["missing"] for run in result["runs"]):
        raise SystemExit("inspect campaign.json and capture logs for exporter failures")
