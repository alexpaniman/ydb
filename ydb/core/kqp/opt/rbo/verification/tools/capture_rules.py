"""Run an existing native exporter once per ordinal to prepare an offline rule corpus."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def capture(binary, inputs, output, mode, revision=None):
    if revision is not None and not re.fullmatch(r"[a-f0-9]{40}", revision):
        raise ValueError("use the full source revision of the exporter")
    schema, queries = inputs / "schema.sql", inputs / "queries"
    names = sorted(p.name for p in queries.iterdir() if p.suffix in (".sql", ".yql"))
    if not names:
        raise ValueError("no query files")

    def identities():
        return {name: sha(queries / name) for name in names} | {"schema.sql": sha(schema)}

    initial, exporter = identities(), sha(binary)
    output.mkdir(parents=True)
    records = {}

    def run(name, ordinal, *, source=queries, slot=None):
        selected = sorted(p.name for p in source.iterdir() if p.name in names)
        target = output / name
        command = [str(binary), "--schema", str(schema), "--query-dir", str(source),
                   "--query-mode", mode, "--native-structure",
                   "--rbo-transformation-prefix-ordinal", str(ordinal),
                   "--rbo-transformation-prefix-output", str(target)]
        if slot is not None:
            command += ["--rbo-transformation-prefix-root", str(slot)]
        with (output / (name + ".log")).open("wb") as stream:
            status = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT).returncode
        # The C++ semantic exporter may reject a supported native capture.
        # Missing attempts are recorded even if the command returned zero.
        missing = [q for q in selected if not (target / q / "attempt.json").is_file()]
        records[name] = {"exit_code": status, "missing": missing}
        if status < 0 or len(missing) == len(selected):
            raise RuntimeError(f"capture failed, see {output / (name + '.log')}")
        if identities() != initial or any(sha(source / q) != initial[q] for q in selected):
            raise RuntimeError("SQL inputs changed during capture")
        print(name, len(selected) - len(missing), "attempts", flush=True)

    run("history", 100000)
    schedules = {}
    for attempt in (output / "history").glob("*/attempt.json"):
        for boundary in json.loads(attempt.read_bytes())["boundaries"]:
            if boundary["boundary"] != "Final" or boundary["root_count"] < 1:
                continue
            slot = boundary["root_ordinal"] if boundary["root_count"] > 1 else None
            for event in boundary["events"]:
                if event["stage"] == "Assign physical stages":
                    break
                schedules.setdefault(slot, {})[attempt.parent.name] = event["ordinal"]
    if not schedules:
        raise RuntimeError("no transformation histories")
    for slot, selected in schedules.items():
        prefix = "" if slot is None else f"root-{slot:02d}/"
        # Keep the query path stable across adjacent preparations. Retire
        # only temporary copies once their last requested event was captured.
        source = output / prefix / "queries"
        source.mkdir(parents=True)
        for name in selected:
            shutil.copyfile(queries / name, source / name)
        for ordinal in range(1, max(selected.values()) + 1):
            run(f"{prefix}step-{ordinal:02d}", ordinal, source=source, slot=slot)
            for name, last in selected.items():
                if last == ordinal:
                    (source / name).unlink()
    if sha(binary) != exporter:
        raise RuntimeError("native exporter changed during capture")
    (output / "campaign.json").write_text(json.dumps({
        "capture_binary_sha256": exporter, "schema_sha256": initial.pop("schema.sql"),
        "query_sha256": initial, "query_mode": mode, "runs": records,
    }, indent=2, sort_keys=True) + "\n")
    provenance = {"description": f"Adjacent native optimizer events for {inputs.name}",
                  "export_kind": "unknown", "capture_binary_sha256": exporter}
    if revision:
        provenance.update(export_kind="native", source_revision=revision)
    (output / "provenance.json").write_text(json.dumps(provenance, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path, required=True, help="already built kqp_rbo_prefix_capture")
    parser.add_argument("--input", type=Path, required=True, help="directory containing schema.sql and queries/")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--source-revision", help="full source revision used to build the exporter")
    parser.add_argument("--mode", choices=("generic", "generic-spilling", "data"), default="generic")
    opts = parser.parse_args()
    capture(opts.capture.resolve(), opts.input.resolve(), opts.output.resolve(), opts.mode, opts.source_revision)
