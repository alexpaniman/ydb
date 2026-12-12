"""Find changed optimizer histories and verify their logical plans and adjacent rewrites."""

import argparse
from pathlib import Path
import shutil
import tempfile

from native_adapter.inventory import _events
from offline.corpus import (OfflineError, atomic_json, digest, insert_case, load_corpus, read_json,
                            relative_file, writable_manifest)
from offline.rules import _attempt, import_rules
from offline.runner import Limits
from offline.stage import _pairs
from offline.sweep import sweep
from tools import capture_rules, capture_stage


def _snapshot(folder, inputs):
    record = read_json(folder / "campaign.json")
    if any(record[key] != value for key, value in capture_stage.identities(inputs).items()):
        raise OfflineError("SQL or schema differs from capture campaign")
    return record


def _roots(folder, campaign, name, trace=None):
    path = relative_file(folder, f"captures/{name}/attempt.json")
    record, sha = _attempt(path, name)
    expected = campaign["files"][name]
    if expected["attempt.json"] != sha or record["query_mode"] != campaign["query_mode"]:
        raise OfflineError("attempt bytes or query mode differ from campaign")
    pairs = _pairs(record, campaign["stage"])
    roots = []
    for i, (initial, final) in enumerate(pairs):
        boundary = record["boundaries"][len(pairs) + i]
        events = _events(path, boundary)
        if events is None or _events(path, record["boundaries"][i]) != []:
            raise OfflineError("missing stage history or unexpected Initial events")
        for plan in (initial, final):
            if digest(relative_file(path.parent, plan)) != expected[plan]:
                raise OfflineError("native plan differs from campaign")
        steps = None
        if trace is not None:
            steps = []
            previous = expected[initial]
            for event in events:
                case = trace.get((name, i, event["ordinal"]))
                if not case:
                    steps.append(None)
                    previous = None
                    continue
                info = case["provenance"]
                hashes = {k: v["sha256"] for k, v in case["inputs"].items()}
                if (info["event"] != event or info["result_ordinal"] != boundary["result_ordinal"]
                        or hashes["observation"] != expected[initial]
                        or (previous is not None and hashes["before"] != previous)):
                    raise OfflineError("adjacent history differs from stage capture")
                previous = hashes["after"]
                steps.append(previous)
            if previous is not None and previous != expected[final]:
                raise OfflineError("stage endpoint differs from last adjacent rewrite")
        identity = (expected[initial], boundary["result_count"], boundary["result_ordinal"],
                    record["language_version"], record["benchmark_column_store"])
        roots.append(dict(steps=steps, identity=identity,
                          initial=path.parent / initial, final=path.parent / final, sha=expected[final],
                          attempt=path, attempt_sha=sha, events=events))
    return roots


def _source(record):
    return {k: record[k] for k in ("source_revision", "capture_binary_sha256", "schema_sha256", "stage", "query_mode")}


def import_stages(inputs, candidate, base, output, *, traces=None):
    """Keep SQL, observation and both exporter identities with each comparison."""
    current = _snapshot(candidate, inputs)
    old = _snapshot(base, inputs) if base else None
    origin = dict(_source(current), description="Logical optimizer stage comparisons", export_kind="native")
    if old:
        if any(current[k] != old[k] for k in ("stage", "query_mode")):
            raise OfflineError("different stage or query mode")
        origin["base"] = _source(old)
    changes, gaps, unchanged = {}, {}, []
    queries = current["query_sha256"]
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists():
        raise OfflineError("use a new corpus directory")
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        root = Path(temp) / "corpus"
        with writable_manifest(root, origin) as manifest:
            for name in sorted(queries):
                try:
                    roots = _roots(candidate, current, name, traces["candidate"] if traces else None)
                except (OfflineError, ValueError, OSError, TypeError, KeyError) as error:
                    gaps[name] = f"candidate capture: {error}"
                    continue
                previous = []
                if old:
                    try:
                        previous = _roots(base, old, name, traces["base"] if traces else None)
                        if [r["identity"] for r in previous] != [r["identity"] for r in roots]:
                            gaps[name] = "different Initial, settings, or result mapping"
                            previous = []
                    except (OfflineError, ValueError, OSError, TypeError, KeyError) as error:
                        gaps[name] = f"base capture: {error}"
                if traces and any(None in r["steps"] for r in previous + roots):
                    gaps.setdefault(name, "incomplete adjacent trace (see the trace import reports)")
                if previous and name not in gaps and all(
                        (a["sha"], a["events"], a["steps"]) == (b["sha"], b["events"], b["steps"])
                        for a, b in zip(previous, roots)):
                    unchanged.append(name)
                    continue
                changes[name] = []
                for i, new in enumerate(roots):
                    paths = {"query.sql": inputs / "queries" / name, "schema.sql": inputs / "schema.sql",
                             "attempt.json": new["attempt"]}
                    hashes = {"query.sql": queries[name], "schema.sql": current["schema_sha256"],
                              "attempt.json": new["attempt_sha"]}
                    comparisons = {"stage": (new["initial"], new["identity"][0])}
                    if previous:
                        prior = previous[i]
                        paths["base.json"] = prior["attempt"]
                        hashes["base.json"] = prior["attempt_sha"]
                        comparisons["revision"] = (prior["final"], prior["sha"])
                    changes[name].append(dict(root=i, candidate=new["events"],
                                              base=previous[i]["events"] if previous else None,
                                              plan_changed=previous[i]["sha"] != new["sha"] if previous else None))
                    if traces:
                        changes[name][-1].update(candidate_steps=new["steps"],
                                                 base_steps=previous[i]["steps"] if previous else None)
                    for kind, (before, sha) in comparisons.items():
                        key = f"{kind}.{name}.r{i}"
                        event = dict(name=kind, kind="STAGE_COMPARISON", stage=current["stage"])
                        provenance = dict(origin, event=event, query=name, root_ordinal=i, phase="logical",
                                          result_ordinal=new["identity"][2])
                        case = insert_case(root, manifest, key, provenance, scope="native-pair", before=before,
                                           after=new["final"], observation=new["initial"], attachments=paths,
                                           attachment_hashes=hashes, staged=True)
                        actual = {k: v["sha256"] for k, v in case["inputs"].items()}
                        if actual != dict(before=sha, after=new["sha"], observation=new["identity"][0]):
                            raise OfflineError("plan changed during import")
            manifest["cases"].sort(key=lambda case: case["id"])
            failures = {role: [r for r in campaign.get("runs", []) if r["exit_code"]]
                        for role, campaign in (("base", old), ("candidate", current)) if campaign}
            summary = dict(queries=len(queries), imported=len(manifest["cases"]), capture_gaps=gaps,
                           exporter_failures={k: v for k, v in failures.items() if v},
                           checked_intermediate_plans=bool(traces),
                           unchanged=unchanged, selected=changes, provenance=origin)
            atomic_json(root / "corpus.json", manifest)
            atomic_json(root / "import.json", summary)
            load_corpus(root)
        root.rename(output)
    return summary


def trace_index(inputs, archive, events, corpus, role):
    """Audit the bytes of every prefix, including changes undone before the stage ends."""
    snapshot = _snapshot(archive, inputs)
    provenance = read_json(events / "provenance.json")
    if (any(provenance[k] != snapshot[k] for k in ("source_revision", "capture_binary_sha256"))
            or read_json(events / "campaign.json")["query_mode"] != snapshot["query_mode"]):
        raise OfflineError("adjacent and stage exporter identities or modes differ")
    import_rules(corpus, events, inputs / "queries", role, provenance)
    result = {}
    for case in load_corpus(corpus)["cases"]:
        origin = case["provenance"]
        result[origin["query"], origin["root_ordinal"], origin["event"]["ordinal"]] = case
    return result


def select_trace(output, selection, trace):
    source, corpus = output / "candidate-trace", output / "rules"
    manifest = load_corpus(source)
    cases = [trace[name, root["root"], event["ordinal"]]
             for name, roots in selection["selected"].items() for root in roots for event in root["candidate"]
             if (name, root["root"], event["ordinal"]) in trace]
    if not cases:
        return None
    for case in cases:
        path = Path("cases") / case["id"]
        shutil.copytree(source / path, corpus / path)
    atomic_json(corpus / "corpus.json", {**manifest, "cases": cases})
    atomic_json(corpus / "import.json", dict(queries=len(selection["selected"]), imported=len(cases), capture_gaps={}))
    return corpus


def adjacent(inputs, binary, output, selection):
    """Recapture only affected SQL. Check that the selected stage was reproduced."""
    subset = output / "affected"
    (subset / "queries").mkdir(parents=True)
    shutil.copyfile(inputs / "schema.sql", subset / "schema.sql")
    for name in selection["selected"]:
        shutil.copyfile(inputs / "queries" / name, subset / "queries" / name)
    folder = output / "events"
    provenance = selection["provenance"]
    capture_rules.capture(binary, subset, folder, provenance["query_mode"], provenance["source_revision"])
    corpus = output / "rules"
    result = import_rules(corpus, folder, subset / "queries", "candidate", read_json(folder / "provenance.json"))
    # Require the entire logical trace and both endpoints to agree, including
    # SQL bytes. Repeated preparations can otherwise conceal unstable plans.
    by_id = {c["id"]: c for c in load_corpus(corpus)["cases"]}
    for case in load_corpus(output / "stages")["cases"]:
        if not case["id"].startswith("stage."):
            continue
        name, slot = (case["provenance"][k] for k in ("query", "root_ordinal"))
        events = selection["selected"][name][slot]["candidate"]
        previous = case["inputs"]["before"]["sha256"]
        for event in events:
            key = f"candidate.{name}.r{slot}.e{event['ordinal']:03d}"
            step = by_id.get(key)
            if (not step or step["provenance"]["event"] != event
                    or step["inputs"]["before"]["sha256"] != previous
                    or any(case["attachments"][k]["sha256"] != step["attachments"][k]["sha256"]
                           for k in ("query.sql", "schema.sql"))):
                result["capture_gaps"][key] = "adjacent history differs from stage capture"
                break
            previous = step["inputs"]["after"]["sha256"]
        else:
            if previous != case["inputs"]["after"]["sha256"]:
                result["capture_gaps"][case["id"]] = "stage endpoint differs from last adjacent rewrite"
    atomic_json(corpus / "import.json", result)
    return corpus


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True, help="directory with schema.sql and queries/")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--stage", default=capture_stage.DEFAULT_STAGE)
    parser.add_argument("--mode", choices=("generic", "generic-spilling", "data"), default="generic")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--capture-workers", type=int, default=1)
    parser.add_argument("--rows", type=int, default=2)
    parser.add_argument("--all-events", action="store_true", help="compare every intermediate plan on both revisions")
    parser.add_argument("--solver", type=Path, required=True)
    for role in ("base", "candidate"):
        group = parser.add_mutually_exclusive_group(required=role == "candidate")
        group.add_argument(f"--{role}-archive", type=Path, help="reuse a tools.capture_stage directory")
        group.add_argument(f"--{role}-exporter", type=Path, help="prebuilt native prefix exporter")
        parser.add_argument(f"--{role}-revision", help="full source commit used to build the exporter")
        parser.add_argument(f"--{role}-events", type=Path, help="reuse a tools.capture_rules directory with --all-events")
    opts = parser.parse_args()
    inputs, output = opts.input.resolve(), opts.output.resolve()
    output.mkdir(parents=True)

    def prepare(role):
        binary = getattr(opts, role + "_exporter")
        revision = getattr(opts, role + "_revision")
        if bool(binary) != bool(revision):
            parser.error(f"provide both --{role}-exporter and --{role}-revision")
        if not binary:
            return getattr(opts, role + "_archive")
        capture_stage.capture(binary.resolve(), inputs, output / role, revision, stage=opts.stage,
                              mode=opts.mode, workers=opts.capture_workers)
        return output / role

    base, candidate = prepare("base"), prepare("candidate")
    traces = {}
    if opts.all_events:
        if not base:
            parser.error("--all-events needs both revisions")
        for role, archive in (("base", base), ("candidate", candidate)):
            events = getattr(opts, role + "_events")
            if not events:
                binary = getattr(opts, role + "_exporter")
                if not binary:
                    parser.error(f"--all-events needs --{role}-events with a saved stage archive")
                events = output / f"{role}-events"
                capture_rules.capture(binary.resolve(), inputs, events, opts.mode, getattr(opts, role + "_revision"))
            traces[role] = trace_index(inputs, archive, events, output / f"{role}-trace", role)
    elif opts.candidate_events or opts.base_events:
        parser.error("use --all-events with saved event directories")
    selection = import_stages(inputs, candidate, base, output / "stages", traces=traces)
    corpora = [output / "stages"] if selection["imported"] else []
    if traces:
        selected = select_trace(output, selection, traces["candidate"])
        if selected:
            corpora.append(selected)
    elif base and opts.candidate_exporter and selection["selected"]:
        corpora.append(adjacent(inputs, opts.candidate_exporter.resolve(), output, selection))
    passed = not selection["capture_gaps"] and not selection["exporter_failures"]
    if corpora:
        result = sweep(corpora, output / "verified", opts.solver.resolve(), Limits(rows=opts.rows), opts.workers, 100)
        print(result["logical"])
        passed &= result["passed"]
    print(len(selection["selected"]), "selected,", len(selection["unchanged"]), "unchanged,",
          len(selection["capture_gaps"]), "stage gaps")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
