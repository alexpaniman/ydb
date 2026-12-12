"""Portable adjacent rule comparisons, indexed by audited event and operator."""

from collections import Counter, defaultdict
from pathlib import Path
import os
import shutil
import tempfile

from .corpus import (OfflineError, atomic_json, digest, insert_case, load_corpus, read_json,
                     relative_file, writable_manifest)
from .runner import _load_run


# Match the boundary used by the logical benchmark suite in
# kqp_rbo_transformer.cpp. Stages that applied no rule emit no event.
POST_LOGICAL = frozenset({
    "Physical rewrites I", "Index selection rules", "Prepare for CBO", "Invoke CBO",
    "Clean up after CBO", "Prune after CBO", "Inline after CBO", "Inline join filters after CBO",
    "Pruning II", "Inline after join filters", "Physical rewrites II", "Expand view index reads",
})


def _attempt(path, query):
    sha = digest(path)
    record = read_json(path)
    if digest(path) != sha or Path(record["query_path"]).name != query:
        raise OfflineError("attempt changed or does not identify this query")
    return record, sha


def _history(path, query):
    from native_adapter.inventory import _by_root

    record, sha = _attempt(path, query)
    slots = _by_root(record, path)
    return record, sha, slots


def _events_for_root(path, slot):
    from native_adapter.inventory import _events

    boundary = slot["candidate"]
    events = _events(path, boundary)
    if boundary["boundary"] != "Final" or not events:
        raise OfflineError("expected complete Final transformation history")
    initial = relative_file(path.parent, slot["initial"]["native_structure"])
    result = []
    for event in events:
        if event["stage"] == "Assign physical stages":
            break
        result.append(event)
    return boundary["result_ordinal"], digest(initial), result


def _collect(root, manifest, captures, queries, suite, provenance):
    from native_adapter.inventory import inventory

    failures = {}
    counts = Counter()
    files = sorted(p for p in queries.iterdir() if p.suffix in {".sql", ".yql"})
    if not files:
        raise OfflineError("no SQL inputs")
    campaign = None
    if (captures / "campaign.json").exists():
        campaign = read_json(captures / "campaign.json")
        if campaign["query_sha256"] != {p.name: digest(relative_file(queries, p.name)) for p in files}:
            raise OfflineError("SQL files differ from capture campaign")
        if provenance.get("capture_binary_sha256", campaign["capture_binary_sha256"]) != campaign["capture_binary_sha256"]:
            raise OfflineError("exporter hash differs from capture campaign")
        schema = relative_file(queries.parent, "schema.sql")
        if digest(schema) != campaign["schema_sha256"]:
            raise OfflineError("schema differs from capture campaign")
        provenance = {**provenance, "schema_sha256": campaign["schema_sha256"],
                      "capture_binary_sha256": campaign["capture_binary_sha256"]}
    invalid = (OSError, ValueError, TypeError, KeyError, IndexError, OfflineError)

    def collect_root(slot, multiple, result, initial, events):
        prefix = f"root-{slot:02d}/" if multiple else ""
        if not events:
            failures[f"{name}.r{slot}"] = "no events before physical stage assignment"

        def step(n):
            return relative_file(captures, f"{prefix}step-{n:02d}/{name}/attempt.json")

        physical = False
        for event in events:
            ordinal = event["ordinal"]
            physical |= event["stage"] in POST_LOGICAL
            case_id = f"{suite}.{name}.r{slot}.e{ordinal:03d}"
            try:
                if slot and ordinal == 1:
                    # An earlier root may have rewritten shared expressions
                    # after Initial. There is no captured ordinal zero here.
                    raise OfflineError("later root lacks a before-plan for its first event")
                current = step(ordinal)
                previous = step(ordinal - 1) if ordinal > 1 else None
                record, current_sha = _attempt(current, name)
                settings = ("language_version", "query_mode", "benchmark_column_store")
                if any(record.get(k) != history.get(k) for k in settings) or record["requested_ordinal"] != ordinal:
                    raise OfflineError("prefix settings differ from history")
                if record.get("requested_root") != (slot if multiple else None):
                    raise OfflineError("prefix does not select the expected root")
                attachments = {"query.sql": sql, "history.json": history_path, "attempt.json": current}
                hashes = {"query.sql": digest(sql), "history.json": sha, "attempt.json": current_sha}
                if campaign:
                    attachments["schema.sql"] = schema
                    hashes.update({"query.sql": campaign["query_sha256"][name], "schema.sql": campaign["schema_sha256"]})
                if previous:
                    attachments["previous.json"] = previous
                    hashes["previous.json"] = digest(previous)
                pair, = inventory(current, previous, files_only=True)["pairs"]
                boundary, = (b for b in record["boundaries"] if b["boundary"] == "Prefix")
                if (boundary["events"] != events[:ordinal] or pair["event"] != event or pair["root"] != slot
                        or pair["result"] != result or pair["hashes"]["observation"] != initial):
                    raise OfflineError("prefix diverges from original history, result or Initial plan")
            except invalid as error:
                failures[case_id] = str(error)
                continue
            origin = {**provenance, "query": name, "event": event, "root_ordinal": slot,
                      "result_ordinal": result, "phase": "post_logical" if physical else "logical"}
            case = insert_case(root, manifest, case_id, origin, scope="native-pair", **pair["paths"],
                               attachments=attachments, attachment_hashes=hashes, staged=True)
            if {k: v["sha256"] for k, v in case["inputs"].items()} != pair["hashes"]:
                raise OfflineError(f"capture bytes changed during import: {case_id}")
            counts[event["name"]] += 1

    for query in files:
        name = query.name
        try:
            sql = relative_file(queries, name)
            history_path = relative_file(captures, f"history/{name}/attempt.json")
            history, sha, slots = _history(history_path, name)
            if campaign and history["query_mode"] != campaign["query_mode"]:
                raise OfflineError("history mode differs from capture campaign")
        except invalid as error:
            failures[name] = str(error)
            continue
        for slot, sides in slots.items():
            try:
                root_info = _events_for_root(history_path, sides)
            except invalid as error:
                failures[f"{name}.r{slot}"] = str(error)
                continue
            collect_root(slot, len(slots) > 1, *root_info)
    return {"queries": len(files), "imported": counts.total(), "events": dict(counts), "capture_gaps": failures}


def import_rules(root, captures, queries, suite, provenance):
    """Import an entire tree once, without rewriting the manifest for every event."""
    if root.exists() or root.is_symlink():
        raise OfflineError("use a new corpus directory")
    root.parent.mkdir(parents=True, exist_ok=True)
    temp = Path(tempfile.mkdtemp(dir=root.parent, prefix=".rules-"))
    try:
        with writable_manifest(temp, provenance) as manifest:
            summary = _collect(temp, manifest, captures, queries, suite, provenance)
            if not summary["imported"]:
                raise OfflineError(f"no importable comparisons: {summary['capture_gaps']}")
            manifest["cases"].sort(key=lambda case: case["id"])
            atomic_json(temp / "corpus.json", manifest)
            atomic_json(temp / "import.json", summary)
            load_corpus(temp)
        os.rename(temp, root)
        return summary
    finally:
        if temp.exists():
            shutil.rmtree(temp)


def _changed(case):
    inputs = case["inputs"]
    return inputs["before"]["sha256"] != inputs["after"]["sha256"]


def select(corpus, *, rule=None, stage=None, changed_only=False):
    matches = []
    for case in load_corpus(corpus)["cases"]:
        event = case["provenance"].get("event")
        if not event or (rule and event["name"] != rule) or (stage and event["stage"] != stage):
            continue
        if changed_only and not _changed(case):
            continue
        matches.append(case["id"])
    if not matches:
        raise OfflineError("no matching rule comparisons")
    return matches


def _rejections(root, case, assumptions):
    from native_adapter.archive import load_archive
    from native_adapter.inventory import _lower, collect

    # Count one rejected signature per comparison. A failing operand does
    # not turn every enclosing expression into a new unsupported function.
    calls = set()
    for role in ("before", "after"):
        archive = load_archive(relative_file(root, case["inputs"][role]["path"]))
        status, dispatch = _lower(archive, assumptions)
        if status["status"] == "unsupported":
            names, _, handling = collect(archive, dispatch)
            for key, outcomes in handling.items():
                if "rejected" in outcomes:
                    name, args, result = names[key]
                    calls.add(f"{name}({', '.join(a or '?' for a in args)}) -> {result or '?'}")
    return calls


def report(root, runs):
    """Combine non-overlapping shards only under identical verification settings."""
    cases = {case["id"]: case for case in load_corpus(root)["cases"]}
    by_rule = defaultdict(Counter)
    phases, changed_phases = defaultdict(Counter), defaultdict(Counter)
    logical_kinds, changed_logical_kinds = defaultdict(Counter), defaultdict(Counter)
    totals, changed, rejected, reasons = Counter(), Counter(), Counter(), Counter()
    seen, open_cases = set(), []
    identity = None
    for run in runs:
        config, receipts = _load_run(run)
        current = {k: v for k, v in config["comparison"].items() if k != "cases"}
        current.update({k: config[k]["sha256"] for k in ("verifier", "python", "solver")})
        if identity is not None and current != identity:
            raise OfflineError("cannot combine different verifier, solver or budget settings")
        identity = current
        assumptions = None
        if "assumed_total_udfs" in identity:
            from native_adapter.contracts import load_assumptions
            assumptions, contract = load_assumptions(relative_file(run, "udfs.json"))
            if contract != identity["assumed_total_udfs"]:
                raise OfflineError("run UDF assumptions changed")
        for key, receipt in receipts.items():
            case = cases.get(key)
            if case is None or receipt["case_sha256"] != case["sha256"] or key in seen:
                raise OfflineError(f"unexpected, changed or repeated case: {key}")
            seen.add(key)
            info = case["provenance"]
            event = info["event"]
            v = receipt["verdict"]
            status = v["status"]
            totals[status] += 1
            by_rule[event["name"]][status] += 1
            phases[info["phase"]][status] += 1
            if info["phase"] == "logical":
                logical_kinds[event["kind"]][status] += 1
            if _changed(case):
                changed[status] += 1
                changed_phases[info["phase"]][status] += 1
                if info["phase"] == "logical":
                    changed_logical_kinds[event["kind"]][status] += 1
            if status != "VERIFIED_BOUNDED":
                reason = v.get("reason", status)
                for item in case["inputs"].values():
                    reason = reason.replace(str(root.resolve() / item["path"]) + ": ", "")
                reasons[reason] += 1
                if status == "UNSUPPORTED":
                    rejected.update(_rejections(root, case, assumptions))
                open_cases.append({"case": key, "status": status, "reason": reason, "event": event,
                                   "receipt": str(run / key / "receipt.json")})
    return {"settings": identity, "counts": totals, "changed": changed, "by_rule": by_rule, "by_phase": phases,
            "changed_by_phase": changed_phases, "logical_by_kind": logical_kinds,
            "changed_logical_by_kind": changed_logical_kinds, "not_run": len(cases) - len(seen),
            "rejected_signatures": rejected.most_common(),
            "reasons": reasons.most_common(), "non_proofs": open_cases}
