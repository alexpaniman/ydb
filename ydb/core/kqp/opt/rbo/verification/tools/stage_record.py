"""Validate SQL, attempts and per-result histories from a named-stage capture."""

from native_adapter.inventory import _events
from offline.corpus import OfflineError, digest, read_json, relative_file
from offline.rules import _attempt
from offline.stage import _pairs
from tools import capture_stage


def snapshot(folder, inputs):
    record = read_json(folder / "campaign.json")
    if any(record[key] != value for key, value in capture_stage.identities(inputs).items()):
        raise OfflineError("SQL or schema differs from capture campaign")
    return record


def roots(folder, campaign, name, trace=None):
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


def source(record):
    return {k: record[k] for k in ("source_revision", "capture_binary_sha256", "schema_sha256", "stage", "query_mode")}
