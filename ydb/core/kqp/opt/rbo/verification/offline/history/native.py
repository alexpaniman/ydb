"""Run the historical SQL fixture through native lowering, on fresh copies.

Read only the two archives declared in a single-result attempt. Always
compare against its Initial. A modified archive gets no credit unless
its unmodified counterpart also passes as an equivalence control.
"""

from copy import deepcopy
from pathlib import Path

from native_adapter.archive import AdapterError, load_archive, load_json_artifact, require, uint
from native_adapter.inventory import _by_root
from native_adapter.lower import Lowerer
from rbo_verifier.bounds import bound_json

from ..corpus import OfflineError, digest, fingerprint, read_json, relative_file
from ..mutations import Mutation
from .native_cases import DATABASES, EXPERIMENTS, STAGES, inputs
from .outcome import check_history, comparison_outcome, with_control


def _load(root, stage, query, metadata):
    """Check attempt, query identity, stage and result slot before any mutation."""
    filename = query + ".sql"
    query_hash = digest(relative_file(root, f"queries/{filename}"))
    require(query_hash == metadata[filename]["sha256"], f"changed SQL for {query}")
    path = relative_file(root, f"{stage}/{filename}/attempt.json")
    record, attempt_hash = load_json_artifact(path)
    require(Path(record["query_path"]).name == filename and record["query_mode"] == "generic"
            and "requested_root" not in record, "unexpected query or preparation mode")
    if stage == "final":
        require(record.get("requested_boundary") == "Final" and record["preparation_succeeded"] is True,
                "expected a complete Final capture")
    else:
        require(record.get("requested_stage") == STAGES[stage], f"expected stage {STAGES[stage]}")
    slots = _by_root(record, path)
    require(set(slots) == {0}, "expected one result root")
    pair = slots[0]
    require(pair["candidate"]["boundary"] == ("Final" if stage == "final" else "Prefix"),
            "wrong kind of candidate boundary")
    if stage != "final":
        require(pair["candidate"].get("completed_stage") == STAGES[stage], "wrong completed stage")
    archives = []
    hashes = {"query": query_hash, "attempt": attempt_hash}
    for index, role in enumerate(("initial", "candidate")):
        boundary = pair[role]
        name = f"native-structure-{index}.json"
        require(uint(boundary["root_count"]) == uint(boundary["result_count"]) == 1
                and uint(boundary["root_ordinal"]) == uint(boundary["result_ordinal"]) == 0
                and boundary["native_structure"] == name and boundary["native_structure_error"] == "",
                "invalid native archive identity or result slot")
        archive, hashes[role] = load_archive(relative_file(path.parent, name), with_digest=True)
        archives.append(archive)
    return archives[0], archives[1], hashes


def _legacy_storage_capture(initial, candidate):
    """Only pre-layout archives can retain the historical exporter gap."""
    catalog = initial.raw["catalog"]
    reason = "StageGraph relies on an unsupported source co-partitioning assumption from shuffle elimination"
    return (candidate.raw.get("execution_error", "").endswith(reason)
            and "execution" not in candidate.raw and catalog == candidate.raw.get("catalog")
            and all("modulo_column_shards" not in t for t in catalog["tables"]))


def _outside(candidate):
    """Check that the old missing evidence is still refused on both paths."""
    reason = candidate.raw["execution_error"]
    for explicit in (False, True):
        try:
            Lowerer(candidate, endpoint=True, explicit_rows=explicit).run(parsed=True)
        except AdapterError as exc:
            if reason not in str(exc):
                raise
        else:
            raise OfflineError("the MODULO_N case is now admitted, review its semantics")
    return {"expected": "OUTSIDE", "outcome": "OUTSIDE", "reason": reason, "ok": True}


def _lower(archive, endpoint):
    """Run both admission paths. The two solvers below must see the same semantics."""
    plan = Lowerer(archive, endpoint=endpoint).run(parsed=True)
    explicit = Lowerer(archive, endpoint=endpoint, explicit_rows=True).run(parsed=True)
    require(plan == explicit, "explicit and normal native lowering disagree")
    return plan


def _run(test, stage, initial, candidate, solver, timeout_ms):
    endpoint = stage == "final"
    before = _lower(initial, endpoint)
    if test.name == "storage-shuffle" and _legacy_storage_capture(initial, candidate):
        return _outside(candidate)
    bound, data = inputs(test, before)

    def compare(after, changed_node, change, fixed=None):
        require((after.stage_graph is not None) == endpoint, "wrong execution scope")
        return check_history(before, Mutation(test.name, changed_node, change, after), bound, solver, timeout_ms, fixed)

    original = _lower(candidate, endpoint)
    extra = {}
    if test.edit:
        control = compare(original, original.plan.root, "unchanged native candidate")
        edited = deepcopy(candidate.raw)
        node = test.edit(edited)
        require(edited != candidate.raw, "native mutation did not change the archive")
        extra = {"control": control, "edited_sha256": fingerprint(edited)}
        after = _lower(edited, endpoint)
    else:
        node, after = original.plan.root, original
    result = compare(after, node, test.change, data)
    outcome = with_control(comparison_outcome(result, test.error_side), extra.get("control"))
    return {**result, **extra, **bound_json(bound), "outcome": outcome, "fixed_input": data, "ok": outcome == test.expected}


def native_runs(root, solver, selected, timeout_ms):
    names = {t.name for t in EXPERIMENTS}
    require(len(names) == len(EXPERIMENTS) and DATABASES.keys() == {t.name for t in EXPERIMENTS if t.expected == "DETECTED"},
            "inconsistent native experiments or replay databases")
    if selected and (missing := set(selected) - names):
        raise OfflineError("unknown native experiment " + ", ".join(sorted(missing)))
    metadata = read_json(relative_file(root, "inputs.json"))
    schema = digest(relative_file(root, "schema.sql"))
    initials, seen = {}, {}
    results = []
    for test in EXPERIMENTS:
        if selected and test.name not in selected:
            continue
        for stage in test.stages:
            initial, candidate, hashes = _load(root, stage, test.query, metadata)
            require(initials.setdefault(test.query, hashes["initial"]) == hashes["initial"],
                    f"Initial changed between stages of {test.query}")
            require(seen.setdefault((test.query, stage), hashes) == hashes,
                    f"capture changed between mutations of {test.query}")
            result = _run(test, stage, initial, candidate, solver, timeout_ms)
            results.append({"id": f"{test.name}/{stage}", "kind": test.name, "query": test.query,
                            "origin": "injected" if test.edit else "unmodified", "stage": STAGES[stage],
                            "expected": test.expected, "sha256": {**hashes, "schema": schema}, **result})
    return results
