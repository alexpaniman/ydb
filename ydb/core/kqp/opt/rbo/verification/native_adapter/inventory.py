"""Measure typed expression shapes and their operator sites in native capture pairs."""

import argparse
from collections import Counter, defaultdict
from enum import Enum, auto
import hashlib
import json
from pathlib import Path
import re

from .archive import (
    AdapterError, MAX_REFERENCES, NativeArchive, archive_digest, array, load_archive, load_json_artifact,
    require, string, uint,
)
from .lower import Lowerer


def expression_roots(op):
    fields = op["fields"]
    for entry in op["expressions"]:
        # Root.source_root and Read.table embed the original translation and table
        # declaration. They would reintroduce deleted calls after every rewrite.
        if entry["role"] not in {"source_root", "table"}:
            yield entry["role"], entry["root"]
    for column in fields.get("definitions", ()):
        yield "definition", column["expression"]
    for predicate in fields.get("predicates", ()):
        yield "join_filter", predicate
    if fields.get("prefix"):
        yield "prefix_points", fields["prefix"]["points"]
    source = fields.get("source_read") or {}
    yield "source_predicate", source.get("predicate")
    for prefix in (*fields.get("range_point_prefixes", ()), *source.get("point_prefixes", ())):
        yield "point_prefix", prefix["points"]


def _type(node):
    return node["type"]["text"] if node["type"] is not None else None


def collect(archive, dispatch):
    """Count distinct DAG nodes per expression attachment, never estimated executions."""
    nodes = archive.expressions
    shapes = {}
    calls = {}
    conditional = {}
    handling = defaultdict(set)
    parents = defaultdict(list)
    for op in archive.operators.values():
        for child in NativeArchive._edges(op):
            parents[child].append(op["kind"])

    def walk(key, scope):
        node = nodes[key]
        children = node["children"]
        if node["kind"] == "Lambda" and children and nodes[children[0]]["kind"] == "Arguments":
            scope = (*scope, *nodes[children[0]]["children"])
        address = (key, scope)
        if address in shapes:
            return address
        require(len(shapes) < MAX_REFERENCES, "inventory expression budget exceeded")
        nested = [walk(child, scope) for child in children]
        content = node["content_hex"]
        if node["kind"] == "Argument" and key in scope:
            content = ("bound", scope[::-1].index(key))
        identity = [node["kind"], content, _type(node), node["flags"], node["has_side_effects"],
                    node["position_aware"], node["cse_safe"], node["unordered_children"],
                    [shapes[child][0] for child in nested]]
        digest = hashlib.sha256(json.dumps(identity, separators=(",", ":")).encode()).hexdigest()
        shapes[address] = digest, nested
        if node["kind"] == "Callable":
            name = bytes.fromhex(node["content_hex"]).decode("utf-8", "backslashreplace")
            if name in {"If", "IfPresent", "Map", "FlatMap", "Coalesce", "And", "Or"}:
                conditional[digest] = name
            signature = [name, [_type(nodes[child]) for child in children], _type(node)]
            if name == "Apply" and children:
                fn = nodes[children[0]]
                if fn["kind"] == "Callable" and bytes.fromhex(fn["content_hex"]) == b"Udf" and fn["children"]:
                    udf_name = nodes[fn["children"][0]]
                    if udf_name["kind"] == "Atom":
                        signature[0] = "Apply:" + bytes.fromhex(udf_name["content_hex"]).decode("utf-8", "backslashreplace")
            calls[digest] = signature
            handling[digest].update(dispatch.get(key, ("not_dispatched",)))
        return address

    sites = defaultdict(Counter)
    visits = 0
    for op in archive.operators.values():
        for role, root in expression_roots(op):
            if root is None:
                continue
            site = (op["kind"], role, tuple(sorted(parents[op["id"]])),
                    tuple(archive.operators[c]["kind"] for c in NativeArchive._edges(op)))
            stack = [(walk(root, ()), ())]
            seen = set()
            while stack:
                address, guards = stack.pop()
                if (address, guards) in seen:
                    continue
                seen.add((address, guards))
                visits += 1
                require(visits <= MAX_REFERENCES, "inventory site budget exceeded")
                digest, children = shapes[address]
                if digest in calls:
                    sites[digest][(*site, guards)] += 1
                for index, child in enumerate(children):
                    context = guards
                    if digest in conditional and index:
                        # Keep a call inside a conditional arm distinct from the
                        # same syntax evaluated before that arm is selected.
                        context = (*guards, (conditional[digest], index, shapes[children[0]][0]))
                    stack.append((child, context))
    return calls, sites, handling


def compare(before, after, before_dispatch=None, after_dispatch=None):
    left_names, left, left_handling = collect(before, before_dispatch or {})
    right_names, right, right_handling = collect(after, after_dispatch or {})
    names = left_names | right_names
    rows = []
    for digest in sorted(left.keys() | right.keys()):
        a, b = left[digest], right[digest]
        n, m = a.total(), b.total()
        if not n:
            change = "introduced"
        elif not m:
            change = "removed"
        elif n != m:
            change = "more_sites" if m > n else "fewer_sites"
        elif a != b:
            change = "site_changed"
        else:
            change = "retained"
        name, args, result = names[digest]

        def locations(counter):
            return [{"operator": op, "role": role, "parents": parents, "children": children,
                     "conditional_arms": guards, "count": count}
                    for (op, role, parents, children, guards), count in sorted(counter.items())]
        rows.append({"call": name, "args": args, "result": result, "shape": digest, "change": change,
                     "before": locations(a), "after": locations(b),
                     "before_handling": sorted(left_handling[digest]), "after_handling": sorted(right_handling[digest])})
    return rows


def _archive(directory, boundary, *, digest_only=False):
    name = boundary.get("native_structure", "")
    require(isinstance(name, str) and re.fullmatch(r"native-structure-[0-9]+\.json", name)
            and boundary.get("native_structure_error") == "", "missing native structure")
    if digest_only:
        return None, archive_digest(directory / name)
    return load_archive(directory / name, with_digest=True)


def _root_input(directory, root, metadata):
    """Read the selected root after its siblings finished, before its first event."""
    name = f"native-root-input-{root}.json"
    require(isinstance(metadata, dict) and metadata.keys() == {"file", "sha256"} and metadata["file"] == name,
            "missing or invalid native root input")
    path = directory / name
    archive, digest = load_archive(path, with_digest=True)
    require(metadata["sha256"] == digest, "native root input digest mismatch")
    require(not archive.raw["stage_graph_present"], "root input already has physical stages")
    return path, archive, digest


def _events(path, boundary):
    result = boundary.get("events")
    legacy = path.with_name("capture.json")
    if result is None and legacy.is_file() and boundary["boundary"] == "Prefix":
        previous, _ = load_json_artifact(legacy)
        require(isinstance(previous, dict), "expected legacy capture report")
        result = previous.get("events")
    if result is not None:
        require(isinstance(result, list) and len(result) == uint(boundary["transformation_count"])
                and all(uint(event["ordinal"]) == i and string(event["name"]) and string(event["stage"])
                        and event["kind"] in {"RULE_APPLICATION", "ATOMIC_STAGE_COMMIT"}
                        for i, event in enumerate(result, 1)), "inconsistent transformation history")
    return result


def _selected_root(record, path):
    root = uint(record["requested_root"])
    ordinal = uint(record["requested_ordinal"])
    boundaries = array(record["boundaries"])
    require(boundaries and ordinal and not ({"requested_stage", "requested_boundary"} & record.keys()),
            "expected a selected-root ordinal capture")
    count = uint(boundaries[0]["root_count"])
    require(root < count and len(boundaries) > count + root, "missing selected root")
    selected = boundaries[count + root]
    stopped = selected["boundary"] == "Prefix"
    require(len(boundaries) == count + (root + 1 if stopped else count)
            and (not stopped or record.get("preparation_succeeded") is False), "incomplete selected-root capture")
    names = set()
    result_slots = []
    for i, item in enumerate(boundaries):
        initial = i < count
        slot = i if initial else i - count
        origin = boundaries[slot]
        role = "Initial" if initial else "Prefix" if stopped and slot == root else "Final"
        if "native_root_input" in item:
            require(role == "Prefix" and root > 0 and ordinal == 1, "unexpected native root input")
        require(item["boundary"] == role and uint(item["root_count"]) == count and uint(item["root_ordinal"]) == slot
                and item["result_ordinal"] == origin["result_ordinal"] and item["result_count"] == origin["result_count"]
                and not item.get("completed_stage"), "inconsistent selected-root boundary")
        if initial:
            result_slots.append((uint(item["result_count"]), item["result_ordinal"]))
        name = item.get("native_structure")
        require(isinstance(name, str) and re.fullmatch(r"native-structure-[0-9]+\.json", name)
                and name not in names and item.get("native_structure_error") == "", "missing or repeated native structure")
        names.add(name)
        history = _events(path, item)
        require(history is not None, "missing selected-root transformation history")
        if initial or slot != root:
            require(not history, "unexpected unselected transformation history")
        else:
            require(len(history) == ordinal if stopped else len(history) < ordinal,
                    "selected root history does not match the requested ordinal")
    if any(size or index is not None for size, index in result_slots):
        require(all(size == count for size, _ in result_slots)
                and {uint(index) for _, index in result_slots} == set(range(count)), "invalid root/result mapping")
    return {root: {"initial": boundaries[root], "candidate": selected}}


def _by_root(record, path):
    if "requested_root" in record:
        return _selected_root(record, path)
    slots = defaultdict(dict)
    for boundary in record["boundaries"]:
        require("native_root_input" not in boundary, "native root input requires a selected root")
        slot = slots[boundary["root_ordinal"]]
        side = "initial" if boundary["boundary"] == "Initial" else "candidate"
        require(boundary["boundary"] in {"Initial", "Prefix", "Final"} and side not in slot,
                "unexpected or repeated capture boundary")
        slot[side] = boundary
    require(slots and set(slots) == set(range(len(slots)))
            and all(s.keys() == {"initial", "candidate"} for s in slots.values()), "incomplete capture")
    for root, sides in slots.items():
        a, b = sides["initial"], sides["candidate"]
        require(a["root_count"] == b["root_count"] == len(slots) and a["result_ordinal"] == b["result_ordinal"]
                and a["result_count"] == b["result_count"], f"inconsistent root {root}")
    return slots


class _ObservedLowerer(Lowerer):
    def __init__(self, archive, assumed_udfs):
        super().__init__(archive, endpoint=archive.raw["stage_graph_present"], assumed_udfs=assumed_udfs)
        self.dispatch = defaultdict(set)

    def scalar(self, node_id, *args, **kwargs):
        try:
            result = super().scalar(node_id, *args, **kwargs)
        except (ValueError, KeyError, TypeError, RecursionError) as error:
            if not hasattr(error, "inventory_node"):
                error.inventory_node = node_id
            self.dispatch[node_id].add("rejected" if error.inventory_node == node_id else "blocked_by_operand")
            raise
        self.dispatch[node_id].add("opaque" if result.expression["kind"] == "opaque" else "interpreted")
        return result


def _lower(archive, assumed_udfs=None):
    lowerer = _ObservedLowerer(archive, assumed_udfs)
    try:
        lowerer.run(parsed=True)
        status = {"status": "lowered"}
    except (ValueError, KeyError, TypeError, RecursionError) as error:
        status = {"status": "unsupported", "reason": str(error)}
    return status, lowerer.dispatch


def _single_root_prefix(path, boundaries):
    require(len(boundaries) == 2, "expected a single root or a selected root")
    initial, prefix = boundaries
    require(initial["boundary"] == "Initial" and prefix["boundary"] == "Prefix"
            and initial["native_structure"] != prefix["native_structure"]
            and not _events(path, initial) and not any(b.get("completed_stage") for b in boundaries),
            "expected distinct Initial and Prefix archives")
    for boundary in boundaries:
        require(uint(boundary["root_ordinal"]) == 0 and uint(boundary["root_count"]) == 1,
                "invalid single-root capture")
        size = uint(boundary["result_count"])
        slot = boundary["result_ordinal"]
        require((size == 0 and slot is None) or (size == 1 and uint(slot) == 0), "invalid root/result mapping")


def _attempt(path, *, adjacent):
    record, _ = load_json_artifact(path)
    require(isinstance(record, dict), "expected capture report")
    boundaries = array(record["boundaries"])
    require(all(isinstance(b, dict) for b in boundaries), "expected boundary objects")
    if adjacent:
        require(string(record["query_path"]) and uint(record["requested_ordinal"]) > 0
                and not ({"requested_stage", "requested_boundary"} & record.keys())
                and record.get("preparation_succeeded", False) is False,
                "expected an ordinal capture")
        if "requested_root" not in record:
            _single_root_prefix(path, boundaries)
    return record


class _Purpose(Enum):
    INSPECT = auto()
    IMPORT = auto()
    VERIFY = auto()


def inventory(path, previous=None, *, files_only=False):
    return _inventory(path, previous, _Purpose.IMPORT if files_only else _Purpose.INSPECT)


def _inventory(path, previous, purpose):
    # Import and inspection validate the archives here. The direct command
    # instead decodes the three selected plans in load_for_verification,
    # which requires the digests collected here. Siblings never reach that
    # loader, so validate one copy of each identical sibling here.
    files_only = purpose is not _Purpose.INSPECT
    defer_decode = purpose is _Purpose.VERIFY
    record = _attempt(path, adjacent=files_only)
    slots = _by_root(record, path)
    if files_only and not previous:
        require(record["requested_ordinal"] == 1, "events after the first require --previous")
    if previous:
        older = _attempt(previous, adjacent=files_only)
        require(all(older.get(k) == record.get(k) for k in (
            "query_path", "query_mode", "language_version", "benchmark_column_store", "requested_root")), "prefix inputs differ")
        prior = _by_root(older, previous)
        require(prior.keys() == slots.keys(), "prefix roots differ")
        if "requested_root" in record:
            # Earlier roots run to completion and can mutate shared nodes. Require
            # the same compilation context before attributing one event on this root.
            root = record["requested_root"]
            require(len(record["boundaries"]) == len(older["boundaries"]), "prefix root bundles differ")
            for a, b in zip(record["boundaries"], older["boundaries"]):
                require(all(a[k] == b[k] for k in ("boundary", "root_count", "root_ordinal", "result_ordinal", "result_count")),
                        "prefix root bundles differ")
                if a["root_ordinal"] != root:
                    require(_archive(path.parent, a)[1] == _archive(previous.parent, b, digest_only=True)[1],
                            "prefix sibling captures differ")
    pairs = []
    for root, slot in sorted(slots.items()):
        initial, initial_hash = _archive(path.parent, slot["initial"], digest_only=defer_decode)
        boundary = slot["candidate"]
        right, right_hash = _archive(path.parent, boundary, digest_only=defer_decode)
        history = _events(path, boundary)
        observation = path.parent / slot["initial"]["native_structure"]
        before = observation
        left, left_hash = initial, initial_hash
        event = None
        if previous:
            prev = prior[root]["candidate"]
            require(boundary["boundary"] == prev["boundary"] == "Prefix" and record.get("requested_ordinal")
                    == boundary["transformation_count"] == older.get("requested_ordinal", -2) + 1
                    and prior[root]["initial"]["result_ordinal"] == slot["initial"]["result_ordinal"]
                    and _archive(previous.parent, prior[root]["initial"], digest_only=True)[1] == initial_hash,
                    "prefixes need adjacent ordinals and identical Initial roots")
            prior_history = _events(previous, prev)
            require(history and prior_history is not None and history[:-1] == prior_history,
                    "prefix histories missing or divergent")
            left, left_hash = _archive(previous.parent, prev, digest_only=defer_decode)
            before = previous.parent / prev["native_structure"]
            event = history[-1]
        elif boundary["boundary"] == "Prefix" and record.get("requested_ordinal") == 1 and history:
            if root == 0:
                event = history[0]
            elif "native_root_input" in boundary:
                before, left, left_hash = _root_input(path.parent, root, boundary["native_root_input"])
                event = history[0]
            elif files_only:
                # Legacy captures still permit a cumulative Initial-to-Prefix
                # comparison, but cannot attribute the change to this event.
                raise AdapterError("later root lacks a before-plan for its first event")
        if files_only:
            require(event and len(history) == record["requested_ordinal"], "missing adjacent event")
            pairs.append({"root": root, "result": boundary["result_ordinal"], "event": event,
                          "paths": {"observation": observation, "after": path.parent / boundary["native_structure"],
                                    "before": before},
                          "hashes": {"before": left_hash, "after": right_hash, "observation": initial_hash}})
            continue
        left_status, left_dispatch = _lower(left)
        right_status, right_dispatch = _lower(right)
        pairs.append({"root": root, "result": boundary["result_ordinal"], "event": event,
                      "before_sha256": left_hash, "after_sha256": right_hash,
                      "before_lowering": left_status, "after_lowering": right_status,
                      "expressions": compare(left, right, left_dispatch, right_dispatch)})
    return {"query": record["query_path"], "pairs": pairs}


def resolve_rewrite(prefix, previous):
    """Resolve one event using exactly the same adjacency checks as the corpus importer."""
    def report(path):
        return path / "attempt.json" if path.is_dir() else path

    capture = _inventory(report(prefix), report(previous) if previous else None, _Purpose.VERIFY)
    require(len(capture["pairs"]) == 1, "expected one selected root")
    pair, = capture["pairs"]
    expected = {}
    for role, path in pair["paths"].items():
        digest = pair["hashes"][role]
        require(expected.setdefault(path, digest) == digest, "inconsistent archive identity")
    metadata = {"query": Path(capture["query"]).name, "root_ordinal": pair["root"],
                "result_ordinal": pair["result"], "event": pair["event"]}
    return pair["paths"], expected, metadata


def main(arguments):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="attempt.json or a capture directory")
    parser.add_argument("--previous", type=Path, help="matching capture at the preceding event ordinal")
    opts = parser.parse_args(arguments)
    directory = opts.input.is_dir()
    if directory:
        paths = {path for path in opts.input.rglob("attempt.json")}
        paths.update(marker.with_name("attempt.json") for marker in opts.input.rglob("started.json"))
        paths = sorted(paths)
    else:
        paths = [opts.input]
    if not paths:
        parser.error("no capture attempts")
    failed = False
    for path in paths:
        previous = opts.previous
        if previous and directory:
            previous = previous / path.relative_to(opts.input)
        try:
            row = inventory(path, previous)
        except (ValueError, OSError, TypeError, KeyError, RecursionError) as error:
            row = {"error": str(error)}
            failed = True
        print(json.dumps({"attempt": str(path), **row}, ensure_ascii=True))
    return int(failed)
