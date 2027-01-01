"""Bind execution routes to the captured stage graph and checked producer columns."""

from collections import Counter
from dataclasses import dataclass

from . import lookup, relational
from .archive import array, boolean, keys, require, string, uint


_KINDS = {"map": "Map", "broadcast": "Broadcast", "merge": "Merge", "union_all": "UnionAll",
          "hash_shuffle": "HashShuffle", "stream_lookup": "StreamLookup"}
_HASHES = {"HashV1": 0, "HashV2": 2, "ColumnShardHashV1": 1}


@dataclass(frozen=True, slots=True)
class _Connection:
    """Compare every occurrence, even between the same two stages."""
    producer: int
    consumer: int
    output: int
    kind: str
    used: frozenset[str]
    shuffle: tuple[str, ...] = ()
    hash_function: int | None = None
    spilling: bool | None = None


def _captured(edge):
    fields = {"from", "to", "output_index", "kind", "used_ids"}
    kind = string(edge["kind"])
    if kind == "HashShuffle":
        fields.update(("keys", "hash_function", "use_spilling"))
    elif kind == "StreamLookup":
        # The target reader separately checks the lookup descriptors.
        fields.update(("table", "settings", "input_type", "columns"))
    keys(edge, fields)
    used = frozenset(map(string, array(edge["used_ids"])))
    require(len(used) == len(edge["used_ids"]), "duplicate column in native connection dependencies")
    args = (uint(edge["from"]), uint(edge["to"]), uint(edge["output_index"]), kind, used)
    if kind != "HashShuffle":
        return _Connection(*args)
    return _Connection(*args, tuple(map(string, array(edge["keys"]))), uint(edge["hash_function"]),
                       boolean(edge["use_spilling"]))


def _routed(edge, stage_ids):
    kind = _KINDS[string(edge["kind"])]
    port = (stage_ids[string(edge["producer"])], stage_ids[string(edge["consumer"])], uint(edge["producer_output"]))
    if kind == "HashShuffle":
        fields = tuple(map(string, array(edge["keys"])))
        return _Connection(*port, kind, frozenset(fields), fields, _HASHES[string(edge["hash_function"])],
                           boolean(edge["use_spilling"]))
    used = frozenset(string(item["column"]) for item in array(edge["order"])) if kind == "Merge" else frozenset()
    return _Connection(*port, kind, used)


def _members(reader, stage, native_id):
    expanded = []
    operators = reader.archive.operators
    ports = set()
    for name in array(stage["nodes"]):
        op = operators[string(name)]
        owner = operators[op["children"][0]] if op["kind"] == "Root" else op
        require(uint(owner["stage_id"]) == native_id, "native stage differs from routed membership")
        if op["kind"] == "Replicate":
            ports.add(name)
        expanded.extend(reader.stage_expansions.get(name, ()))
        expanded.append(name)
    if ports:
        for output in stage["outputs"]:
            sink = operators[output["node"]]
            if (sink["kind"] == "Filter" or
                    sink["kind"] == "Aggregate" and sink["fields"]["phase"] == "Intermediate"):
                sink = operators[sink["children"][0]]
            require(sink["id"] in ports and sink["fields"]["index"] == uint(output["index"]),
                    "stage output differs from native Replicate port")
            ports.remove(sink["id"])
        require(not ports, "missing native Replicate port")
    return {**stage, "nodes": expanded}


def _bind_order(edge, outputs):
    if edge["kind"] != "merge":
        return edge
    port = (edge["producer"], edge["producer_output"])
    require(port in outputs, "missing Merge producer output")
    order = relational.sort_order(edge["order"], outputs[port], merge=True)
    return {**edge, "order": order}


def bind(reader):
    """Match both graph representations before introducing any internal nodes."""
    graph, routed = reader.raw["stage_graph"], reader.execution["graph"]
    ids = list(map(uint, array(graph["stage_ids"])))
    require(len(ids) == len(set(ids)) == len(array(routed["stages"])), "inconsistent native stage membership")
    stage_ids = {f"s{i}": value for i, value in enumerate(ids)}
    captured = Counter(map(_captured, array(graph["connections"])))
    edges = array(routed["edges"])
    require(captured == Counter(_routed(edge, stage_ids) for edge in edges),
            "native stage connections disagree with execution routes")
    stages, outputs, members = [], {}, []
    for index, stage in enumerate(routed["stages"]):
        require(stage["id"] == f"s{index}", "unexpected routed stage ID")
        stages.append(_members(reader, stage, ids[index]))
        members.extend(stage["nodes"])
        for output in array(stage["outputs"]):
            port = (stage["id"], uint(output["index"]))
            require(port not in outputs and output["node"] in reader.schemas, "invalid native stage output")
            outputs[port] = reader.schemas[output["node"]]
    require(len(members) == len(set(members)) and set(members) == reader.reachable,
            "incomplete routed stage membership")
    bound = {**routed, "stages": stages, "edges": [_bind_order(edge, outputs) for edge in edges]}
    return lookup.expand_routes(bound, reader.nodes, reader.archive.operators)
