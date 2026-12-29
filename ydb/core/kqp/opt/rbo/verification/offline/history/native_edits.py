"""Changes to copies of native archives, before the adapter interprets them.

Match by operator kind, fields and route. Numbered IUs and join sides can
change on the next capture. Refuse ambiguous shapes instead of editing the
first operator that looks close.
"""

from native_adapter.archive import require, unhex


def _one(items, label):
    values = list(items)
    require(len(values) == 1, f"expected exactly one {label}, found {len(values)}")
    return values[0]


def _join(raw, kind):
    return _one((op for op in raw["operators"] if op["kind"] == "Join"
                 and op["fields"]["join_kind"] == kind), kind + " join")


def omit_equality(raw, *, above_left):
    """Drop one of the two conditions above LEFT in either join order."""
    join = _join(raw, "Inner")
    names = {iu["id"]: unhex(iu["column_hex"]) for iu in raw["registry"]}
    keys = join["fields"]["keys"]
    require(len(keys) == 2, "expected a two-key join across LEFT")
    # x.c = z.id and y.c = z.b can be identified without trusting numeric IDs.
    targets = {"c", "b" if above_left else "id"}
    key = _one((k for k in keys if {names[k["left"]], names[k["right"]]} == targets), "matching equality")
    keys.remove(key)
    return join["id"]


def null_rejecting(raw):
    """Both right columns are nullable, even before NULL extension."""
    join = _join(raw, "Left")
    join["fields"]["join_kind"] = "Inner"
    return join["id"]


def wrong_pair(raw):
    join = _join(raw, "Inner")
    first, second = join["fields"]["keys"]
    first["left"], second["left"] = second["left"], first["left"]
    return join["id"]


def anti_instead_of_semi(raw):
    join = _join(raw, "LeftSemi")
    join["fields"]["join_kind"] = "LeftOnly"
    return join["id"]


def both_descending(raw):
    tops = [op for op in raw["operators"] if op["kind"] == "TopSort"]
    require(len(tops) == 2, "expected one TopSort per arm")
    low = _one((op for op in tops if op["fields"]["order"][0]["ascending"]), "ascending TopSort")
    low["fields"]["order"][0].update(ascending=False, nulls_first=False)
    return low["id"]


def bypass_distinct(raw):
    ops = raw["operators"]
    group = _one((op for op in ops if op["kind"] == "Aggregate" and op["fields"]["keys"]
                  and not op["fields"]["traits"]), "key-only aggregate")
    parent = _one((op for op in ops if op["children"] == [group["id"]]), "DISTINCT consumer")
    parent["children"] = group["children"]
    ops.remove(group)
    return group["id"]


def _route(raw, predicate):
    """Locate both descriptions of the same exchange. Change both or refuse."""
    graph, stages = raw["execution"]["graph"], raw["stage_graph"]
    ids = {stage["id"]: native for stage, native in zip(graph["stages"], stages["stage_ids"], strict=True)}
    edge = _one((e for e in graph["edges"] if e["kind"] == "hash_shuffle" and predicate(e, ids)), "hash route")
    connection = _one((c for c in stages["connections"] if c["kind"] == "HashShuffle"
                       and c["from"] == ids[edge["producer"]] and c["to"] == ids[edge["consumer"]]
                       and c["output_index"] == edge["producer_output"] and c["keys"] == edge["keys"]),
                      "corresponding native connection")
    return edge, connection


def reverse_shuffle(raw):
    edge, connection = _route(raw, lambda e, _: e["consumer_input"] == 1)
    require(len(set(edge["keys"])) == 2, "expected a composite key")
    edge["keys"].reverse()
    connection["keys"].reverse()
    return edge["id"]


def skip_regroup(raw):
    owner = _join(raw, "Full")["stage_id"]
    edge, connection = _route(raw, lambda e, ids: ids[e["producer"]] == owner)
    for record in (edge, connection):
        for key in ("keys", "hash_function", "use_spilling"):
            del record[key]
    edge.update(kind="map")
    connection.update(kind="Map", used_ids=[])
    return edge["id"]


def late_cast(raw):
    """Read x, hash x, convert x in its own stage and keep task placement.

    The original hashes the converted key. The same projection and join
    still evaluate the same values. Only the key seen by the hash changes.
    """
    graph, stages = raw["execution"]["graph"], raw["stage_graph"]
    nodes = {op["id"]: op for op in raw["operators"]}
    sender = _one((s for s in graph["stages"] if s["source_storage"] == "column"
                   and [nodes[n]["kind"] for n in s["nodes"]] == ["Read", "Map"]), "source with a cast")
    read, project = sender["nodes"]
    column, = nodes[read]["fields"]["columns"]
    definition, = nodes[project]["fields"]["definitions"]
    edge, connection = _route(raw, lambda e, _: e["producer"] == sender["id"])
    require(edge["keys"] == [definition["output"]] and sender["outputs"] == [{"index": 0, "node": project}],
            "expected a shuffle on the computed key")

    # The receiver forwards the Map output on the original join port.
    stage_id = "s" + str(len(stages["stage_ids"]))
    native_id = max(stages["stage_ids"]) + 1
    stages["stage_ids"].append(native_id)
    nodes[project]["stage_id"] = native_id
    graph["stages"].append(dict(id=stage_id, inputs=[read], nodes=[project], outputs=sender["outputs"],
                                source_storage=None))
    graph["edges"].append(dict(id="mapped", kind="map", consumer=edge["consumer"],
                               consumer_input=edge["consumer_input"], producer=stage_id,
                               producer_output=0, occurrence=0))
    stages["connections"].append({"from": native_id, "to": connection["to"], "kind": "Map",
                                  "output_index": 0, "used_ids": []})

    # Both versions of the original shuffle now name the stored column.
    sender.update(nodes=[read], outputs=[dict(index=0, node=read)])
    key = column["id"]
    edge.update(keys=[key], consumer=stage_id, consumer_input=0)
    connection.update(keys=[key], used_ids=[key], to=native_id)
    return edge["id"]
