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


def _column_names(raw):
    # Correlated subplans can bind a.id more than once. Start from the
    # actual IU in each predicate, never from an arbitrary alias match.
    return {item["id"]: (unhex(item["alias_hex"]), unhex(item["column_hex"])) for item in raw["registry"]}


def _args(expr, name, size):
    require(expr["kind"] == "Callable" and unhex(expr["content_hex"]) == name
            and len(expr["children"]) == size, f"expected {name} with {size} arguments")
    return expr["children"]


def _body(exprs, root):
    function = exprs[root]
    require(function["kind"] == "Lambda" and len(function["children"]) == 2, "expected a lambda")
    return exprs[function["children"][1]]


def _member(exprs, root):
    _, name = _args(exprs[root], "Member", 2)
    require(exprs[name]["kind"] == "Atom", "expected a column name")
    return unhex(exprs[name]["content_hex"])


def change_join_filter(raw, *, kind):
    """Keep the equijoin. Remove its residual or negate it inside the anti join."""
    join = _join(raw, kind)
    require(len(join["fields"]["keys"]) == 1, "expected one equality before the join filter")
    root = _one(join["fields"]["predicates"], "residual predicate")
    exprs = {e["id"]: e for e in raw["expressions"]}
    comparison = _body(exprs, root)
    args = _args(comparison, ">", 2)
    names = _column_names(raw)
    require([names[_member(exprs, arg)] for arg in args] == [("a", "id"), ("b", "id")],
            "expected the residual a.id > b.id")
    if kind == "LeftOnly":
        # Both operands are required Int32, so <= is precisely NOT (>).
        comparison["content_hex"] = b"<=".hex()
    else:
        require(kind in ("Left", "LeftSemi"), "unrecognized residual test")
        join["fields"]["predicates"] = []
    return join["id"]


def assume_lossless_conversion(raw):
    """Infer c.id = a.k through b.k, silently removing a binary64 conversion."""
    joins = [op for op in raw["operators"] if op["kind"] == "Join"]
    require(len(joins) == 2, "expected two joins for transitive closure")
    top = _one((op for op in joins if any(j["id"] in op["children"] for j in joins)), "upper join")
    exprs = {e["id"]: e for e in raw["expressions"]}
    predicate = _one(top["fields"]["predicates"], "mixed integer and Double equality")
    comparison = _body(exprs, predicate)
    left, right = _args(comparison, "==", 2)
    source, _ = _args(exprs[right], "SafeCast", 2)
    names = _column_names(raw)
    require(exprs[right]["type"]["text"] == "Double" and names[_member(exprs, left)] == ("c", "id")
            and names[_member(exprs, source)] == ("b", "k"), "expected c.id = CAST(b.k AS Double)")
    # Keep the upper lambda's argument. Borrow just a.k's field name.
    lower = _one((op for op in joins if op is not top), "lower join")
    predicate = _one(lower["fields"]["predicates"], "first mixed equality")
    member, via = _args(_body(exprs, predicate), "==", 2)
    key, _ = _args(exprs[via], "SafeCast", 2)
    require(names[_member(exprs, member)] == ("a", "k") and _member(exprs, key) == _member(exprs, source)
            and exprs[via]["type"]["text"] == "Double", "expected a.k = CAST(b.k AS Double)")
    exprs[source]["children"][1] = exprs[member]["children"][1]
    comparison["children"][1] = source
    return top["id"]


def infer_integer_equality(raw):
    """Keep both comparisons to b.k and add a.k = c.k below them."""
    names = _column_names(raw)
    joins = [op for op in raw["operators"] if op["kind"] == "Join" and op["fields"]["join_kind"] == "Inner"]
    lower = _one((op for op in joins if len(op["fields"]["keys"]) == 1), "single-key inner join")
    upper = _one((op for op in joins if lower["id"] in op["children"]), "join with Double keys")
    key, = lower["fields"]["keys"]
    left, right = names[key["left"]], names[key["right"]]
    require({left, right} == {("a", "id"), ("c", "id")} and not key["equal_nulls"],
            "expected the inferred id equality")
    side, other = ("left", "right") if upper["children"][0] == lower["id"] else ("right", "left")

    def comparison(alias):
        return _one((k for k in upper["fields"]["keys"] if not k["equal_nulls"]
                     and names[k[side]] == (alias, "k") and names[k[other]] == ("b", "k")),
                    f"{alias}.k = b.k")

    lhs, rhs = comparison(left[0]), comparison(right[0])
    require(lhs[other] == rhs[other], "expected a common Double column")
    lower["fields"]["keys"].append(dict(left=lhs[side], right=rhs[side], equal_nulls=False))
    return lower["id"]


def lose_coalesced_key(raw):
    """Use only the left copy of a FULL JOIN key, even for right-only rows."""
    join = _join(raw, "Full")
    key = _one(join["fields"]["keys"], "FULL JOIN key")
    project = _one((op for op in raw["operators"] if op["kind"] == "Map" and op["children"] == [join["id"]]),
                   "projected FULL JOIN")
    definition = _one(project["fields"]["definitions"], "merged key")
    exprs = {e["id"]: e for e in raw["expressions"]}
    root = definition["expression"]
    left, right = _args(_body(exprs, root), "Coalesce", 2)
    require((_member(exprs, left), _member(exprs, right)) == (key["left"], key["right"]),
            "expected both sides of the FULL JOIN key")
    exprs[root]["children"][1] = left
    return project["id"]


def both_descending(raw):
    tops = [op for op in raw["operators"] if op["kind"] == "TopSort"]
    require(len(tops) == 2, "expected one TopSort per arm")
    low = _one((op for op in tops if op["fields"]["order"][0]["ascending"]), "ascending TopSort")
    low["fields"]["order"][0].update(ascending=False, nulls_first=False)
    return low["id"]


def _bypass(raw, node):
    ops = raw["operators"]
    parent = _one((op for op in ops if node["id"] in op["children"]), "consumer to reconnect")
    require(len(node["children"]) == len(parent["children"]) == 1, "expected private unary operators")
    parent["children"] = node["children"]
    ops.remove(node)
    return node["id"]


def bypass_distinct(raw):
    group = _one((op for op in raw["operators"] if op["kind"] == "Aggregate" and op["fields"]["keys"]
                  and not op["fields"]["traits"]), "key-only aggregate")
    return _bypass(raw, group)


def pull_up_map(raw):
    """Move a nullable calculation above the LEFT input's NULL extension."""
    join = _join(raw, "Full")
    ops = {op["id"]: op for op in raw["operators"]}
    tree = _one((op for op in ops.values() if op["kind"] == "CBOTree" and op["fields"]["tree_root"] == join["id"]),
                "packed FULL JOIN")
    parent = _one((op for op in ops.values() if op["children"] == [tree["id"]]), "consumer of FULL JOIN")
    project = ops[join["children"][0]]
    require(project["kind"] == "Map" and join["children"] == tree["children"] and join["type"] == tree["type"],
            "expected Map below the left side of the packed join")
    definition = _one(project["fields"]["definitions"], "computed field")
    output = definition["output"]
    exprs = {e["id"]: e for e in raw["expressions"]}
    root = definition["expression"]
    test, _, _ = _args(_body(exprs, root), "If", 3)
    exists, = _args(exprs[test], "Not", 1)
    field, = _args(exprs[exists], "Exists", 1)
    require(_column_names(raw)[_member(exprs, field)] == ("a", "c"), "expected IF testing a.c IS NULL")
    arguments = exprs[exprs[root]["children"][0]]
    parameter = exprs[_one(arguments["children"], "Map argument")]

    # The Map now consumes the original join row minus its own output.
    # The captured calculation still reads the same nullable Int32.
    result = tree["type"]
    row = result["item"]
    names = [unhex(item["name_hex"]) for item in row["items"]]
    require(names.count(output) == 1 and all(item["type"]["text"] == "Optional<Int32>" for item in row["items"]),
            "unexpected FULL JOIN outputs")
    items = [item for name, item in zip(names, row["items"]) if name != output]
    text = "Struct<" + ",".join(f"'{name}':Int32?" for name in names if name != output) + ">"
    parameter["type"] = {**row, "items": items, "text": text}
    join["type"] = tree["type"] = {**result, "item": parameter["type"], "text": f"List<{text}>"}
    join["children"][0] = tree["children"][0] = _one(project["children"], "Map input")
    project.update(children=[tree["id"]], type=result)
    parent["children"] = [project["id"]]
    return project["id"]


def lose_grouped_equality(raw):
    """Find MIN(b.c) = c.id as a join key or as a residual after reordering."""
    ops = raw["operators"]
    outputs = {trait["output"] for op in ops if op["kind"] == "Aggregate"
               for trait in op["fields"]["traits"] if trait["function"] == "min"}
    fields = _column_names(raw)
    targets = [{out, field} for out in outputs for field, name in fields.items() if name == ("c", "id")]
    keys = [(op, key) for op in ops if op["kind"] == "Join" for key in op["fields"]["keys"]
            if {key["left"], key["right"]} in targets]
    filters = [op for op in ops if op["kind"] == "Filter"]
    if not filters:
        join, key = _one(keys, "grouped join key")
        require(len(join["fields"]["keys"]) == 2, "expected another equality on the join")
        join["fields"]["keys"].remove(key)
        return join["id"]

    require(not keys, "ambiguous grouped equality")
    return _drop_residual(raw, targets)


def lose_residual(raw):
    names = _column_names(raw)
    targets = {field for field, name in names.items() if name in {("b", "c"), ("c", "b")}}
    require(len(targets) == 2, "expected b.c and c.b")
    return _drop_residual(raw, [targets])


def _drop_residual(raw, targets):
    predicate = _one((op for op in raw["operators"] if op["kind"] == "Filter"), "residual above the reordered LEFT")
    require(predicate["children"] == [_join(raw, "Left")["id"]], "expected a residual above LEFT")
    exprs = {e["id"]: e for e in raw["expressions"]}
    expression = _one(predicate["expressions"], "residual equality")
    require(expression["role"] == "predicate", "expected the filter predicate")
    args = _args(_body(exprs, expression["root"]), "==", 2)
    require({_member(exprs, arg) for arg in args} in targets, "unexpected residual equality")
    return _bypass(raw, predicate)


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


def lose_lookup_hash(raw):
    """Keep the keys and wiring, but use the default hash after StreamLookup."""
    edge, connection = _route(raw, lambda e, _: e["hash_function"] == "ColumnShardHashV1")
    edges = raw["execution"]["graph"]["edges"]
    probe = _one((e for e in edges if e["kind"] == "map" and e["consumer"] == edge["consumer"]),
                 "sibling Map from lookup")
    _one((e for e in edges if e["kind"] == "stream_lookup" and e["consumer"] == probe["producer"]),
         "driving StreamLookup")
    require(connection["hash_function"] == 1, "expected native ColumnShardHashV1")
    edge["hash_function"] = "HashV2"
    connection["hash_function"] = 2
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
