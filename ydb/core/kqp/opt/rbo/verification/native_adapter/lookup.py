"""Audit the private TableLookupJoin / IndexLookupJoin pair.

With the complete primary key, ordinary equality and no prefix,
a probe sees either zero or one matching table row. Expose that relation to
the join evaluator by broadcasting the same table to every probe task. This
is a semantic expansion of LookupJoinRows, never a claim about physical IO.
"""

from rbo_verifier.ir import _total_probe_expression
from rbo_verifier.snapshot_reader import parse_expression
from rbo_verifier.types import INTEGER_TYPES, STRING_TYPES

from .archive import array, keys, require, string, uint, unhex


def _struct(schema):
    fields = [f"'{name}':{kind}{'?' if optional else ''}" for name, (kind, optional) in sorted(schema.items())]
    return "Struct<" + ",".join(fields) + ">"


def _check_settings(reader, edge, table):
    keys(edge, {"from", "to", "output_index", "kind", "used_ids", "table", "settings", "input_type", "columns"})
    require(edge["table"] == table and table is not None and edge["used_ids"] == []
            and edge["input_type"] is None and edge["columns"] is None,
            "StreamLookup join requires deferred descriptors and the same table")

    def items(node_id):
        node = reader.archive.expressions[string(node_id)]
        reader.safe(node)
        require(node["kind"] == "List" and len(node["children"]) == 2, "invalid StreamLookup settings list")
        return node["children"]

    settings = [[reader.atom(i) for i in items(pair)] for pair in items(edge["settings"])]
    require(settings == [["Strategy", "LookupJoinRows"], ["AllowNullKeysPrefixSize", "0"]],
            "StreamLookup join settings must use ordinary equality")


def target_scan(reader, node, probe):
    """Replace only the target side of a verified one-to-one operator pair."""
    fields = node["fields"]
    keys(fields, {"table_identity", "sys_view_hex", "strategy", "allow_null_keys", "keys_from_input_lookup",
                  "columns", "keys", "join_kind", "residual_keys", "prefix", "source_read"})
    roles = reader.roles(node, {"table", "filter"})
    require(reader.execution is not None and uint(fields["strategy"]) == 1
            and fields["join_kind"] in {"Inner", "Left"} and fields["sys_view_hex"] == ""
            and fields["allow_null_keys"] is False and fields["keys_from_input_lookup"] is False
            and fields["prefix"] is None and fields["source_read"] is None and not array(fields["residual_keys"]),
            "expected complete ordinary Inner or Left TableLookupJoin")
    parents = [op for op in reader.archive.operators.values() if node["id"] in op["children"]]
    require(len(parents) == 1 and parents[0]["kind"] == "IndexLookupJoin"
            and parents[0]["stage_id"] == node["stage_id"], "lookup pairs must have one local IndexLookupJoin consumer")
    connections = [e for e in reader.raw["stage_graph"]["connections"] if e["to"] == node["stage_id"]]
    require(len(connections) == 1 and connections[0]["kind"] == "StreamLookup", "missing StreamLookup join edge")
    _check_settings(reader, connections[0], roles["table"])

    target = string(fields["table_identity"])
    catalog = reader.tables.get(target)
    require(catalog and catalog.get("primary_key") and not catalog.get("derived_from"),
            "lookup target must be a base table with a declared primary key")
    signatures = {c["name"]: (c["type"], c["nullable"]) for c in catalog["columns"]}
    result, columns = {}, []
    for output in array(fields["columns"]):
        iu = string(output)
        require(iu in reader.archive.registry and iu not in probe and iu not in result, "invalid lookup column identity")
        name = unhex(reader.archive.registry[iu]["column_hex"])
        require(name in signatures, "lookup fetched a column outside the target table")
        result[iu] = signatures[name]
        columns.append({"source": name, "output": iu})

    # The native serializer describes tuple fields as type text. Derive
    # every name and type independently, then check the full descriptor.
    row = node["type"]
    pair = f"Tuple<{_struct(probe)},{_struct(result)}?,Uint64>"
    require(row and row["kind"] == 5 and row["text"] == f"List<{pair}>"
            and row["item"]["kind"] == 2 and row["item"]["text"] == pair, "inconsistent lookup pair type")
    return {"id": node["id"], "op": "scan", "table": target, "storage": "row",
            "columns": columns, "predicate": None, "pushed_limit": None}, result


def _guarded_sources(project, schema, source):
    """Check PrepareLookupKeys' OptionalIf(x=y AND x=z, x) projection.

    With required exact operands this key matches k iff x=k, y=k and
    z=k all hold. The join refers to the projection's outputs, while
    the guard reads its inputs. Require unchanged copies of all operands.
    """
    error = "unverified conditional lookup key"
    require(project["op"] == "project" and schema[source][1], error)
    definitions = {c["output"]: c["expression"] for c in project["columns"]}
    value = definitions[source]
    dtype = schema[source][0]
    require(value["kind"] == "if" and value["else"] == {"kind": "null", "type": dtype}
            and value["then"]["kind"] == "column", error)
    selected = value["then"]
    sources = {selected["column"]}
    guard = value["condition"]
    tests = guard["args"] if guard["kind"] == "and" else [guard]
    for test in tests:
        require(test["kind"] == "eq" and not test.get("null_safe"), error)
        left, right = test["left"], test["right"]
        require(selected in (left, right) and left["kind"] == right["kind"] == "column", error)
        sources.update((left["column"], right["column"]))
    require(len(sources) == len(tests) + 1 and all(
        schema.get(name) == (dtype, False) and definitions.get(name) == {"kind": "column", "column": name}
        for name in sources), error)
    return sources


def _check_keys(probe, schema, physical, logical):
    # Physical components follow primary-key order. Logical equality is
    # unordered and can name several probe fields for a single component.
    error = "IndexLookupJoin keys differ from the physical lookup"
    by_target = {key["right"]: set() for key in physical}
    for item in logical:
        keys(item, {"left", "right", "equal_nulls"})
        left, right = string(item["left"]), string(item["right"])
        require(item["equal_nulls"] is False and right in by_target and left not in by_target[right], error)
        by_target[right].add(left)
    for key in physical:
        actual = by_target[key["right"]]
        source = key["left"]
        if actual != {source}:
            require(len(actual) > 1 and actual == _guarded_sources(probe, schema, source), error)


def join(reader, node):
    reader.roles(node, set())
    fields = node["fields"]
    keys(fields, {"join_kind", "keys"})
    lookup = reader.archive.operators[node["children"][0]]
    require(lookup["kind"] == "TableLookupJoin" and lookup["fields"]["join_kind"] == fields["join_kind"],
            "IndexLookupJoin kind differs from its TableLookupJoin")
    target = reader.nodes[lookup["id"]]
    probe = lookup["children"][0]
    by_name = {c["source"]: c["output"] for c in target["columns"]}
    key = reader.tables[target["table"]]["primary_key"]
    lookups = array(lookup["fields"]["keys"])
    require(len(lookups) == len(key), "lookup does not cover the target primary key")
    expected = []
    for item, name in zip(lookups, key):
        keys(item, {"input", "column_hex"})
        source = string(item["input"])
        require(name == unhex(item["column_hex"]) and name in by_name and source in reader.schemas[probe],
                "lookup key must match the ordered physical primary key")
        right = by_name[name]
        type_name = reader.schemas[probe][source][0]
        require(type_name == reader.schemas[lookup["id"]][right][0]
                and type_name in INTEGER_TYPES | STRING_TYPES | {"Bool", "Date", "Datetime", "Timestamp"},
                "lookup key must have the same exact scalar type on both sides")
        expected.append({"left": source, "right": right, "equal_nulls": False})
    _check_keys(reader.nodes[probe], reader.schemas[probe], expected, array(fields["keys"]))

    predicate = {"kind": "literal", "type": "Bool", "value": True}
    condition = reader.roles(lookup, {"table", "filter"})["filter"]
    if condition is not None:
        # ProcessFetchedRows drops the optional match before null extension.
        # A WHERE above the join would discard unmatched probes on a Left join.
        result = reader.expression(condition, reader.schemas[lookup["id"]])
        require(result.type == "Bool" and _total_probe_expression(parse_expression(result.expression, "lookup.filter")),
                "lookup filter must be a total fetched-row predicate")
        predicate = result.expression
    return {"id": node["id"], "op": "join", "kind": fields["join_kind"].lower(),
            "left": probe, "right": lookup["id"], "keys": expected, "predicate": predicate}


def expand_routes(graph, nodes, operators):
    """Only expand after matching all native stages and connections."""
    edges, stages = list(graph["edges"]), []
    for stage in graph["stages"]:
        target = next((name for name in stage["nodes"] if operators.get(name, {}).get("kind") == "TableLookupJoin"), None)
        if target is None:
            stages.append(stage)
            continue
        incoming = [i for i, e in enumerate(edges) if e["consumer"] == stage["id"]]
        local = stage["nodes"]
        require(len(local) >= 2 and local[0] == target and nodes[local[1]].get("right") == target
                and stage["inputs"] == [nodes[local[1]]["left"]] and stage["source_storage"] is None
                and len(incoming) == 1 and edges[incoming[0]]["kind"] == "stream_lookup"
                and uint(edges[incoming[0]]["consumer_input"]) == 0, "invalid local StreamLookup join route")
        source = stage["id"] + "/lookup"
        stages.append({"id": source, "nodes": [target], "source_storage": "row", "inputs": [],
                       "outputs": [{"index": 0, "node": target}]})
        stages.append({**stage, "inputs": [*stage["inputs"], target], "nodes": local[1:]})
        edges[incoming[0]] = {**edges[incoming[0]], "kind": "map"}
        edges.append({"id": source + "/broadcast", "kind": "broadcast", "producer": source, "producer_output": 0,
                      "consumer": stage["id"], "consumer_input": 1, "occurrence": 0})
    return {**graph, "stages": stages, "edges": edges}
