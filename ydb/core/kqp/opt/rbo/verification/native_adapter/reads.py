"""Bind storage columns, predicates, limits and ordering before exposing a scan.

Logical reads derive their schema from the catalog. For staged reads the
execution record can already contain inline predicates and a limit. Check
those against the operator and lower each deferred expression exactly once.
"""

from . import relational
from .annotations import row_type, supported_type
from .archive import array, boolean, keys, require, uint, unhex
from .storage import (
    check_inline_row_range, olap_filter, olap_json_projection, ordered_column_prefix, ordered_row_read,
    storage_predicate, storage_range,
)
from .udfs import FILTER_INIT_ERROR


def mark_failing_filter(scan):
    """An unguarded filter directly on a scan initializes at its first batch."""
    require(scan["op"] == "scan" and scan.get("storage") == "column"
            and all(scan.get(key) is None for key in ("predicate", "open_error", "pushed_limit", "native_range")),
            "failing initializer requires an unfiltered full column read")
    scan["error_on_nonempty"] = True


def _json_read(reader, node_id, semantic, schema, projection):
    """Only stored fields enter the scan. The program supplies the remaining outputs."""
    values, predicate = projection
    if predicate is None and semantic.get("predicate_columns"):
        # Retain reserved bindings so scan validation checks their catalog identities.
        predicate = {"kind": "literal", "type": "Bool", "value": True}
    columns = [c for c in semantic["columns"] if c["output"] in schema]
    scan = reader.internal_node({**semantic, "columns": columns, "predicate": predicate}, schema)
    if reader.execution is not None:
        reader.stage_expansions[node_id] = [scan]
        if node_id in reader.read_directions:
            reader.read_directions[scan] = reader.read_directions.pop(node_id)
    project = {"id": node_id, "op": "project", "input": scan, "ordered": True,
               "columns": [{"output": name, "expression": value.expression} for name, value in values.items()]}
    return project, {name: value.signature for name, value in values.items()}


def _routed_olap(reader, node, roles, semantic, schema, direction):
    """An OLAP program can filter input rows or project a storage value."""
    projection = None
    if roles["olap_filter"] is not None:
        # The physical Read annotation is the output. The input
        # signature must come from the captured storage catalog.
        table = reader.tables.get(semantic["table"])
        require(table is not None, "read table absent from catalog")
        catalog = {c["name"]: (c["type"], c["nullable"]) for c in table["columns"]}
        source = {c["output"]: catalog[c["source"]] for c in semantic["columns"] if c["source"] in catalog}
        outputs = [c["output"] for c in semantic["columns"]]
        projection = olap_json_projection(reader, node, roles["olap_filter"], source, outputs)
        require(projection is not None or len(source) == len(outputs), "unbound storage read output")
    if projection is not None:
        require(not node["fields"]["has_range_info"] and "native_range" not in semantic
                and semantic.get("predicate") is None and roles["ranges"] is None and roles["literal_range"] is None
                and (direction or (roles["limit"] is None and semantic["pushed_limit"] is None)),
                "storage JSON projection requires a full or ordered read")
        return _json_read(reader, node["id"], semantic, source, projection)
    predicate = olap_filter(reader, node, schema)
    if predicate["kind"] == FILTER_INIT_ERROR:
        mark_failing_filter(semantic)
        return semantic, schema
    residual = semantic.get("predicate")
    semantic["predicate"] = predicate if residual is None else {"kind": "and", "args": [residual, predicate]}
    return semantic, schema


def _checked_storage_read(reader, node):
    """Check the execution record against ExportStorageRead before interpreting it.

    ExportReadPredicate emits one inline test per non-deferred range or
    OLAP program, in that order. The two markers delegate only the named
    work to this reader. Scan errors arise here from checked expressions.
    """
    fields = node["fields"]
    wire = reader.execution["reads"][node["id"]]
    keys(wire, {"id", "op", "table", "storage", "columns", "pushed_limit"},
         {"predicate", "predicate_columns", "native_range", "native_olap_filter", "native_sort_direction"})
    storage = uint(fields["storage_type"])
    require(wire["id"] == node["id"] and wire["op"] == "scan" and wire["table"] == fields["table_identity"]
            and storage in (1, 2) and wire["storage"] == ("row" if storage == 1 else "column"),
            "physical read disagrees with captured storage")
    require(wire["columns"] == [{"source": unhex(c["column_hex"]), "output": c["id"]}
                                for c in fields["columns"]], "physical read columns disagree")
    roles = reader.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
    ranged = boolean(fields["has_range_info"])
    olap = roles["olap_filter"] is not None
    require(ranged or (roles["ranges"] is None and roles["literal_range"] is None),
            "range predicate without range information")
    require(not olap or storage == 2, "OLAP predicate requires a column read")
    deferred_range = "native_range" in wire
    deferred_olap = "native_olap_filter" in wire
    require(not deferred_range or ranged and wire["native_range"] is True, "invalid native range reference")
    require(not deferred_olap or olap and wire["native_olap_filter"] is True, "invalid native OLAP filter reference")
    inline = (ranged and not deferred_range) + (olap and not deferred_olap)
    predicate = wire.get("predicate")
    require((predicate is not None) == bool(inline), "inconsistent physical read predicate coverage")
    if inline == 2:
        require(isinstance(predicate, dict) and predicate.get("kind") == "and"
                and len(array(predicate.get("args"))) == 2, "expected both physical read predicates")
    # A later Filter can add error_on_nonempty. Never change the native
    # bytes' in-memory representation or a second lowering of those bytes.
    return dict(wire), roles


def staged(reader, node):
    """Check the execution record and restore any native storage programs."""
    node_id, fields = node["id"], node["fields"]
    semantic, roles = _checked_storage_read(reader, node)
    schema = row_type(node["type"])
    direction = uint(fields["sort_direction"])
    require(direction in (0, 1, 2) and uint(semantic.get("native_sort_direction", 0)) == direction
            and ("native_sort_direction" in semantic) == bool(direction),
            "physical read sort direction differs from native operator")
    if "require_sorted_read" in fields:
        require(fields["require_sorted_read"] is True and direction, "invalid sorted-read requirement")
    if direction:
        semantic.pop("native_sort_direction")
        if semantic["storage"] == "column":
            reader.read_directions[node_id] = direction
    limit = reader.scalar(roles["limit"], None, {}).expression if roles["limit"] is not None else None
    require(limit == semantic["pushed_limit"], "physical read limit differs from native expression")
    if semantic.get("predicate") is not None:
        if semantic.get("storage") == "row" and roles["literal_range"] is not None and "native_range" not in semantic:
            check_inline_row_range(semantic["predicate"])
        semantic = {**semantic, "predicate": storage_predicate(semantic["predicate"], schema)}
    if "native_olap_filter" in semantic:
        del semantic["native_olap_filter"]
        semantic, schema = _routed_olap(reader, node, roles, semantic, schema, direction)
    if "native_range" in semantic:
        require(semantic["table"] in reader.tables, "invalid native range reference")
        del semantic["native_range"]
        ranges = storage_range(reader, node, semantic, reader.tables[semantic["table"]]).bind(semantic)
        residual = semantic.get("predicate")
        semantic["predicate"] = ranges if residual is None else {"kind": "and", "args": [ranges, residual]}
    if direction and semantic.get("storage") == "row":
        semantic = ordered_row_read(reader, semantic, schema, direction)
    elif node_id in reader.read_directions:
        prefix = ordered_column_prefix(reader, semantic, schema, direction)
        if prefix is not None:
            del reader.read_directions[node_id]
            semantic = prefix
    return semantic, schema


def _logical_roles(reader, node, filtered, ranged):
    fields = node["fields"]
    if not (filtered and ranged):
        keys(fields, {"storage_type", "sort_direction", "table_identity", "columns", "has_range_info"})
    require(type(fields["storage_type"]) is int and fields["storage_type"] in {1, 2}, "unreviewed storage type")
    require(type(fields["sort_direction"]) is int and fields["sort_direction"] == 0,
            "ordered native reads need a separate contract")
    roles = reader.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
    if filtered:
        # OriginalPredicate is diagnostic. storage_range checks which
        # source actually consumes GetRanges(), including overrides.
        require((fields["storage_type"] == 2 or ranged) and roles["limit"] is None and "require_sorted_read" not in fields
                and ranged == (roles["ranges"] is not None) and (ranged or roles["literal_range"] is None)
                and (ranged or roles["olap_filter"] is not None), "unsupported unstaged storage read")
    else:
        require(not ranged and all(roles[key] is None for key in roles if key != "table"),
                "unexpected pushdown on a complete base read")
    return roles


def _logical_bindings(reader, fields, *, allow_computed):
    """Match IU names with catalog columns. Only a projection can fill a hole."""
    table = reader.tables.get(fields["table_identity"])
    require(table is not None, "read table absent from catalog")
    catalog_columns = {column["name"]: column for column in table["columns"]}
    columns = []
    schema = {}
    unbound = set()
    for item in array(fields["columns"]):
        keys(item, {"id", "column_hex"})
        name = unhex(item["column_hex"])
        require(item["id"] in reader.archive.registry and item["id"] not in schema
                and item["id"] not in unbound, "invalid read IU")
        require(reader.archive.registry[item["id"]]["column_hex"] == item["column_hex"], "read registry column differs")
        columns.append({"source": name, "output": item["id"]})
        if name not in catalog_columns:
            require(allow_computed, "read column absent from catalog")
            unbound.add(item["id"])
            continue
        column = catalog_columns[name]
        require((supported_type(column["type"]) or column["type"] == "Float") and type(column["nullable"]) is bool,
                "unreviewed read column type")
        schema[item["id"]] = column["type"], column["nullable"]
    return table, columns, schema, unbound


def _filtered_read(reader, node, semantic, table, schema, unbound, root, ranged):
    fields = node["fields"]
    columns = semantic["columns"]
    first = {c["source"] for c in columns}
    require(len(first) == len(columns), "filtered read needs distinct storage column bindings")
    predicates = []
    if ranged:
        hidden = [{"source": key, "output": f"$rbo_scan_predicate_{i}"} for i, key in
                  enumerate(table.get("primary_key", [])[:uint(fields["range_used_prefix_len"])]) if key not in first]
        if hidden:
            semantic["predicate_columns"] = hidden
        predicates.append(storage_range(reader, node, semantic, table).bind(semantic))
    projection = None
    if root is not None and not ranged:
        projection = olap_json_projection(reader, node, root, schema, [c["output"] for c in columns])
    require(projection is not None or not unbound, "unbound storage read output")
    if projection is not None:
        return _json_read(reader, node["id"], semantic, schema, projection)
    if root is not None:
        predicate = olap_filter(reader, node, schema)
        if predicate["kind"] == FILTER_INIT_ERROR:
            require(not predicates, "failing initializer cannot follow a range")
            mark_failing_filter(semantic)
        else:
            predicates.append(predicate)
    if predicates:
        semantic["predicate"] = predicates[0] if len(predicates) == 1 else {"kind": "and", "args": predicates}
    return semantic, schema


def logical(reader, node):
    """A repeated source column needs one scan binding and several result slots."""
    node_id, fields = node["id"], node["fields"]
    filtered = node_id in reader.unstaged_filtered_reads
    ranged = boolean(fields["has_range_info"])
    roles = _logical_roles(reader, node, filtered, ranged)
    table, columns, schema, unbound = _logical_bindings(reader, fields, allow_computed=filtered and not ranged)
    semantic = {"id": node_id, "op": "scan", "table": table["name"], "columns": columns, "pushed_limit": None,
                "storage": "row" if fields["storage_type"] == 1 else "column"}
    if filtered:
        return _filtered_read(reader, node, semantic, table, schema, unbound, roles["olap_filter"], ranged)
    first = {}
    for item in columns:
        first.setdefault(item["source"], item["output"])

    if len(first) != len(columns):
        unique = [{"source": name, "output": iu} for name, iu in first.items()]
        scan = reader.internal_node({**semantic, "columns": unique}, {iu: schema[iu] for iu in first.values()})
        semantic = {"id": node_id, "op": "project", "input": scan, "ordered": True,
                    "columns": [relational.column(item["output"], first[item["source"]]) for item in columns]}
    return semantic, schema
