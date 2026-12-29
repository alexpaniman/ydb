"""Interpret pushed-down scalar predicates using their audited capture identities."""

import re
from dataclasses import dataclass

from rbo_verifier import regexp
from rbo_verifier.snapshot_reader import parse_expression
from rbo_verifier.ir import (
    NATIVE_UDF_FINGERPRINT_PREFIX, Project, Sort, _total_probe_expression,
    column_scan_limit, expression_columns, plan_node_inputs,
)
from rbo_verifier.types import INTEGER_TYPES, STRING_TYPES, integer_bounds, is_decimal_type, temporal_peers
from .archive import keys, require, uint, unhex
from .olap_predicates import olap_predicates
from .scalars import DEFAULT_SCALAR_HANDLERS, Scalar, numeric_cast


def _ordered_scan(reader, scan, schema, direction, order):
    """Apply the effective storage cap in primary-key order, including ties on a shorter SQL key."""
    table = reader.tables[scan["table"]]
    key = table.get("primary_key")
    columns = {c["name"]: c for c in table["columns"]}
    names = {c["source"]: c["output"] for c in scan["columns"]}
    ascending = direction == 1
    require(key and order and len(order) <= len(key)
            and all(k in names and k in columns and columns[k]["type"] in INTEGER_TYPES
                    and not columns[k]["nullable"] for k in key)
            and all(o["column"] == names[k] and o["ascending"] == ascending for k, o in zip(key, order)),
            "row sort direction and downstream order must agree on the complete required integer primary key")
    # Keep the original Merge or TopSort order. It may legitimately use
    # only a prefix, while storage breaks ties using the remaining key.
    full = [*order, *({"column": names[k], "ascending": ascending, "nulls_first": ascending}
                      for k in key[len(order):])]
    limit = scan["pushed_limit"]
    if limit is not None and scan["storage"] == "column":
        require(limit.get("kind") == "literal" and limit.get("type") == "Uint64" and
                uint(limit["value"]) < 1 << 64, "expected a Uint64 storage cap")
        count = column_scan_limit(limit["value"])
        limit = {**limit, "value": count} if count is not None else None
    source = reader.internal_node({**scan, "pushed_limit": None}, schema)
    reader.stage_expansions[scan["id"]] = [source]
    return {"id": scan["id"], "op": "sort", "phase": "intermediate", "input": source, "order": full, "limit": limit}


def ordered_row_read(reader, scan, schema, direction):
    """A private row source feeding Merge, optionally through an order-preserving Map."""
    node_id = scan["id"]
    graph = reader.execution["graph"]
    owners = [s for s in graph["stages"] if node_id in s["nodes"]]
    require(len(owners) == 1 and owners[0]["source_storage"] == "row", "ordered row scan must be a private source")
    stage = owners[0]
    members = stage["nodes"]
    sink = members[-1]
    require(stage["outputs"] == [{"node": sink, "index": 0}], "ordered row scan must have one output")
    edges = [e for e in graph["edges"] if e["producer"] == stage["id"]]
    require(len(edges) == 1 and edges[0]["kind"] == "merge", "ordered row scan must feed a single merge")
    order = edges[0]["order"]
    if members != [node_id]:
        # Endpoint Maps append fresh fields in input order. The full
        # expression (including any error guard) stays above the read cap.
        project = reader.archive.operators[sink]
        require(members == [node_id, sink] and project["kind"] == "Map" and project["children"] == [node_id]
                and all(d["output"] not in schema for d in project["fields"]["definitions"]),
                "ordered row scan requires a private key-preserving Map")
    return _ordered_scan(reader, scan, schema, direction, order)


def _narrowed_top(reader, scan, schema, top):
    """The same requested Uint64 K can mean different limits at the two sites."""
    limit = scan["pushed_limit"]
    if limit is None or limit.get("kind") != "literal" or limit.get("type") != "Uint64":
        return False
    requested = uint(limit["value"])
    effective = column_scan_limit(requested)
    if effective is None or effective == requested:
        return False
    root = reader.roles(top, {"limit"})["limit"]
    return root is not None and reader.count(root, schema) == limit


def ordered_column_prefix(reader, scan, schema, direction):
    """Retain storage selection when it breaks ties or truncates the local TopSort."""
    key = reader.tables[scan["table"]].get("primary_key")
    if not key or scan["op"] != "scan" or scan.get("predicate") is not None:
        return None
    node_id = scan["id"]
    consumers = [op for op in reader.archive.operators.values() if node_id in op["children"]]
    if len(consumers) != 1 or consumers[0]["kind"] != "TopSort":
        return None
    top = consumers[0]
    order = top["fields"]["order"]
    if len(order) > len(key) or len(order) == len(key) and not _narrowed_top(reader, scan, schema, top):
        return None
    owners = [s for s in reader.execution["graph"]["stages"] if node_id in s["nodes"]]
    require(len(owners) == 1 and owners[0]["source_storage"] == "column" and top["id"] in owners[0]["nodes"]
            and all(o["node"] != node_id for o in owners[0]["outputs"])
            and top["stage_id"] == reader.archive.operators[node_id]["stage_id"]
            and top["fields"]["phase"] == "Intermediate", "ordered prefix requires a private task-local TopSort")
    return _ordered_scan(reader, scan, schema, direction, order)


def check_ordered_reads(snapshot, directions):
    """Prove that the next local sort absorbs each ordered ColumnShard prefix."""
    graph = snapshot.stage_graph
    owners = {node: stage for stage in graph.stages for node in stage.nodes}
    consumers = {node.id: [] for node in snapshot.plan.nodes}
    for node in snapshot.plan.nodes:
        for child in plan_node_inputs(node):
            if child in consumers:
                consumers[child].append(node)
    nodes = snapshot.plan.node_map()
    tables = snapshot.table_map()

    def total(expr):
        # A nullable pushed comparison is often wrapped in IfPresent
        # with a false default. Check the optional and both branches.
        return expr.kind in {"column", "literal", "null", "eq", "ne", "lt", "lte", "gt", "gte", "in",
                             "and", "or", "not", "exists", "if", "if_present", "bound"} and all(total(arg) for arg in expr.args)

    for node_id, direction in directions.items():
        scan = nodes[node_id]
        stage = owners[node_id]
        parents = consumers[node_id]
        aliases = {c.output: c.source for c in scan.columns}
        if len(parents) == 1 and isinstance(parents[0], Project):
            # The typed JSON storage program is a row-preserving map.
            # Only direct copies may supply the ordering key.
            from .contracts import JSON_STORAGE
            project = parents[0]
            require(project.ordered and not project.logical_window and owners[project.id] is stage
                    and all(out.node != project.id for out in stage.outputs),
                    "ordered storage projection must be private to the source stage")
            for c in project.columns:
                term = c.expression
                direct = term.kind == "column" and term.column == c.output
                json = (term.kind == "opaque" and term.fingerprint == NATIVE_UDF_FINGERPRINT_PREFIX + JSON_STORAGE
                        and len(term.args) == 2 and term.args[0].kind == "column" and term.args[1].kind == "literal")
                require((direct or json) and not c.error_on_null and not c.require_total
                        and c.require_at_most_one is None, "unexpected ordered storage expression")
            aliases = {c.output: aliases[c.output] for c in project.columns
                       if c.expression.kind == "column" and c.output in aliases}
            parents = consumers[project.id]
        require(scan.storage == stage.source_storage == "column" and len(parents) == 1
                and isinstance(parents[0], Sort) and owners[parents[0].id] is stage
                and all(out.node != node_id for out in stage.outputs),
                "ordered read requires a single direct task-local sort")
        sort = parents[0]
        table = tables[scan.table]
        key = table.primary_key
        columns = table.column_map()
        require(key and all(columns[k].type in INTEGER_TYPES and not columns[k].nullable for k in key)
                and tuple(aliases.get(o.column) for o in sort.order[:len(key)]) == key
                and all(o.ascending == (direction == 1) for o in sort.order[:len(key)]),
                "ordered read and sort must agree on the complete required integer primary key")
        # A row outside its shard's first J has at least J better rows in the
        # same task. It cannot reach the local top K when J >= K, even when
        # several shards feed one task. The full primary key excludes ties.
        limit = scan.task_items_limit
        require(limit is None or (sort.limit is not None and sort.limit.value <= limit.value),
                "ordered shard prefix is smaller than the task-local sort requires")
        require(scan.predicate is None or total(scan.predicate), "ordered read predicate may fail")


def _closed_composite_range(reader, root, key, catalog, bindings, wrapper):
    """Decode a right-nested product with one literal interval per key component."""
    nodes = reader.archive.expressions

    def name(term):
        return unhex(nodes[term]["content_hex"])

    def unwrap(term):
        for _ in range(8):
            op = name(term)
            if op not in {"RangeIntersect", "RangeUnion"} or len(nodes[term]["children"]) != 1:
                return term
            term, = wrapper(term, op, 1, 1)
        require(False, "excessive nesting in composite range")

    conditions = []
    prefix_is_point = True
    empty = False
    for index, field in enumerate(key):
        root = unwrap(root)
        last = index == len(key) - 1
        if last:
            component = root
        else:
            cap, component, root = wrapper(root, "RangeMultiply", 3, 3)
            count, = wrapper(cap, "Uint64", 1, 1)
            require(reader.atom(count) == "10000", "unexpected RangeMultiply cap")
            component = unwrap(component)
        leaves = wrapper(component, "RangeIntersect", 2, 2) if name(component) == "RangeIntersect" else [component]
        endpoints = {}
        kind = catalog[field]["type"]
        for leaf in leaves:
            op, operand, descriptor = wrapper(leaf, "RangeFor", 3, 3)
            op = reader.atom(op)
            # === uses a half-open encoding of a singleton on discrete keys.
            # Only consume it on the last component, where no suffix depends on its shape.
            allowed = {">=", "<="} if len(leaves) == 2 else ({"==", "==="} if last else {"=="})
            require(op in allowed and op not in endpoints and name(operand) == kind and
                    reader.descriptor(descriptor, require_annotation=True) == (kind, False),
                    "expected same-type literal endpoints in closed composite range")
            value = reader.scalar(operand, None, {}).expression
            require(value["kind"] == "literal" and value["type"] == kind, "invalid composite range literal")
            endpoints[op] = value
        low = endpoints[">="] if len(leaves) == 2 else next(iter(endpoints.values()))
        high = endpoints.get("<=", low)
        empty |= low["value"] > high["value"]
        if prefix_is_point:
            outputs = [c["output"] for c in bindings if c["source"] == field]
            require(len(outputs) == 1, "range key has no unique storage binding")
            left = {"kind": "column", "column": outputs[0]}
            if low == high:
                conditions.append({"kind": "eq", "left": left, "right": low})
            else:
                conditions.extend(({"kind": "gte", "left": left, "right": low},
                                   {"kind": "lte", "left": left, "right": high}))
        # MiniKQL appends infinities to a non-point prefix. An empty suffix
        # still empties the entire product, so decode the remaining components.
        prefix_is_point &= low == high
    if empty:
        return {"kind": "literal", "type": "Bool", "value": False}
    return conditions[0] if len(conditions) == 1 else {"kind": "and", "args": conditions}


def _range_guard(reader, root):
    """A range is computed even on an empty scan. Only move a total test to rows."""
    guard = reader.scalar(root, None, {})
    require(guard.signature == ("Bool", False), "conditional range requires a non-nullable Bool")
    test = parse_expression(guard.expression, "column range condition")
    require(not expression_columns(test) and _total_probe_expression(test),
            "conditional range needs a total row-independent condition")
    return guard.expression


_COMPARISONS = {"===": "eq", "==": "eq", "!=": "eq", "<": "lt", "<=": "lte", ">": "gt", ">=": "gte"}


def _key_comparison(op, binding, value):
    """ExpandRangeFor represents != as the two intervals excluding the point."""
    comparison = {"kind": _COMPARISONS[op], "left": {"kind": "column", "column": binding}, "right": value}
    return {"kind": "not", "arg": comparison} if op == "!=" else comparison


@dataclass(frozen=True)
class StorageRange:
    """A per-row test and an optional failure independent of the scanned rows."""

    predicate: dict
    open_error: dict | None = None

    def bind(self, scan):
        if self.open_error is not None:
            require("open_error" not in scan, "duplicate storage opening error")
            scan["open_error"] = self.open_error
        return self.predicate


def _decimal_bound(storage, binding, op, value):
    """Inclusive endpoints negate a strict key order, even at NaN."""
    key = {"kind": "column", "column": binding}
    left, right = (key, value) if op in {"lt", "gte"} else (value, key)
    compare = {"kind": "decimal_row_lt" if storage == 1 else "decimal_column_lt", "left": left, "right": right}
    return {"kind": "not", "arg": compare} if op in {"gte", "lte"} else compare


def _decimal_range(reader, wrapper, union, dtype, binding, storage):
    """A single RangeFor over one non-optional, identically typed key."""
    term, = wrapper(union, "RangeUnion", 1, 1)
    op, operand, descriptor = wrapper(term, "RangeFor", 3, 3)
    op = reader.atom(op)
    require(op in _COMPARISONS and reader.descriptor(descriptor, require_annotation=True) == (dtype, False),
            "unexpected Decimal range operator or descriptor")
    require(unhex(reader.archive.expressions[operand]["content_hex"]) in {"Decimal", "Parameter"},
            "expected Decimal range literal or parameter")
    value = reader.scalar(operand, None, {})
    require(value.signature == (dtype, False) and value.expression["kind"] in {"literal", "parameter"},
            "Decimal range requires a literal or parameter of exactly the key type")
    # BuildNormalRangeLambdaRaw intersects a point with the non-NaN
    # domain. Its complement includes NaN even for a NaN operand.
    if op in {"==", "===", "!="}:
        return StorageRange(_key_comparison(op, binding, value.expression))
    bound = _decimal_bound(storage, binding, _COMPARISONS[op], value.expression)
    if op in {"<", "<="}:
        return StorageRange(bound)
    # BuildPlusInf ends the interval just before the NaN key. Both
    # boundaries are compared by storage after materialization.
    nan = {"kind": "literal", "type": dtype, "value": {"kind": "nan"}}
    predicate = {"kind": "and", "args": [bound, _decimal_bound(storage, binding, "lt", nan)]}
    # RangeFinalize drops the empty interval when the operand is NaN.
    # A *strictly* reversed interval under Arrow's byte comparison reaches
    # TPKRangeFilter::Build and fails before the first row is read.
    error = None
    if storage == 2:
        error = {"kind": "decimal_column_lt", "left": nan, "right": value.expression}
    return StorageRange(predicate, error)


def _row_literal_range(reader, root, key, catalog, used, scan_columns):
    """Recognize a point prefix followed by an interval on one field."""
    nodes = reader.archive.expressions
    pair = nodes[root]
    reader.safe(pair)
    require(pair["kind"] == "List" and pair["type"] is None and len(pair["children"]) == 2,
            "expected an unannotated pair of literal row boundaries")
    decimal = len(key) == 1 and is_decimal_type(catalog[key[0]]["type"])
    require(decimal or all(catalog[k]["type"] in {"Int32", "Int64"} for k in key),
            "unsupported literal override for row key")

    def boundary(root):
        bound = nodes[root]
        reader.safe(bound)
        name = unhex(bound["content_hex"])
        unbounded = decimal and not bound["children"] and name == "KqlKeyInc"
        require(bound["kind"] == "Callable" and bound["type"] is None and name in {"KqlKeyInc", "KqlKeyExc"}
                and (unbounded or len(bound["children"]) == used), "unexpected row boundary shape")
        values = []
        for field, term in zip(key, bound["children"]):
            dtype = catalog[field]["type"]
            literal = "Decimal" if decimal else dtype
            require(unhex(nodes[term]["content_hex"]) in {literal, "Parameter"}, "unsupported row boundary expression")
            value = reader.scalar(term, None, {})
            require(value.signature == (dtype, False) and value.expression["kind"] in {"literal", "parameter"},
                    "row boundary has to match its required key type")
            values.append(value.expression)
        return values, name == "KqlKeyInc"

    lo, lo_inclusive = boundary(pair["children"][0])
    hi, hi_inclusive = boundary(pair["children"][1])
    require(lo or hi, "missing both row boundaries")
    require(lo[:-1] == hi[:-1], "row interval needs an identical point prefix")

    # FillKeyRange marks identical serialized bounds (including the flag
    # and parameter names) as a point before binding. ExtractRanges uses
    # that point only for a complete key, even with two exclusive ends.
    if len(lo) == len(key) and lo == hi and lo_inclusive == hi_inclusive:
        lo_inclusive = hi_inclusive = True

    # MakeKeyRange pads an inclusive lower or exclusive upper prefix with
    # NULL. The other prefixes end at +infinity. For required keys this
    # compares exactly the supplied prefix, leaving the suffix unrestricted.
    def compare(field, op, value):
        bindings = [c["output"] for c in scan_columns if c["source"] == field]
        require(len(bindings) == 1, "row range key needs a unique binding")
        if decimal:
            return _decimal_bound(1, bindings[0], op, value)
        return {"kind": op, "left": {"kind": "column", "column": bindings[0]}, "right": value}

    terms = [compare(k, "eq", x) for k, x in zip(key, lo[:-1])]
    if lo:
        terms.append(compare(key[used - 1], "gte" if lo_inclusive else "gt", lo[-1]))
    if hi:
        terms.append(compare(key[used - 1], "lte" if hi_inclusive else "lt", hi[-1]))
    return terms[0] if len(terms) == 1 else {"kind": "and", "args": terms}


def storage_range(reader, node, scan, table) -> StorageRange:
    """Choose the physical source's range and interpret both opening and membership."""
    fields = node["fields"]
    keys(fields, {"storage_type", "sort_direction", "table_identity", "columns", "has_range_info",
                  "range_key_columns_hex", "range_used_prefix_len", "range_point_prefix_len", "range_expected_max_ranges",
                  "range_main_table_hex", "range_point_prefixes"}, {"require_sorted_read"})
    storage = uint(fields["storage_type"])
    require(storage in (1, 2) and fields["has_range_info"] is True, "expected a ranged storage read")
    key = table.get("primary_key")
    used = uint(fields["range_used_prefix_len"])
    require(isinstance(key, list) and key and (used == 1 or used == len(key) and 2 <= used <= 32)
            and [unhex(k) for k in fields["range_key_columns_hex"]] == key, "unexpected physical range key")
    catalog = {c["name"]: c for c in table["columns"]}
    require(len(catalog) == len(table["columns"]), "ambiguous catalog column")
    time_keys = {"Date", "Datetime", "Timestamp"}
    types = INTEGER_TYPES | time_keys if used > 1 or storage == 2 and len(key) == 1 else INTEGER_TYPES
    if storage == 2 and used == 1:
        types = types | STRING_TYPES
    decimal_key = len(key) == 1 and key[0] in catalog and is_decimal_type(catalog[key[0]]["type"])
    require(all(k in catalog and (decimal_key or catalog[k]["type"] in types) and catalog[k]["nullable"] is False for k in key),
            "range key must have a supported required type")
    scan_columns = scan["columns"] + scan.get("predicate_columns", [])
    nodes = reader.archive.expressions
    roles = reader.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
    require(roles["ranges"] is not None, "missing range computation")
    if storage == 1:
        require(not table.get("derived_from") and roles["table"] is not None and roles["limit"] is None
                and roles["olap_filter"] is None and fields["sort_direction"] == 0, "unsupported ranged row read")
        source = nodes[roles["table"]]
        reader.safe(source)
        require(source["kind"] == "Callable" and unhex(source["content_hex"]) == "KqpTable"
                and len(source["children"]) == 4 and reader.atom(source["children"][2]) == "",
                "expected a row table without a system view")
        if roles["literal_range"] is not None:
            require(nodes[roles["literal_range"]]["kind"] == "List" and fields["range_expected_max_ranges"] == 1,
                    "unsupported literal override on row read")
            return StorageRange(_row_literal_range(reader, roles["literal_range"], key, catalog, used, scan_columns))
        require(decimal_key or (len(key) == 1 and fields["range_expected_max_ranges"] == 1),
                "unsupported computed row range")

    def wrapper(root, name, minimum, maximum):
        term = nodes[root]
        reader.safe(term)
        require(term["kind"] == "Callable" and unhex(term["content_hex"]) == name
                and term["type"] is None and minimum <= len(term["children"]) <= maximum,
                f"expected unannotated {name} in computed range")
        return term["children"]

    product, = wrapper(roles["ranges"], "RangeFinalize", 1, 1)
    cap, union = wrapper(product, "RangeMultiply", 2, 2)
    count, = wrapper(cap, "Uint64", 1, 1)
    require(reader.atom(count) == "10000", "unexpected RangeMultiply cap")
    if used > 1:
        return StorageRange(_closed_composite_range(reader, union, key, catalog, scan_columns, wrapper))
    column = catalog[key[0]]
    bindings = [c["output"] for c in scan_columns if c["source"] == key[0]]
    require(len(bindings) == 1, "range key has no unique storage binding")
    if decimal_key:
        return _decimal_range(reader, wrapper, union, column["type"], bindings[0], storage)

    def comparison(root):
        op, operand, descriptor = wrapper(root, "RangeFor", 3, 3)
        op = reader.atom(op)
        require(op in _COMPARISONS and reader.descriptor(descriptor, require_annotation=True) == (column["type"], False),
                "unsupported column range comparison or key descriptor")
        literal = nodes[operand]
        source_type = unhex(literal["content_hex"])
        if column["type"] in time_keys | STRING_TYPES:
            # Match storage units exactly. In particular, no implicit text
            # conversion or timestamp rounding is justified by a range hint.
            require(literal["kind"] == "Callable" and source_type == column["type"],
                    "column range needs a literal of the key type")
            value = reader.scalar(operand, None, {})
            require(value.signature == (source_type, False) and value.expression["kind"] == "literal",
                    "invalid temporal or text range literal")
            return _key_comparison(op, bindings[0], value.expression)
        require(literal["kind"] == "Callable" and source_type in INTEGER_TYPES,
                "column range operand must be a typed integer literal")
        value = reader.scalar(operand, None, {}).expression
        require(value["kind"] == "literal" and value["type"] == source_type, "invalid column range literal")
        low, end = integer_bounds(column["type"])
        n = value["value"]
        if not low <= n < end:
            # ExpandRangeFor uses StrictCast, then RoundDown or RoundUp
            # for inequalities. Outside a required integer key's domain
            # the resulting range is either empty or the whole domain.
            matches = op == "!=" or (op in {"<", "<="} if n >= end else op in {">", ">="})
            return {"kind": "literal", "type": "Bool", "value": matches}
        return _key_comparison(op, bindings[0], {**value, "type": column["type"]})

    def args(term, name, arity):
        return wrapper(term, name, arity, arity)

    def literal_number(term, name, value):
        atom, = args(term, name, 1)
        require(reader.atom(atom) == str(value), "unexpected range limit")

    def expr_list(term, low, high):
        item = nodes[term]
        reader.safe(item)
        require(item["kind"] == "List" and low <= len(item["children"]) <= high, "invalid range tuple")
        return item["children"]

    def full_range(root, types):
        endpoints, = args(root, "AsRange", 1)
        require(nodes[endpoints]["type"] is None, "unexpected full range tuple annotation")
        for endpoint in expr_list(endpoints, 2, 2):
            require(nodes[endpoint]["type"] is None, "unexpected full range boundary annotation")
            *values, flag = expr_list(endpoint, len(types) + 1, len(types) + 1)
            for value, type_name in zip(values, types):
                optional, = args(value, "Nothing", 1)
                # The outer OptionalType can be newly introduced without an
                # annotation. Its typed item fixes the endpoint type.
                require(reader.descriptor(optional) == (type_name, True) and
                        reader.descriptor(nodes[optional]["children"][0], require_annotation=True) == (type_name, False),
                        "invalid full range endpoint")
            literal_number(flag, "Int32", 0)

    def literal_points(root):
        # The predicate extractor maps a present tuple of constants to point
        # ranges and widens to a full scan if their count exceeds its cap.
        # Check the dataflow through both lambdas, including which collection
        # the count and union consume.
        def untyped_handler(term):
            fn, param, body = reader.lambda_body(term)
            require(fn["type"] is None and param["type"] is None and nodes[fn["children"][0]]["type"] is None,
                    "unexpected range lambda annotation")
            return param["id"], body

        mapped, present, missing = args(root, "IfPresent", 3)
        just, select = args(mapped, "Map", 2)
        data, = args(just, "Just", 1)
        literals = expr_list(data, 1, 64)
        annotation = nodes[data]["type"]
        row, items = untyped_handler(select)
        selected = wrapper(items, "AsList", len(literals), len(literals))
        values, types = [], []
        key_low, key_end = integer_bounds(column["type"])
        for i, (nth, literal) in enumerate(zip(selected, literals)):
            target, index = args(nth, "Nth", 2)
            require(target == row and reader.atom(index) == str(i), "unexpected range tuple projection")
            value = reader.scalar(literal, None, {})
            require(value.type in INTEGER_TYPES and not value.nullable and value.expression["kind"] == "literal",
                    "range tuple must contain integer literals")
            low, end = integer_bounds(value.type)
            require(key_low <= low and end <= key_end, "range point requires a lossless integer conversion")
            types.append(value.type)
            values.append({**value.expression, "type": column["type"]})
        require(len(set(types)) == 1 and annotation and annotation["kind"] == 2
                and annotation["text"] == "Tuple<" + ",".join(types) + ">", "range tuple annotation differs")
        collection, body = untyped_handler(present)
        guard, full, union = args(body, "IfStrict", 3)
        length, threshold = args(guard, ">", 2)
        literal_number(threshold, "Uint64", 10000)
        collected, = args(length, "Length", 1)
        require(args(union, "RangeUnion", 1) == [collected], "range union differs from counted collection")
        taken, = args(collected, "Collect", 1)
        flat, limit = args(taken, "Take", 2)
        literal_number(limit, "Uint64", 10001)
        source, handler = args(flat, "FlatMap", 2)
        require(source == collection, "range points must use the present collection")
        item, ranges = untyped_handler(handler)
        bound, point = args(ranges, "RangeMultiply", 2)
        literal_number(bound, "Uint64", 10000)
        op, operand, descriptor = args(point, "RangeFor", 3)
        require(reader.atom(op) in {"==", "==="} and operand == item
                and reader.descriptor(descriptor, require_annotation=True) == (column["type"], False),
                "expected equality on the range element")
        require(args(missing, "RangeEmpty", 1) == [descriptor], "invalid absent range collection")
        full_range(full, [column["type"]])
        return {"kind": "in", "lookup": {"kind": "column", "column": bindings[0]}, "items": values}

    if len(key) > 1:
        # Multiplying by the complete suffix preserves membership of the
        # first component. RangeMultiply pads non-point intervals with
        # infinities and preserves their open/closed endpoint flags.
        require(uint(fields["range_point_prefix_len"]) <= 1, "unexpected point prefix length")
        product, = args(union, "RangeUnion", 1)
        cap, union, suffix = args(product, "RangeMultiply", 3)
        literal_number(cap, "Uint64", 10000)
        full_range(suffix, [catalog[k]["type"] for k in key[1:]])

    # On a single key, set union/intersection can only reuse the endpoints of
    # its leaf intervals. At most 128 leaves of at most 64 points stay below
    # the 10000-range widening threshold, including repeated DAG occurrences.
    remaining = 128

    def predicate(root, depth):
        nonlocal remaining
        remaining -= 1
        require(remaining >= 0 and depth <= 16, "column range exceeds expression budget")
        name = unhex(nodes[root]["content_hex"])
        if name == "RangeFor":
            return comparison(root)
        if name == "If":
            # The extractor's RangeConst chooses the whole first-key
            # domain or the empty list. Validate both branches, even if
            # the condition has folded to a literal.
            guard, full, empty = args(root, "If", 3)
            full_range(full, [column["type"]])
            args(empty, "RangeEmpty", 0)
            return _range_guard(reader, guard)
        if name == "IfPresent":
            require(column["type"] in INTEGER_TYPES, "point collections require integer keys")
            return literal_points(root)
        require(name in {"RangeUnion", "RangeIntersect"}, "unsupported column range set operation")
        terms = [predicate(k, depth + 1) for k in wrapper(root, name, 1, 64)]
        if len(terms) == 1:
            return terms[0]
        return {"kind": "or" if name == "RangeUnion" else "and", "args": terms}

    if storage == 1:
        # A folded constant predicate can leave the computed RangeConst
        # on a row source, with no literal boundary to supersede it.
        test, = args(union, "RangeUnion", 1)
        require(unhex(nodes[test]["content_hex"]) == "If", "unsupported computed row range")
        result = predicate(test, 0)
        require(result.get("kind") == "literal" and result.get("type") == "Bool",
                "expected a folded constant row range")
        return StorageRange(result)
    return StorageRange(predicate(union, 0))


def olap_json_projection(reader, node, root, schema, outputs):
    """Validate the typed program against stored input fields and read outputs.

    All expressions see the same input row, even when two projected values
    read one document and one replaces the original field in the output.
    """
    from .contracts import json_member

    nodes = reader.archive.expressions
    _, row, body = reader.lambda_body(root)
    if nodes[body]["kind"] != "Callable" or unhex(nodes[body]["content_hex"]) != "KqpOlapProjections":
        return None

    def check(ref, kind, arity, name, annotation):
        term = nodes[ref]
        reader.safe(term)
        require(term["kind"] == kind and len(term["children"]) == arity
                and (name is None or unhex(term["content_hex"]) == name)
                and term["type"] is not None and (term["type"]["kind"], term["type"]["text"]) == annotation,
                f"unexpected storage projection {name or kind}")
        if annotation[0] == 8:
            item = term["type"]["item"]
            require(item["kind"] == 6 and item["text"] == "Utf8", "invalid optional projection item")
        return term["children"]

    def flow(fields):
        require(all(k.isascii() and k.isdecimal() for k in fields), "invalid storage projection field")
        entries = ",".join(f"'{k}':{name}{'?' if nullable else ''}"
                           for k, (name, nullable) in sorted(fields.items()))
        return 20, f"Flow<Struct<{entries}>>"

    require(len(outputs) == len(set(outputs)) and set(schema) <= set(outputs),
            "duplicate or missing storage projection output")
    input_type = flow(schema)
    check(row["id"], "Argument", 0, None, input_type)
    require(len(nodes[body]["children"]) == 2, "expected a projection input and list")
    source, items = nodes[body]["children"]
    count = len(nodes[items]["children"])
    require(1 <= count <= len(outputs), "invalid storage projection count")
    entries = check(items, "List", count, None, (2, "Tuple<" + ",".join(["Utf8?"] * count) + ">"))
    result = (8, "Optional<Utf8>")
    values = {k: Scalar({"kind": "column", "column": k}, *signature) for k, signature in schema.items()}
    targets = set()
    for item in entries:
        call, out = check(item, "Callable", 2, "KqpOlapProjection", result)
        field, path, desc = check(call, "Callable", 3, "KqpOlapJsonValue", result)
        column, target = reader.atom(field), reader.atom(out)
        require(schema.get(column) == ("JsonDocument", True) and target not in targets
                and (target == column or target not in schema)
                and reader.descriptor(desc, require_annotation=True) == ("Utf8", False),
                "storage JSON column or result type differs")
        targets.add(target)
        document = Scalar({"kind": "column", "column": column}, *schema[column])
        values[target] = json_member(document, reader.scalar(path, None, {}), storage=True)
    require(values.keys() == set(outputs), "storage program does not define the exact read outputs")
    output_type = flow({k: v.signature for k, v in values.items()})
    check(root, "Lambda", 2, None, output_type)
    check(body, "Callable", 2, "KqpOlapProjections", output_type)
    predicate = None if source == row["id"] else olap_predicates(reader, node, schema, row, source, input_type)
    return values, predicate


def olap_filter(reader, node, schema):
    """Interpret the captured ColumnShard Boolean comparisons and scalar YQL kernels."""
    roles = reader.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
    process, row, body = reader.lambda_body(roles["olap_filter"])
    require(process["type"] is None and row["type"] is None, "unexpected OLAP flow signature")
    return olap_predicates(reader, node, schema, row, body, None)


def _like(value, columns):
    """Recognize the OLAP export of the same case-sensitive Re2.Match as YQL."""
    if set(value) != {"kind", "optional", "present", "missing", "type", "nullable"} or value["kind"] != "if_present":
        return None
    body, optional = value["present"], value["optional"]
    if (value["type"] != "Bool" or value["nullable"] is not False
            or value["missing"] != {"kind": "literal", "type": "Bool", "value": False}
            or not isinstance(body, dict) or set(body) != {"kind", "fingerprint", "args", "type", "nullable"}
            or body["kind"] != "opaque" or body["type"] != "Bool" or body["nullable"] is not False
            or body["args"] != [{"kind": "bound", "depth": 0}] or not isinstance(optional, dict)):
        return None
    match = re.fullmatch(r"format:34:yql-re2-pattern-from-like-match-v1;pattern:([0-9]{1,4}):"
                         rf"({regexp.LIKE_PATTERN});escape:4:none;case_sensitive:4:true;", body["fingerprint"])
    if match is None or match[1] != str(len(match[2])):
        return None
    source = optional.get("then", optional)
    if not isinstance(source, dict) or set(source) != {"kind", "column"} or source["kind"] != "column":
        return None
    signature = columns.get(source["column"])
    if signature is None or signature[0] not in STRING_TYPES:
        return None
    name, nullable = signature
    just = DEFAULT_SCALAR_HANDLERS["Just"]
    data = Scalar(source, name, nullable)
    if optional != (data.expression if nullable else just("Just", [data]).expression):
        return None
    if name == "String":
        argument = optional
    else:
        argument = numeric_cast("ToString", data, ("String", True)).expression
    return {"kind": "text_call", "name": "Like", "args": [argument, {"kind": "literal", "type": "String", "value": match[2]}],
            "type": "Bool", "nullable": False}


def _parse_date(value, columns):
    guarded = value.get("kind") == "if_present"
    body = value.get("present") if guarded else value
    if not isinstance(body, dict):
        return None
    args = body.get("args")
    if not isinstance(args, list) or len(args) != 1:
        return None
    # The direct exporter now names the same nullable parse that older
    # snapshots encoded as a typed opaque call. In either form NULL input
    # propagates. Only remove the exact guard binding this argument.
    signature = {"args": args, "type": "Date", "nullable": True}
    if body not in (dict(signature, kind="opaque", fingerprint="yql-string-date-safe-cast-v1"),
                    dict(signature, kind="text_call", name="ParseDate")):
        return None
    source = value.get("optional") if guarded else args[0]
    if not isinstance(source, dict) or set(source) != {"kind", "column"} or source["kind"] != "column":
        return None
    if columns.get(source["column"]) not in {("Utf8", guarded), ("String", guarded)}:
        return None
    if guarded and (args != [{"kind": "bound", "depth": 0}] or value != {
            "kind": "if_present", "optional": source, "present": body, "missing": {"kind": "null", "type": "Date"},
            "type": "Date", "nullable": True}):
        return None
    return {"kind": "text_call", "name": "ParseDate", "args": [source], "type": "Date", "nullable": True}


def _direct_comparison(value, columns):
    """Direct exports can omit temporal alignment and promotion to Double."""
    operators = {"eq": "==", "lt": "<", "lte": "<=", "gt": ">", "gte": ">="}
    if (set(value) != {"kind", "left", "right"} or not isinstance(value["kind"], str)
            or value["kind"] not in operators):
        return None
    args = []
    for arg in (value["left"], value["right"]):
        if not isinstance(arg, dict):
            return None
        if (set(arg) == {"kind", "column"} and arg["kind"] == "column"
                and isinstance(arg["column"], str) and arg["column"] in columns):
            args.append(Scalar(arg, *columns[arg["column"]]))
        elif set(arg) == {"kind", "type", "value"} and arg["kind"] == "literal" and isinstance(arg["type"], str):
            args.append(Scalar(arg, arg["type"], False))
        else:
            return None
    types = {arg.type for arg in args}
    mixed_double = "Double" in types and types <= INTEGER_TYPES | {"Double"}
    if len(types) == 1 or not (mixed_double or temporal_peers(args[0].type, args[1].type)):
        return None
    name = operators[value["kind"]]
    return DEFAULT_SCALAR_HANDLERS[name](name, args).expression


def check_inline_row_range(predicate):
    """Reject the obsolete full-key predicate emitted before point reads were modeled."""
    # The inline literal-range exporter accepts only a complete Int32/64
    # key. Composite keys use _row_literal_range and may have strict prefixes.
    if not isinstance(predicate, dict) or predicate.get("kind") != "and":
        return
    args = predicate.get("args")
    if isinstance(args, list) and len(args) == 2 and all(isinstance(a, dict) for a in args):
        lo, hi = args
        require(not (lo.get("kind") == "gt" and hi.get("kind") == "lt"
                     and lo.get("left") == hi.get("left") and lo.get("right") == hi.get("right")),
                "obsolete equal exclusive row range, recapture with the current exporter")


def storage_predicate(value, columns=None):
    """Normalize reviewed operations in the direct storage export."""
    if isinstance(value, list):
        return [storage_predicate(item, columns) for item in value]
    if not isinstance(value, dict):
        return value
    if columns and (like := _like(value, columns)) is not None:
        return like
    if columns and (cast := _parse_date(value, columns)) is not None:
        return cast
    if columns and (comparison := _direct_comparison(value, columns)) is not None:
        return comparison
    fingerprints = {"yql-string-predicate-v1:string_contains": "StringContains",
                    "yql-string-predicate-v1:ends_with": "EndsWith"}
    args = value.get("args")
    if (value.get("kind") == "opaque" and isinstance(value.get("fingerprint"), str) and value["fingerprint"] in fingerprints
            and set(value) == {"kind", "fingerprint", "args", "type", "nullable"} and value["type"] == "Bool"
            and isinstance(args, list) and len(args) == 2 and all(isinstance(a, dict) for a in args)
            and args[0].get("kind") == "column" and args[1].get("kind") == "literal"
            and args[1].get("type") in ("String", "Utf8")):
        return {"kind": "text_call", "name": fingerprints[value["fingerprint"]], "args": value["args"],
                "type": "Bool", "nullable": value["nullable"]}
    return {key: storage_predicate(item, columns) for key, item in value.items()}
