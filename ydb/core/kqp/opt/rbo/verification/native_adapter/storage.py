"""Interpret pushed-down scalar predicates using their audited capture identities."""

import re

from rbo_verifier import regexp
from rbo_verifier.ir import (
    NATIVE_UDF_FINGERPRINT_PREFIX, Project, Sort, _parse_expr, _total_probe_expression,
    expression_columns, plan_node_inputs,
)
from rbo_verifier.types import DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, integer_bounds, is_decimal_type
from .archive import keys, require, uint, unhex
from .scalars import DEFAULT_SCALAR_HANDLERS, Scalar, ascii_predicate, numeric_cast


_ASCII_KERNELS = {
    "String._yql_AsciiEqualsIgnoreCase": "EqualsIgnoreCase",
    "String._yql_AsciiStartsWithIgnoreCase": "StartsWithIgnoreCase",
    "String._yql_AsciiEndsWithIgnoreCase": "EndsWithIgnoreCase",
    "String._yql_AsciiContainsIgnoreCase": "StringContainsIgnoreCase",
    "OlapKernels._yql_AsciiContainsIgnoreCase": "StringContainsIgnoreCase",
}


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
        limit = scan.column_items_limit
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
    test = _parse_expr(guard.expression, "column range condition")
    require(not expression_columns(test) and _total_probe_expression(test),
            "conditional range needs a total row-independent condition")
    return guard.expression


def _decimal_range(reader, wrapper, union, dtype, binding):
    """A single RangeFor over one non-optional, identically typed key."""
    term, = wrapper(union, "RangeUnion", 1, 1)
    op, operand, descriptor = wrapper(term, "RangeFor", 3, 3)
    op = reader.atom(op)
    operators = {"===": "eq", "==": "eq", "!=": "eq", "<": "lt", "<=": "lte", ">": "gt", ">=": "gte"}
    require(op in operators and reader.descriptor(descriptor, require_annotation=True) == (dtype, False),
            "unexpected Decimal range operator or descriptor")
    require(unhex(reader.archive.expressions[operand]["content_hex"]) in {"Decimal", "Parameter"},
            "expected Decimal range literal or parameter")
    value = reader.scalar(operand, None, {})
    require(value.signature == (dtype, False) and value.expression["kind"] in {"literal", "parameter"},
            "Decimal range requires a literal or parameter of exactly the key type")
    # ExpandRangeFor normalizes === to ordinary equality for Decimal.
    # Its ordered ranges exclude NaN on either side. For !=, the
    # expander includes the NaN point even when the operand is NaN.
    comparison = {"kind": operators[op], "left": {"kind": "column", "column": binding}, "right": value.expression}
    return {"kind": "not", "arg": comparison} if op == "!=" else comparison


def _row_literal_range(reader, root, key, catalog, used, scan_columns):
    """Recognize a point prefix followed by an interval on one field."""
    nodes = reader.archive.expressions
    pair = nodes[root]
    reader.safe(pair)
    require(pair["kind"] == "List" and pair["type"] is None and len(pair["children"]) == 2,
            "expected an unannotated pair of literal row boundaries")
    require(all(catalog[k]["type"] in {"Int32", "Int64"} for k in key),
            "unsupported literal override for row key")

    def boundary(root):
        bound = nodes[root]
        reader.safe(bound)
        name = unhex(bound["content_hex"])
        require(bound["kind"] == "Callable" and bound["type"] is None and name in {"KqlKeyInc", "KqlKeyExc"}
                and len(bound["children"]) == used, "unexpected row boundary shape")
        values = []
        for field, term in zip(key, bound["children"]):
            dtype = catalog[field]["type"]
            require(unhex(nodes[term]["content_hex"]) in {dtype, "Parameter"}, "unsupported row boundary expression")
            value = reader.scalar(term, None, {})
            require(value.signature == (dtype, False) and value.expression["kind"] in {"literal", "parameter"},
                    "row boundary has to match its required key type")
            values.append(value.expression)
        return values, name == "KqlKeyInc"

    lo, lo_inclusive = boundary(pair["children"][0])
    hi, hi_inclusive = boundary(pair["children"][1])
    require(lo[:-1] == hi[:-1], "row interval needs an identical point prefix")

    # MakeKeyRange pads an inclusive lower or exclusive upper prefix with
    # NULL. The other prefixes end at +infinity. For required keys this
    # compares exactly the supplied prefix, leaving the suffix unrestricted.
    def compare(field, op, value):
        bindings = [c["output"] for c in scan_columns if c["source"] == field]
        require(len(bindings) == 1, "row range key needs a unique binding")
        return {"kind": op, "left": {"kind": "column", "column": bindings[0]}, "right": value}

    terms = [compare(k, "eq", x) for k, x in zip(key, lo[:-1])]
    terms.append(compare(key[used - 1], "gte" if lo_inclusive else "gt", lo[-1]))
    terms.append(compare(key[used - 1], "lte" if hi_inclusive else "lt", hi[-1]))
    return {"kind": "and", "args": terms}


def storage_range(reader, node, scan, table):
    """Choose the physical source's range, then interpret its membership test."""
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
    types = INTEGER_TYPES if used == 1 else INTEGER_TYPES | {"Date", "Datetime", "Timestamp"}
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
            require(not decimal_key and fields["range_expected_max_ranges"] == 1,
                    "unsupported literal override on row read")
            return _row_literal_range(reader, roles["literal_range"], key, catalog, used, scan_columns)
        require(decimal_key, "unsupported computed row range")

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
        return _closed_composite_range(reader, union, key, catalog, scan_columns, wrapper)
    column = catalog[key[0]]
    bindings = [c["output"] for c in scan_columns if c["source"] == key[0]]
    require(len(bindings) == 1, "range key has no unique storage binding")
    if decimal_key:
        return _decimal_range(reader, wrapper, union, column["type"], bindings[0])
    operators = {"===": "eq", "==": "eq", "<": "lt", "<=": "lte", ">": "gt", ">=": "gte"}

    def comparison(root):
        op, operand, descriptor = wrapper(root, "RangeFor", 3, 3)
        op = reader.atom(op)
        require(op in operators and reader.descriptor(descriptor, require_annotation=True) == (column["type"], False),
                "unsupported column range comparison or key descriptor")
        literal = nodes[operand]
        source_type = unhex(literal["content_hex"])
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
            matches = op in {"<", "<="} if n >= end else op in {">", ">="}
            return {"kind": "literal", "type": "Bool", "value": matches}
        return {"kind": operators[op], "left": {"kind": "column", "column": bindings[0]},
                "right": {**value, "type": column["type"]}}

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
            return literal_points(root)
        require(name in {"RangeUnion", "RangeIntersect"}, "unsupported column range set operation")
        terms = [predicate(k, depth + 1) for k in wrapper(root, name, 1, 64)]
        if len(terms) == 1:
            return terms[0]
        return {"kind": "or" if name == "RangeUnion" else "and", "args": terms}

    return predicate(union, 0)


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
    predicate = None if source == row["id"] else _olap_predicates(reader, node, schema, row, source, input_type)
    return values, predicate


def olap_filter(reader, node, schema):
    """Interpret the captured ColumnShard Boolean comparisons and scalar YQL kernels."""
    roles = reader.roles(node, {"table", "olap_filter", "limit", "original_predicate", "ranges", "literal_range"})
    process, row, body = reader.lambda_body(roles["olap_filter"])
    require(process["type"] is None and row["type"] is None, "unexpected OLAP flow signature")
    return _olap_predicates(reader, node, schema, row, body, None)


def _olap_predicates(reader, node, schema, row, body, flow_type):
    nodes = reader.archive.expressions

    def children(root, kind, name=None, arity=None, untyped=True):
        term = nodes[root]
        reader.safe(term)
        if untyped:
            expected = flow_type if name == "KqpOlapFilter" else (1, "Unit")
            annotation = term["type"]
            require((annotation is None if flow_type is None else
                     annotation and (annotation["kind"], annotation["text"]) == expected),
                    f"unexpected OLAP kernel annotation for {name or kind}")
        require(term["kind"] == kind and (name is None or unhex(term["content_hex"]) == name)
                and (arity is None or len(term["children"]) == arity),
                f"unexpected OLAP kernel {name or kind}")
        return term["children"]

    structs = set()
    kernel_types = STRING_TYPES | INTEGER_TYPES | {"Bool", *DATE_TIME_BOUNDS}

    def column_argument(arg):
        struct, column_name = children(arg, "Callable", "KqpOlapApplyColumnArg", 2)
        if struct not in structs:
            members = children(struct, "Callable", "StructType", untyped=False)
            annotation = nodes[struct]["type"]
            declared = {}
            for member in members:
                field, descriptor = children(member, "List", arity=2, untyped=False)
                field = reader.atom(field)
                require(field not in declared, "duplicate OLAP kernel field")
                declared[field] = reader.descriptor(descriptor, require_annotation=True)
            require(declared == schema, "OLAP kernel struct differs from the read schema")
            if node["type"] is not None:
                row_name = node["type"]["item"]["text"]
            else:
                require(all(field.isascii() and field.isdecimal() for field in declared), "invalid untyped read IU")
                fields = ",".join(f"'{field}':{name}{'?' if nullable else ''}" for field, (name, nullable) in declared.items())
                row_name = f"Struct<{fields}>"
            require(annotation and annotation["kind"] == 9 and annotation["text"] == f"Type<{row_name}>",
                    "OLAP kernel struct differs from the read type")
            structs.add(struct)
        column = reader.atom(column_name)
        require(column in schema and schema[column][0] in kernel_types, "unsupported OLAP kernel column")
        return Scalar({"kind": "column", "column": column}, *schema[column])

    operators = {"eq": "==", "neq": "!=", "lt": "<", "lte": "<=", "gt": ">", "gte": ">="}

    def operand(root):
        term = nodes[root]
        if term["kind"] == "Atom":
            column = reader.atom(root)
            require(column in schema, "unknown OLAP predicate column")
            return Scalar({"kind": "column", "column": column}, *schema[column])
        allowed = INTEGER_TYPES | STRING_TYPES | {"Bool", *DATE_TIME_BOUNDS}
        require(term["kind"] == "Callable" and unhex(term["content_hex"]) in allowed, "expected OLAP scalar literal")
        scalar = reader.scalar(root, None, {})
        require(scalar.expression["kind"] == "literal" and not scalar.nullable, "expected OLAP scalar literal")
        return scalar

    def ascii_kernel(root):
        args, kernel_name, descriptor = children(root, "Callable", "KqpOlapUdf", 3)
        name = reader.atom(kernel_name)
        require(name in _ASCII_KERNELS, "unsupported OLAP UDF")
        require(reader.descriptor(descriptor, require_annotation=True) == ("Bool", False),
                "OLAP ASCII kernel must return a required Boolean")
        column, literal = children(args, "List", arity=2)
        children(literal, "Callable", "String", 1, untyped=False)
        return ascii_predicate(_ASCII_KERNELS[name], [column_argument(column), operand(literal)]).expression

    def binary(root, *, comparison_only=False):
        op, lhs, rhs, descriptor = children(root, "List", arity=4)
        name = reader.atom(op)
        if name == "??" and not comparison_only:
            left, right = binary(lhs, comparison_only=True), operand(rhs)
            require(left.signature == ("Bool", True) and right.signature == ("Bool", False)
                    and right.expression["kind"] == "literal", "invalid OLAP Boolean coalesce")
            result = DEFAULT_SCALAR_HANDLERS["Coalesce"]("Coalesce", [left, right])
        else:
            require(name in operators, "unsupported OLAP binary predicate")
            left, right = operand(lhs), operand(rhs)
            require((left.type == right.type and left.type in kernel_types)
                    or (left.type in INTEGER_TYPES and right.type in INTEGER_TYPES
                        and left.type.startswith("Uint") == right.type.startswith("Uint")), "unsupported OLAP comparison types")
            call = operators[name]
            result = DEFAULT_SCALAR_HANDLERS[call](call, [left, right])
        require(reader.descriptor(descriptor) == result.signature, "OLAP predicate result descriptor disagrees")
        return result

    remaining = 128

    def kernel(root, depth=0):
        nonlocal remaining
        remaining -= 1
        require(remaining >= 0 and depth <= 16, "OLAP kernel exceeds the condition budget")
        if nodes[root]["kind"] == "List":
            if len(nodes[root]["children"]) == 2:
                # CompileExists emits IS_NULL for "empty" and inverts it
                # for "exists". The operand must name a real read column.
                op, ref = children(root, "List", arity=2)
                name, column = reader.atom(op), reader.atom(ref)
                require(name in {"exists", "empty"} and column in schema and schema[column][0] in kernel_types,
                        "unsupported OLAP unary predicate or column")
                present = {"kind": "exists", "arg": {"kind": "column", "column": column}}
                return present if name == "exists" else {"kind": "not", "arg": present}
            return binary(root).expression
        name = unhex(nodes[root]["content_hex"])
        if name == "KqpOlapUdf":
            return ascii_kernel(root)
        if name == "KqpOlapNot":
            inner, = children(root, "Callable", name, 1)
            # Negate a required Boolean only. A nullable comparison can
            # have different NULL semantics when inverted by the compiler.
            return {"kind": "not", "arg": ascii_kernel(inner)}
        if name in {"KqpOlapAnd", "KqpOlapOr"}:
            args = children(root, "Callable", name)
            require(2 <= len(args) <= 64, "invalid OLAP connective arity")
            return {"kind": "and" if name == "KqpOlapAnd" else "or", "args": [kernel(a, depth + 1) for a in args]}
        body, args, kernel_name = children(root, "Callable", "KqpOlapApply", 3)
        require(reader.atom(kernel_name) == "", "named OLAP kernels require their own contract")
        formals, result = children(body, "Lambda", arity=2)
        params, operands = children(formals, "Arguments"), children(args, "List")
        require(0 < len(params) == len(operands) <= 64 and len(set(params)) == len(params)
                and row["id"] not in params, "invalid OLAP kernel parameters")
        bindings = {}
        for index, (parameter, operand) in enumerate(zip(params, operands)):
            children(parameter, "Argument", arity=0)
            require(nodes[parameter]["argument_index"] in (index, 65535), "invalid OLAP kernel argument index")
            bindings[parameter] = column_argument(operand)
        predicate = reader.scalar(result, None, {}, column_arguments=bindings)
        require(predicate.signature == ("Bool", False), "OLAP kernel must return a required Boolean")

        # Combining filters is safe only when each kernel is total. Audit the
        # lowered operations so an error on a rejected row cannot disappear.
        def total(expr):
            if expr["kind"] == "literal":
                return expr["type"] in kernel_types
            if expr["kind"] == "text_call":
                return expr["name"] in ("Size", *regexp.OPERATIONS) and all(total(a) for a in expr["args"])
            if expr["kind"] not in {"null", "column", "bound", "utf8_bytes", "if_present", "if",
                                    "eq", "lt", "gt", "lte", "gte", "and", "or", "not", "exists"}:
                return False
            return all(total(value) for value in expr.values() if isinstance(value, dict)) and all(
                total(arg) for arg in expr.get("args", []))

        require(total(predicate.expression), "unsupported scalar in OLAP filter kernel")
        return predicate.expression

    predicates = []
    while body != row["id"]:
        require(len(predicates) < 64, "OLAP filter exceeds the kernel budget")
        body, condition = children(body, "Callable", "KqpOlapFilter", 2)
        predicates.append(kernel(condition))
    require(predicates, "empty OLAP filter")
    return predicates[0] if len(predicates) == 1 else {"kind": "and", "args": predicates[::-1]}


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
                         r"([a-zA-Z0-9%_ ():-]{1,4096});escape:4:none;case_sensitive:4:true;", body["fingerprint"])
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
    if not isinstance(body, dict) or body.get("fingerprint") != "yql-string-date-safe-cast-v1":
        return None
    args = body.get("args")
    if (not isinstance(args, list) or len(args) != 1
            or body != {"kind": "opaque", "fingerprint": "yql-string-date-safe-cast-v1", "args": args,
                        "type": "Date", "nullable": True}):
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


def storage_predicate(value, columns=None):
    """Use the same strict text operation for its reviewed OLAP and YQL spellings."""
    if isinstance(value, list):
        return [storage_predicate(item, columns) for item in value]
    if not isinstance(value, dict):
        return value
    if columns and (like := _like(value, columns)) is not None:
        return like
    if columns and (cast := _parse_date(value, columns)) is not None:
        return cast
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
