"""Logical operators whose implementations reuse semantic projections."""

from rbo_verifier.ir import DECIMAL_PEER_COMPARISON, FLOAT_ORDER_COMPARISON, WINDOW_PARTITION_KINDS, WindowFrame
from rbo_verifier.types import FLOAT_TYPES, INTEGER_TYPES, is_decimal_type, partition_reduction_type, sum_result_type, temporal_peers

from .archive import MAX_REFERENCES, array, boolean, keys, require, string, uint
from .scalars import Scalar, _comparison, _exists, _just, floating_operands, numeric_cast


def column(output, source):
    return {"output": output, "expression": {"kind": "column", "column": source}}


def _floating_join_predicates(fields, args, null_safe, logical):
    """Keep the original payloads and any exchange keys outside the comparison."""
    lhs, rhs = (arg.type for arg in args)
    promoted = floating_operands(args)
    if not logical and lhs != rhs:
        require(not null_safe, "mixed null-equal join keys require an explicit conversion")
        # PrepareJoinKeys applies StrictCast at a BlockHashJoin even when
        # there is no separate map before a broadcast. A sided join uses
        # the retained slot. Do not apply this rule to logical key equality.
        kind = fields["join_kind"]
        retained = 0 if kind.startswith("Left") else 1 if kind.startswith("Right") else None
        common = "Double" if "Double" in (lhs, rhs) else "Float"
        if retained is not None and args[retained].type != common:
            require(fields.get("use_block_hash_join") is True,
                    "implicit narrowing requires captured BlockHashJoin selection")
            key = args[retained]
            other = numeric_cast("StrictCast", args[1 - retained], (key.type, True))
            # A strict conversion to an integer or from Double to Float
            # cannot return NaN. Ordinary equality rejects every failed cast.
            return [_comparison("==", [key, other]).expression]
    # BlockHashJoin groups NaN peers after promotion. A mixed scalar
    # IsNotDistinctFrom instead compares present values with SQL =.
    result = [{"kind": "eq", "left": promoted[0].expression, "right": promoted[1].expression, "null_safe": True}]
    if not null_safe and all(arg.nullable for arg in promoted):
        result.append(_exists("Exists", promoted[:1]).expression)
    return result


def join_key(key, left, right, *, logical):
    """Only native logical equijoin keys imply Decimal peer comparison.

    Scalar predicates retain ordinary equality. Staged joins require a
    separate check on the conversions in the chosen implementation.
    """
    keys(key, {"left", "right", "equal_nulls"})
    lkey, rkey = string(key["left"]), string(key["right"])
    require(lkey in left and rkey in right, "join key missing from its input")
    null_safe = boolean(key["equal_nulls"])
    if logical and not null_safe and is_decimal_type(left[lkey][0]) and is_decimal_type(right[rkey][0]):
        return dict(key, comparison=DECIMAL_PEER_COMPARISON)
    return key


def split_join_keys(node, left, right, *, logical):
    """Keep lossy conversions out of the IR's exact key equalities.

    SQL compares an integer with a floating value after rounding. It is unsafe to
    infer equality, uniqueness or co-location of the original integers.
    A scalar ON condition keeps this test inside the join, including for
    outer and existence joins. Physical exchange keys are left untouched.
    """
    exact, comparisons = [], []
    floating = False
    fields = node["fields"]
    for raw in fields["keys"]:
        key = join_key(raw, left, right, logical=logical)
        lkey, rkey, null_safe = key["left"], key["right"], key["equal_nulls"]
        lhs, rhs = left[lkey][0], right[rkey][0]
        mixed_time = lhs != rhs and temporal_peers(lhs, rhs)
        if not mixed_time and not FLOAT_TYPES.intersection((lhs, rhs)):
            exact.append(key)
            continue
        require(left.keys().isdisjoint(right), "ambiguous column in promoted join comparison")
        args = [Scalar({"kind": "column", "column": name}, *schema[name])
                for name, schema in ((lkey, left), (rkey, right))]
        if mixed_time:
            # The predicates compare instants or durations in microseconds.
            # A staged join needs the conversion site and its failure mode.
            require(logical, "mixed temporal join keys require a materialized conversion after implementation selection")
            comparisons.append(_comparison("IsNotDistinctFrom" if null_safe else "==", args).expression)
            continue
        floating = True
        comparisons.extend(_floating_join_predicates(fields, args, null_safe, logical))
    return exact, comparisons, floating


def dependent_join(node, nodes, schemas, registry, subplans, allocate):
    """Evaluate scalar maps, filters and outer captures over each domain/body pair."""
    fields = node["fields"]
    keys(fields, {"dependencies"})
    domain, inner = node["children"]
    outer_schema = schemas[domain]
    parameters = {}
    for pair in array(fields["dependencies"]):
        keys(pair, {"outer", "domain"})
        parameter, value = string(pair["outer"]), string(pair["domain"])
        require(parameter in registry and parameter not in parameters and value in outer_schema,
                "invalid DependentJoin parameter binding")
        parameters[parameter] = value
    require(parameters, "DependentJoin needs a domain parameter")

    wrappers = []
    cursor = inner
    while nodes[cursor]["op"] in {"filter", "project", "outer_bind"}:
        op = nodes[cursor]
        if (cursor in subplans or not outer_schema.keys().isdisjoint(schemas[cursor])
                or (op["op"] == "project" and any(_has_relational_expression(c["expression"]) for c in op["columns"]))):
            break
        wrappers.append(cursor)
        cursor = op["input"]
    if nodes[cursor]["op"] not in {"scan", "empty_source"} or not outer_schema.keys().isdisjoint(schemas[cursor]):
        # A group/union/join in the open body needs a genuine per-row
        # invocation. In particular a global COUNT still returns one row when
        # that domain row finds no matching input.
        binds, seen, pending = [], set(), [inner]
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            op = nodes[current]
            if op["op"] == "outer_bind":
                domain_col = parameters.get(op["dependency"])
                require(domain_col is not None, "free capture is absent from the DependentJoin domain")
                binds.append({"bind": current, "domain": domain_col})
            if op["op"] == "lateral_apply":
                pending.append(op["left"])
            else:
                pending.extend(op[key] for key in ("input", "left", "right") if key in op)
                pending.extend(source["node"] for source in op.get("inputs", []))
        return {"op": "lateral_apply", "left": domain, "right": inner, "bindings": binds}, []
    current_schema = outer_schema | schemas[cursor]
    current = allocate({"op": "join", "left": domain, "right": cursor, "kind": "cross", "keys": [],
                        "predicate": {"kind": "literal", "type": "Bool", "value": True}}, current_schema)
    for wrapper in reversed(wrappers):
        op = nodes[wrapper]
        inner_schema = schemas[wrapper]
        require(outer_schema.keys().isdisjoint(inner_schema), "domain and body have overlapping output IUs")
        if op["op"] == "filter":
            result = {"op": "filter", "input": current, "predicate": op["predicate"]}
        elif op["op"] == "outer_bind":
            domain_col = parameters.get(op["dependency"])
            require(domain_col is not None and outer_schema[domain_col] == (op["type"], op["nullable"]),
                    "capture differs from its DependentJoin parameter")
            columns = [column(name, name) for name in current_schema]
            columns.append(column(op["output"], domain_col))
            result = {"op": "project", "input": current, "ordered": True, "columns": columns}
        else:
            result = {"op": "project", "input": current, "ordered": op["ordered"],
                      "columns": [*(column(name, name) for name in outer_schema), *op["columns"]]}
        current_schema = outer_schema | inner_schema
        current = allocate(result, current_schema)
    return {"op": "project", "input": current, "ordered": True,
            "columns": [column(name, name) for name in current_schema]}, wrappers


def _has_relational_expression(value):
    if isinstance(value, dict):
        return (value.get("kind", "").startswith("window_")
                or any(_has_relational_expression(child) for child in value.values()))
    return isinstance(value, list) and any(_has_relational_expression(child) for child in value)


def sort_order(native, source, *, merge=False):
    result = []
    for key in array(native):
        keys(key, {"column", "ascending", "nulls_first"}, {"comparison"} if merge else ())
        nulls_first = boolean(key["nulls_first"])
        ascending = boolean(key["ascending"])
        # Native Sort, WideSort, DQ Merge and the rank comparator all pass
        # only the direction. Execution routes already record the effect.
        if merge:
            require(nulls_first == ascending, "native Merge NULL placement disagrees with direction")
        name = string(key["column"])
        require(name in source, "sort column is absent from input")
        order = {"column": name, "ascending": ascending, "nulls_first": ascending}
        if comparison := FLOAT_ORDER_COMPARISON.get(source[name][0]):
            order["comparison"] = comparison
        # Older native captures tagged Double keys in the exporter.
        if "comparison" in key:
            require(string(key["comparison"]) == order.get("comparison"),
                    "native Merge comparison disagrees with producer column type")
        result.append(order)
    return result


def bindings(items):
    result = {}
    for item in array(items):
        keys(item, {"id", "value"})
        key = string(item["id"])
        require(key not in result, "duplicate native IU binding")
        result[key] = string(item["value"])
    return result


def replicate(node, source, registry):
    fields = node["fields"]
    keys(fields, {"index", "rebindings"})
    index = uint(fields["index"])
    renamed = bindings(fields["rebindings"])
    require(renamed.keys() <= registry.keys() and set(renamed.values()) <= registry.keys(),
            "unknown Replicate IU")
    if index == 0:
        require(not renamed, "primary Replicate must preserve identity")
        columns = [column(name, name) for name in source]
    else:
        # Retired source IDs can remain assigned. Only current inputs produce columns.
        require(source.keys() <= renamed.keys(), "Replicate has an unmaterialized input binding")
        require(renamed.keys().isdisjoint(renamed.values()) and len(set(renamed.values())) == len(renamed),
                "Replicate bindings must have fresh distinct port IDs")
        columns = [column(renamed[name], name) for name in source]
    return {"op": "project", "input": node["children"][0], "columns": columns, "ordered": True}


def infer_row(node, sources, registry):
    """Shapes determined by inputs alone, between optimizer type passes."""
    kind, fields = node["kind"], node["fields"]
    if kind == "Replicate":
        mapping = replicate(node, sources[0], registry)
        return {c["output"]: sources[0][c["expression"]["column"]] for c in mapping["columns"]}
    if kind == "DependentJoin":
        return sources[1] | sources[0]
    if kind == "UnionAll":
        result = {}
        for item in array(fields["columns"]):
            output, inputs = string(item["output"]), array(item["inputs"])
            require(output not in result and len(inputs) == len(sources), "invalid untyped UnionAll mapping")
            signatures = {source[string(name)] for source, name in zip(sources, inputs)}
            require(len(signatures) == 1, "untyped UnionAll branches disagree on column type or nullability")
            result[output], = signatures
        return result
    if kind == "Join":
        left, right = sources
        join = fields["join_kind"]
        if join == "LeftMark":
            mark = string(fields.get("mark_output"))
            require(mark in registry and mark not in left and mark not in right, "mark join requires a fresh output IU")
            return left | {mark: ("Bool", True)}
        if join in {"LeftSemi", "LeftOnly"}:
            return dict(left)
        if join in {"RightSemi", "RightOnly"}:
            return dict(right)
        if join in {"Left", "Full", "Exclusion"}:
            right = {name: (t, True) for name, (t, _) in right.items()}
        if join in {"Right", "Full", "Exclusion"}:
            left = {name: (t, True) for name, (t, _) in left.items()}
        return left | right
    if kind == "Window":
        result = dict(sources[0])
        for projection in window(node, sources[0])["columns"]:
            expr, output = projection["expression"], projection["output"]
            if expr["kind"] == "column":
                continue
            require(expr["kind"] in {"literal", "window_rank", "window_row_number"} | WINDOW_PARTITION_KINDS,
                    "untyped Window lacks an independent result rule for this frame")
            require(output not in result, "duplicate Window output IU")
            result[output] = expr["type"], expr.get("nullable", False)
        return result
    if kind == "Aggregate" and not fields["distinct_all"]:
        result = {name: sources[0][name] for name in fields["keys"]}
        for trait in fields["traits"]:
            name = trait["function"]
            source_type, nullable = sources[0][trait["input"]]
            if name == "count":
                signature = ("Uint64", False)
            elif name == "avg":
                require(fields["phase"] == "Undefined" and trait["unwrap"] is False
                        and (trait["distinct"] is False or source_type == "Double")
                        and (source_type in INTEGER_TYPES or source_type == "Double" or is_decimal_type(source_type)),
                        "untyped avg needs an ordinary logical integer, Double or Decimal input")
                signature = ("Double" if source_type in INTEGER_TYPES else source_type, nullable or not fields["keys"])
            elif name == "sum":
                # Final SUM can merge partial COUNTs, with a different
                # empty-input rule. Only infer the original logical SUM.
                result_type = "Double" if source_type == "Double" else sum_result_type(source_type)
                require(result_type is not None and fields["phase"] == "Undefined" and trait["unwrap"] is False,
                        "untyped sum needs a supported logical input without Unwrap")
                signature = (result_type, nullable or not fields["keys"])
            else:
                require(name in {"min", "max"}, f"untyped {name} has no independent result rule")
                signature = (source_type, nullable or (not fields["keys"] and fields["phase"] != "Intermediate"))
            require(trait["output"] not in result, "duplicate aggregate IU")
            result[trait["output"]] = signature
        return result
    require(False, f"untyped {kind} has no independent output schema rule")


def packed_root(node, operators):
    fields = node["fields"]
    keys(fields, {"tree_root", "tree_nodes"})
    root = string(fields["tree_root"])
    packed = [string(item) for item in array(fields["tree_nodes"])]
    members = set(packed)
    require(packed and packed[-1] == root and len(members) == len(packed) and members <= operators.keys(),
            "inconsistent CBOTree membership")
    seen = set()
    referenced = set()
    boundary = []
    for member in packed:
        for child in operators[member]["children"]:
            if child in members:
                require(child in seen, "CBOTree nodes are out of topological order")
                referenced.add(child)
            else:
                boundary.append(child)
        seen.add(member)
    require(referenced == members - {root} and boundary == node["children"],
            "CBOTree boundary differs from the packed tree")
    return root


def grouping_sets(node, template, input_schema, template_schema, output_schema, allocate):
    """Each grouping set aggregates the template's input, including repeated sets."""
    fields = node["fields"]
    keys(fields, {"sets", "columns", "indicators"})
    require(template["op"] == "aggregate" and template["phase"] == "undefined" and not template["distinct_all"],
            "GroupingSets needs an ordinary logical Aggregate template")
    mappings, indicators = bindings(fields["columns"]), bindings(fields["indicators"])
    outputs = [*mappings, *indicators]
    # COUNT(*) can discard every output while observing every group.
    require(mappings.keys().isdisjoint(indicators) and set(outputs) == output_schema.keys()
            and set(outputs).isdisjoint(template_schema), "GroupingSets requires fresh output IUs")
    template_keys = set(template["keys"])
    require(set(mappings.values()) <= template_schema.keys() and set(indicators.values()) <= template_keys,
            "GroupingSets references an unknown template column")
    sets = array(fields["sets"])
    require(sets and len(sets) * max(1, len(outputs) + len(template_schema)) <= MAX_REFERENCES,
            "empty or oversized GroupingSets expansion")
    groups = []
    for members in sets:
        group = set(array(members))
        require(len(group) == len(members) and group <= template_keys, "invalid grouping set")
        groups.append(group)
    omitted = template_keys - template_keys.intersection(*groups)
    can_be_empty = any(not group for group in groups)
    scalar_aggregates = set()
    for trait in template["aggregates"]:
        is_value = trait["function"] != "count"
        nullable = is_value and (input_schema[trait["input"]][1] or not template_keys)
        require(trait["nullable"] == nullable, "inconsistent GroupingSets template trait nullability")
        if is_value:
            scalar_aggregates.add(trait["output"])
    for target, source in mappings.items():
        name, nullable = template_schema[source]
        nullable = nullable or source in omitted or (can_be_empty and source in scalar_aggregates)
        require(output_schema[target] == (name, nullable), "GroupingSets output annotation differs from grouping sets")
    branches = []
    for group in groups:
        traits = []
        schema = {name: input_schema[name] for name in group}
        for trait in template["aggregates"]:
            require(trait["function"] in {"count", "min", "max", "sum", "avg"} and not trait["unwrap"],
                    "unsupported GroupingSets trait")
            source_nullable = input_schema[trait["input"]][1]
            nullable = trait["function"] != "count" and (source_nullable or not group)
            traits.append({**trait, "nullable": nullable})
            schema[trait["output"]] = trait["type"], nullable
        # Each () gets its own scalar aggregate, even without result traits.
        # Keep its input here so errors remain observable.
        aggregate = allocate({**template, "keys": [k for k in template["keys"] if k in group], "aggregates": traits}, schema)
        columns = []
        for target, source in mappings.items():
            name, nullable = output_schema[target]
            require(name == template_schema[source][0], "GroupingSets output type differs from template")
            if source not in schema:
                require(nullable, "missing grouping key must be nullable")
                expression = {"kind": "null", "type": name}
            else:
                expression = {"kind": "column", "column": source}
                if nullable and not schema[source][1]:
                    expression = _just("Just", [Scalar(expression, name, False)]).expression
            columns.append({"output": target, "expression": expression})
        for target, key in indicators.items():
            columns.append({"output": target, "expression": {"kind": "literal", "type": "Uint64", "value": int(key not in group)}})
        projection = {"op": "project", "ordered": False, "input": aggregate, "columns": columns}
        if len(sets) == 1:
            return projection
        branch = allocate(projection, output_schema)
        branches.append({"node": branch, "columns": outputs})
    return {"op": "union_all", "ordered": False, "inputs": branches, "output": outputs}


def window_specification(node, source):
    fields = node["fields"]
    keys(fields, {"frame", "order", "partition", "functions"})
    frame = fields["frame"]
    keys(frame, {"type", "begin", "begin_value", "end", "end_value"})
    require(frame["type"] in {"Rows", "Range", "Groups"}, "unknown window frame type")
    bounds = {"UnboundedPreceding", "Preceding", "CurrentRow", "Following", "UnboundedFollowing"}
    for side in ("begin", "end"):
        require(frame[side] in bounds and uint(frame[f"{side}_value"]) < 1 << 64, "invalid window frame bound")
    order = sort_order(fields["order"], source)
    partition = [string(i) for i in array(fields["partition"])]
    require(len(set(partition)) == len(partition) and set(partition) <= source.keys(), "invalid partition keys")
    functions = array(fields["functions"])
    require(functions, "empty Window")
    return frame, order, partition, functions


def _moving_frame(frame):
    require(frame["begin"] != "UnboundedFollowing" and frame["end"] != "UnboundedPreceding",
            "invalid unbounded window endpoint")

    def distance(side):
        if frame[side].startswith("Unbounded"):
            return None
        if frame[side] == "CurrentRow":
            return 0
        value = frame[side + "_value"]
        return -value if frame[side] == "Preceding" else value

    extent = WindowFrame(frame["type"].lower(), distance("begin"), distance("end"))
    require(extent.valid(), "invalid moving frame or offset")
    return extent


def window(node, source, *, staged=False, explicit_rows=False):
    frame, order, partition, functions = window_specification(node, source)
    has_number = any(f["kind"] == "Native" and f["function"] == "rownumber" for f in functions)
    full = frame["begin"] == "UnboundedPreceding" and frame["end"] == "UnboundedFollowing"
    explicit_frame = explicit_rows and frame["type"] in {"Rows", "Range"}
    moving = _moving_frame(frame) if explicit_frame and order and not full else None
    rankings = {"rank": "window_rank", "rownumber": "window_row_number"}
    if explicit_rows:
        rankings["denserank"] = "window_dense_rank"
    rank_index = 0
    columns = [column(name, name) for name in source]
    for index, item in enumerate(functions):
        keys(item, {"output", "kind", "function", "arguments"})
        args = array(item["arguments"])
        function = item["function"]
        if item["kind"] == "Native" and function in rankings:
            require(not args, f"{function} requires a zero-argument ranking function")
            # YDB rank compares all ordering keys for peer equality regardless of its frame.
            expression = ({"kind": rankings[function], "window_name": f"native_rank_{node['id']}",
                           "execution_order": index if moving else rank_index, "partition_by": partition, "order_by": order,
                           "frame": "rows_unbounded_preceding_current_row", "type": "Uint64", "nullable": False}
                          if order or has_number else {"kind": "literal", "type": "Uint64", "value": 1})
            rank_index += 1
        elif moving and item["kind"] == "Aggregate":
            require(len(args) == 1 and string(args[0]) in source, "expected one moving window argument")
            result = moving.result_type(function, *source[args[0]])
            require(result is not None, "unsupported moving window aggregate or argument type")
            expression = {"kind": "window_frame_" + function, "input": args[0],
                          "window_name": node["id"], "execution_order": index, "partition_by": partition,
                          "order_by": order, "type": result[0], "nullable": result[1],
                          "frame": {"unit": moving.unit, "start": moving.start, "end": moving.end}}
        else:
            require(item["kind"] == "Aggregate" and len(args) == 1 and frame["begin"] == "UnboundedPreceding",
                    "unsupported aggregate window")
            expression = {"input": string(args[0]), "type": "Decimal(35,2)", "nullable": True}
            if full and (not order or explicit_frame):
                require(expression["input"] in source, "unknown window aggregate argument")
                dtype, nullable = source[expression["input"]]
                result = partition_reduction_type(function, dtype, nullable, explicit_frame=explicit_frame)
                require(result is not None, "unsupported whole-partition window aggregate or argument type")
                result_type, nullable = result
                keys_value = partition[0] if function == "sum" and len(partition) == 1 else partition
                expression.update(kind=f"window_{function}", type=result_type, nullable=nullable, partition_by=keys_value)
            else:
                require(frame["type"] == "Rows" and (frame["end"] == "CurrentRow" or
                        frame["end"] == "Following" and not frame["end_value"]) and function in {"sum", "max"}
                        and len(partition) == len(order) == 1,
                        "unsupported running window frame or order")
                expression.update(kind=f"window_rows_{function}", window_name=node["id"], execution_order=index,
                                  partition_by=partition, order_by=order, frame="rows_unbounded_preceding_current_row")
        columns.append({"output": string(item["output"]), "expression": expression})
    operation = "logical_window" if order or has_number or any(item["kind"] == "Aggregate" for item in functions) else "project"
    if staged and not explicit_rows:
        # ROW_NUMBER and a running frame both depend on internal peer order.
        # Keep the Window boundary so the verifier checks its consumers.
        running = any(c["expression"]["kind"].startswith("window_rows_") for c in columns)
        operation = "logical_window" if running or has_number else "project"
    return {"op": operation, "input": node["children"][0], "columns": columns, "ordered": False}
