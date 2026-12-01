"""Logical operators whose implementations reuse semantic projections."""

from .archive import MAX_REFERENCES, array, boolean, keys, require, string, uint
from .scalars import Scalar, _just


def column(output, source):
    return {"output": output, "expression": {"kind": "column", "column": source}}


def sort_order(native):
    result = []
    for key in array(native):
        keys(key, {"column", "ascending", "nulls_first"})
        boolean(key["nulls_first"])
        ascending = boolean(key["ascending"])
        # Native Sort, WideSort and the rank comparator pass only the direction.
        result.append({"column": string(key["column"]), "ascending": ascending, "nulls_first": ascending})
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
    require(outputs and mappings.keys().isdisjoint(indicators) and set(outputs) == output_schema.keys()
            and set(outputs).isdisjoint(template_schema), "GroupingSets requires fresh output IUs")
    template_keys = set(template["keys"])
    require(set(mappings.values()) <= template_schema.keys() and set(indicators.values()) <= template_keys,
            "GroupingSets references an unknown template column")
    sets = array(fields["sets"])
    require(sets and len(sets) * (len(outputs) + len(template_schema)) <= MAX_REFERENCES,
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
        require(traits or group, "empty grouping set needs an aggregate")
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


def window(node, source):
    fields = node["fields"]
    keys(fields, {"frame", "order", "partition", "functions"})
    frame = fields["frame"]
    keys(frame, {"type", "begin", "begin_value", "end", "end_value"})
    require(frame["type"] in {"Rows", "Range", "Groups"}, "unknown window frame type")
    bounds = {"UnboundedPreceding", "Preceding", "CurrentRow", "Following", "UnboundedFollowing"}
    for side in ("begin", "end"):
        require(frame[side] in bounds and uint(frame[f"{side}_value"]) < 1 << 64, "invalid window frame bound")
    order = sort_order(fields["order"])
    partition = [string(i) for i in array(fields["partition"])]
    require(len(set(partition)) == len(partition) and set(partition) <= source.keys(), "invalid partition keys")
    functions = array(fields["functions"])
    require(functions, "empty Window")
    columns = [column(name, name) for name in source]
    for index, item in enumerate(functions):
        keys(item, {"output", "kind", "function", "arguments"})
        args = array(item["arguments"])
        function = item["function"]
        if item["kind"] == "Native" and function == "rank":
            require(not args, "rank cannot have arguments")
            # YDB rank compares all ordering keys for peer equality regardless of its frame.
            expression = ({"kind": "window_rank", "window_name": f"native_rank_{node['id']}",
                           "execution_order": index, "partition_by": partition, "order_by": order,
                           "frame": "rows_unbounded_preceding_current_row", "type": "Uint64", "nullable": False}
                          if order else {"kind": "literal", "type": "Uint64", "value": 1})
        else:
            require(item["kind"] == "Aggregate" and function in {"sum", "avg"} and len(args) == 1
                    and not order and frame["type"] in {"Rows", "Range"} and frame["begin"] == "UnboundedPreceding"
                    and frame["end"] == "UnboundedFollowing", "unsupported window function or frame")
            require(partition and (function == "avg" or len(partition) == 1), "unsupported window partition")
            expression = {"kind": f"window_{function}", "input": string(args[0]),
                          "partition_by": partition[0] if function == "sum" else partition,
                          "type": "Decimal(35,2)", "nullable": True}
        columns.append({"output": string(item["output"]), "expression": expression})
    return {"op": "project", "input": node["children"][0], "columns": columns, "ordered": False}
