"""Reconstruct typed scalar, IN and EXISTS bindings from the native registry."""

from .archive import array, boolean, keys, require, string, uint


class Subplans:
    def __init__(self, archive, row_type):
        self.descriptors = {}
        self.types = {}
        self.lookup = {}
        self.undeclared_in_types = set()
        self.roots = []
        for entry in array(archive.raw["subplans"]):
            keys(entry, {"binding", "root", "kind", "tuple", "dependencies", "result"}, {"optional_result"})
            binding, root = string(entry["binding"]), string(entry["root"])
            require(binding in archive.registry and binding not in self.types and root in archive.operators,
                    "invalid subplan binding or root")
            native_kind = uint(entry["kind"])
            dependencies = [string(i) for i in array(entry["dependencies"])]
            require(native_kind <= 2, "unknown subplan kind")
            require(len(set(dependencies)) == len(dependencies) and set(dependencies) <= archive.registry.keys(),
                    "invalid subplan dependencies")
            kind = ("scalar", "in", "exists")[native_kind]
            require(kind == "in" or "optional_result" not in entry, "optional_result requires an IN subplan")
            descriptor = {"binding": binding, "root": root, "kind": kind, "dependencies": dependencies, "consumers": []}
            inputs = array(entry["tuple"])
            require(len(inputs) == (1 if kind == "in" else 0), "invalid subplan lookup tuple")
            result = entry["result"]
            if kind == "exists":
                require(result is None, "EXISTS has an unexpected result IU")
                descriptor["predicate"] = None
            else:
                scope = row_type(archive.operators[root]["type"])
                require(string(result) in scope, "subplan result is absent from its producer")
                name, nullable = scope[result]
                descriptor["output"] = {"column": result, "type": name, "nullable": nullable}
            self.types[binding] = (name, True) if kind == "scalar" else ("Bool", boolean(entry.get("optional_result", False)))
            descriptor["type"], descriptor["nullable"] = self.types[binding]
            if kind == "in":
                self.lookup[binding] = string(inputs[0])
                if "optional_result" not in entry:
                    self.undeclared_in_types.add(binding)
            self.roots.append(root)
            self.descriptors[binding] = descriptor

    def scope(self, source, argument, consumer):
        extras = argument.keys() - source.keys()
        require(not extras or consumer is not None, "subplan binding outside a Filter or Map")
        require(extras <= self.types.keys() and source.keys().isdisjoint(self.types),
                "row argument contains an unknown or shadowed binding")
        for binding in sorted(extras):
            descriptor = self.descriptors[binding]
            if binding in self.undeclared_in_types:
                # Older archives recorded only the consumer's type annotation.
                self.undeclared_in_types.remove(binding)
                require(argument[binding][0] == "Bool", "IN binding must be Boolean")
                self.types[binding] = argument[binding]
                descriptor["nullable"] = argument[binding][1]
            require(argument[binding] == self.types[binding], "subplan binding annotation differs")
            if consumer not in descriptor["consumers"]:
                descriptor["consumers"].append(consumer)
            if binding in self.lookup:
                lookup = self.lookup[binding]
                require(lookup in source, "IN subplan lookup column missing")
                name, nullable = source[lookup]
                descriptor["lookup"] = {"column": lookup, "type": name, "nullable": nullable}
        return source | {binding: self.types[binding] for binding in extras}

    def close_boolean(self, nodes, schemas):
        """Lift a row-local predicate when possible, or retain the parameterized body."""
        retired = set()
        consumers = {node for descriptor in self.descriptors.values() for node in descriptor["consumers"]}
        for binding, original in self.descriptors.items():
            if original["kind"] not in {"exists", "in"} or not original["dependencies"]:
                continue
            # Try lifting a row-local predicate without changing the registered
            # body until all its operators and aliases have been accounted for.
            lifted = dict(original)
            if "output" in lifted:
                lifted["output"] = dict(original["output"])
            removed = self._lift_predicate(lifted, nodes, schemas, consumers)
            if removed is None:
                original["bound_body"] = True
            else:
                self.descriptors[binding] = lifted
                retired.update(removed)
        return retired

    @staticmethod
    def _lift_predicate(descriptor, nodes, schemas, consumers):
        retired = set()
        kind = descriptor["kind"]
        label = "correlated " + kind.upper()
        require(len(descriptor["consumers"]) == 1, f"{label} needs one consumer")
        consumer = nodes[descriptor["consumers"][0]]
        require(consumer["op"] in {"filter", "project"}, f"unexpected {label} consumer")
        outer_schema = schemas[consumer["input"]]
        cursor = nodes[descriptor["root"]]
        while cursor["op"] == "project" or (kind == "exists" and _preserves_existence(cursor, schemas)):
            if cursor["id"] in consumers:
                return None
            if cursor["op"] != "project":
                retired.add(cursor["id"])
                cursor = nodes[cursor["input"]]
                continue
            output = descriptor["output"]["column"] if kind == "in" else None
            aliases = {}
            selected = None
            for c in cursor["columns"]:
                expr = c["expression"]
                require(c.keys() == {"output", "expression"}, f"{label} cannot discard a checked projection")
                if c["output"] == output and "element" not in descriptor:
                    selected = expr
                else:
                    if expr["kind"] not in {"column", "literal", "null"}:
                        return None
                if expr["kind"] == "column":
                    aliases[c["output"]] = expr["column"]
            if "element" in descriptor:
                if len(aliases) != len(cursor["columns"]):
                    return None
                descriptor["element"] = _rename_columns(descriptor["element"], aliases)
            elif kind == "in":
                require(selected is not None, "correlated IN output absent from projection")
                if selected["kind"] == "column":
                    descriptor["output"]["column"] = selected["column"]
                else:
                    descriptor["element"] = selected
            retired.add(cursor["id"])
            cursor = nodes[cursor["input"]]
        if cursor["op"] != "filter" or cursor["id"] in consumers:
            return None
        predicate = cursor["predicate"]
        retired.add(cursor["id"])
        cursor = nodes[cursor["input"]]
        renames = {}
        while cursor["op"] == "outer_bind":
            local, outer = cursor["output"], cursor["dependency"]
            require(local not in renames and outer_schema.get(outer) == (cursor["type"], cursor["nullable"]),
                    f"{label} capture type differs from its consumer")
            renames[local] = outer
            retired.add(cursor["id"])
            cursor = nodes[cursor["input"]]
        if (sorted(renames.values()) != sorted(descriptor["dependencies"])
                or not schemas[cursor["id"]].keys().isdisjoint(renames.values())):
            return None
        if "element" in descriptor:
            descriptor["element"] = _rename_columns(descriptor["element"], renames)
        elif kind == "in":
            output = descriptor["output"]
            column = output["column"]
            if column in renames:
                # SELECT outer.x contributes one copy of this invocation's
                # value per qualifying inner row, including zero copies.
                descriptor["element"] = {"kind": "column", "column": renames[column]}
            else:
                require(schemas[cursor["id"]].get(column) == (output["type"], output["nullable"]),
                        "correlated IN output must be an inner column or an outer binding")
        descriptor["predicate"] = _rename_columns(predicate, renames)
        descriptor["root"] = cursor["id"]
        return retired


def _preserves_existence(node, schemas):
    """True if this logical operator emits some row exactly when its input does."""
    if node.get("phase") != "undefined":
        return False
    op = node["op"]
    if op == "aggregate":
        keys = node["keys"]
        source = schemas[node["input"]]
        return (bool(keys) and len(set(keys)) == len(keys) and not node["aggregates"] and not node["distinct_all"]
                and all(key in source and source[key][0] != "Double" for key in keys)
                and schemas[node["id"]] == {key: source[key] for key in keys})
    if op == "limit":
        if node["offset"] is not None and node["offset"]["value"] != 0:
            return False
        count = node["count"]
    elif op == "sort":
        order = [key["column"] for key in node["order"]]
        if not order or len(order) != len(set(order)):
            return False
        count = node["limit"]
    else:
        return False
    # Native count/offset lowering accepts only closed Uint64 literals.
    return count is None or count["value"] > 0


def _rename_columns(value, renames):
    if isinstance(value, list):
        return [_rename_columns(item, renames) for item in value]
    if isinstance(value, dict):
        if value.get("kind") == "column":
            return {**value, "column": renames.get(value["column"], value["column"])}
        return {key: _rename_columns(item, renames) for key, item in value.items()}
    return value
