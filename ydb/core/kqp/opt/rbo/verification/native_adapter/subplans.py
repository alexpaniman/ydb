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
            require(native_kind <= 2 and (not dependencies or native_kind != 1),
                    "unsupported correlated IN or unknown subplan")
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

    def close_exists(self, nodes, schemas):
        """Move correlated Filter evaluation to the per-outer-row EXISTS predicate."""
        retired = set()
        for descriptor in self.descriptors.values():
            if descriptor["kind"] != "exists" or not descriptor["dependencies"]:
                continue
            require(len(descriptor["consumers"]) == 1, "correlated EXISTS needs one Filter consumer")
            consumer = nodes[descriptor["consumers"][0]]
            require(consumer["op"] == "filter", "correlated EXISTS consumer must be a Filter")
            outer_schema = schemas[consumer["input"]]
            cursor = nodes[descriptor["root"]]
            while cursor["op"] == "project":
                require(all(c["expression"]["kind"] == "column" for c in cursor["columns"]),
                        "correlated EXISTS projection must contain only column aliases")
                retired.add(cursor["id"])
                cursor = nodes[cursor["input"]]
            require(cursor["op"] == "filter", "correlated EXISTS requires a Filter over captured dependencies")
            predicate = cursor["predicate"]
            retired.add(cursor["id"])
            cursor = nodes[cursor["input"]]
            renames = {}
            while cursor["op"] == "outer_bind":
                local, outer = cursor["output"], cursor["dependency"]
                require(local not in renames and outer_schema.get(outer) == (cursor["type"], cursor["nullable"]),
                        "EXISTS capture type differs from its consumer")
                renames[local] = outer
                retired.add(cursor["id"])
                cursor = nodes[cursor["input"]]
            require(sorted(renames.values()) == sorted(descriptor["dependencies"])
                    and schemas[cursor["id"]].keys().isdisjoint(renames.values()),
                    "EXISTS captures disagree with registry or collide with inner columns")
            descriptor["predicate"] = _rename_columns(predicate, renames)
            descriptor["root"] = cursor["id"]
        return retired


def _rename_columns(value, renames):
    if isinstance(value, list):
        return [_rename_columns(item, renames) for item in value]
    if isinstance(value, dict):
        if value.get("kind") == "column":
            return {**value, "column": renames.get(value["column"], value["column"])}
        return {key: _rename_columns(item, renames) for key, item in value.items()}
    return value
