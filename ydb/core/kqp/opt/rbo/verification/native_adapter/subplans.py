"""Reconstruct typed scalar, IN and EXISTS bindings from the native registry."""

from .archive import array, keys, require, string, uint


class Subplans:
    def __init__(self, archive, row_type):
        self.descriptors = {}
        self.types = {}
        self.lookup = {}
        self.roots = []
        for entry in array(archive.raw["subplans"]):
            keys(entry, {"binding", "root", "kind", "tuple", "dependencies", "result"})
            binding, root = string(entry["binding"]), string(entry["root"])
            require(binding in archive.registry and binding not in self.types and root in archive.operators,
                    "invalid subplan binding or root")
            native_kind = uint(entry["kind"])
            dependencies = [string(i) for i in array(entry["dependencies"])]
            require(native_kind <= 2 and (not dependencies or native_kind == 0),
                    "unsupported correlated Boolean or unknown subplan")
            require(len(set(dependencies)) == len(dependencies) and set(dependencies) <= archive.registry.keys(),
                    "invalid subplan dependencies")
            kind = ("scalar", "in", "exists")[native_kind]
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
            self.types[binding] = (name, True) if kind == "scalar" else ("Bool", False)
            descriptor["type"], descriptor["nullable"] = self.types[binding]
            if kind == "in":
                self.lookup[binding] = string(inputs[0])
            self.roots.append(root)
            self.descriptors[binding] = descriptor

    def scope(self, source, argument, consumer):
        extras = argument.keys() - source.keys()
        require(not extras or consumer is not None, "subplan binding outside a Filter or Map")
        require(extras <= self.types.keys() and source.keys().isdisjoint(self.types),
                "row argument contains an unknown or shadowed binding")
        for binding in sorted(extras):
            descriptor = self.descriptors[binding]
            require(argument[binding] == self.types[binding], "subplan binding annotation differs")
            if consumer not in descriptor["consumers"]:
                descriptor["consumers"].append(consumer)
            if binding in self.lookup:
                lookup = self.lookup[binding]
                require(lookup in source, "IN subplan lookup column missing")
                name, nullable = source[lookup]
                descriptor["lookup"] = {"column": lookup, "type": name, "nullable": nullable}
        return source | {binding: self.types[binding] for binding in extras}
