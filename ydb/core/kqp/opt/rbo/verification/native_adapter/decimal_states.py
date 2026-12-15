"""Recover AVG tuple types from their intermediate aggregate producers."""

from rbo_verifier import decimal
from rbo_verifier.types import INTEGER_TYPES

from .archive import require, unhex


def tuple_item(annotation):
    if annotation and annotation["kind"] == 8 and annotation["item"]["kind"] == 2:
        return annotation["item"]["text"]
    return None


def sum_type(logical):
    return "Double" if logical == "Double" else decimal.sum_type(logical)


def resolve_carriers(archive, scalar_type):
    # ComputeTypes can print the physical (sum, count) state even above Final.
    # The tuple loses the source integer type or Decimal precision. Recover
    # those only along the captured IU mappings to the intermediate producer.
    # The semantic IR then checks every consumer, producer, pad and use.
    operators = archive.operators
    resolved = {}
    pads = {}
    sources = {}

    def field(node, name):
        annotation = node["type"]
        require(annotation and annotation["kind"] == 5 and annotation["item"]["kind"] == 3,
                "AVG state requires a typed row")
        matches = [f["type"] for f in annotation["item"]["items"] if unhex(f["name_hex"]) == name]
        require(len(matches) == 1, "AVG state requires one typed IU")
        return matches[0]

    for final in operators.values():
        fields = final["fields"]
        if final["kind"] != "Aggregate" or fields.get("phase") != "Final":
            continue
        for trait in fields.get("traits", []):
            if trait.get("function") != "avg":
                continue
            output = trait["output"]
            annotation = field(final, output)
            # Even a scalar-annotated Decimal result can be fed by a padded
            # union containing physical tuple pads for the other AVG lanes.
            if (not tuple_item(annotation) and scalar_type(annotation)[0] != "Double"
                    and not any(operators[c]["kind"] == "UnionAll" for c in final["children"])):
                continue
            require(len(final["children"]) == 1, "Final AVG needs one input")
            pending = [(final["children"][0], trait["input"])]
            members = [(final["id"], output, field(final, output))]
            padding = []
            producers = []
            seen = set()
            while pending:
                node_id, name = pending.pop()
                require((node_id, name) not in seen, "shared AVG state branch")
                seen.add((node_id, name))
                node = operators[node_id]
                args = node["children"]
                spec = node["fields"]
                members.append((node_id, name, field(node, name)))
                if node["kind"] == "UnionAll":
                    matches = [c["inputs"] for c in spec.get("columns", []) if c["output"] == name]
                    require(len(matches) == 1 and len(matches[0]) == len(args), "invalid AVG union mapping")
                    pending.extend(zip(args, matches[0]))
                elif node["kind"] == "Map" and len(args) == 1:
                    defs = [d for d in spec.get("definitions", []) if d["output"] == name]
                    if not defs:
                        pending.append((args[0], name))
                        continue
                    require(len(defs) == 1, "ambiguous AVG state projection")
                    lam = archive.expressions[defs[0]["expression"]]
                    require(lam["kind"] == "Lambda" and len(lam["children"]) == 2, "invalid AVG state lambda")
                    body = archive.expressions[lam["children"][1]]
                    call = unhex(body["content_hex"])
                    if body["kind"] == "Callable" and call == "Just" and len(body["children"]) == 1:
                        body = archive.expressions[body["children"][0]]
                        call = unhex(body["content_hex"])
                        require(call == "Member", "AVG state Just must wrap a direct Member")
                    if body["kind"] == "Callable" and call == "Nothing":
                        padding.append((node_id, name))
                    else:
                        require(body["kind"] == "Callable" and call == "Member" and len(body["children"]) == 2,
                                "invalid AVG state projection")
                        member = archive.expressions[body["children"][1]]
                        require(member["kind"] == "Atom", "invalid AVG state member")
                        pending.append((args[0], unhex(member["content_hex"])))
                else:
                    require(node["kind"] == "Aggregate" and spec.get("phase") == "Intermediate" and len(args) == 1,
                            "AVG state requires an Intermediate AVG")
                    matches = [t for t in spec.get("traits", []) if t["output"] == name and t["function"] == "avg"]
                    require(len(matches) == 1, "invalid Intermediate AVG state producer")
                    producers.append(scalar_type(field(operators[args[0]], matches[0]["input"])))
            require(len(producers) == 1, "expected one AVG producer")
            logical, _ = producers[0]
            sources[final["id"], output] = producers[0]
            if logical in INTEGER_TYPES or logical == "Double":
                logical = "Double"
            else:
                require(decimal.is_type(logical), "expected an integer, Double or Decimal AVG producer")
            carrier = f"Tuple<{sum_type(logical)},Uint64>"
            for node_id, name, annotation in members:
                if tuple_item(annotation):
                    require(tuple_item(annotation) == carrier and annotation["text"] in
                            {f"Optional<{carrier}>", f"{carrier}?"}, "inconsistent AVG tuple type")
                    require(resolved.setdefault(node_id, {}).setdefault(name, logical) == logical, "conflicting AVG tuple types")
                else:
                    name, nullable = scalar_type(annotation)
                    require(name == logical and (logical == "Double" or nullable or not producers[0][1]),
                            "inconsistent logical AVG state")
            pads.update((key, logical) for key in padding)
    return resolved, pads, sources
