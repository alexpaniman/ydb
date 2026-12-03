"""Validate type-pass differences inside a structurally matched logical program."""

from collections import defaultdict

from .archive import require, unhex
from .lower import Lowerer


def compatible_structs(left, right):
    """Shared fields must keep their exact native type; row members are named."""
    if left is None or right is None:
        return True
    if left["kind"] != 3 or right["kind"] != 3:
        return False
    a, b = ({i["name_hex"]: i["type"] for i in row["items"]} for row in (left, right))
    return a.keys() != b.keys() and all(a[k] == b[k] for k in a.keys() & b.keys())


def can_retype_operator(node, other):
    kind = node["kind"]
    left, right = node["type"], other["type"]
    if kind in {"Map", "Filter", "Limit", "Sort", "TopSort"}:
        # Lowerer derives these rows from the child and the Map definitions.
        # A recorded prefix may omit some pass-through input columns.
        return all(s is None or s["kind"] == 5 for s in (left, right)) and compatible_structs(
            left and left["item"], right and right["item"])
    # The unannotated side must derive the entire row from its inputs.
    return (kind in {"Join", "DependentJoin", "Replicate", "UnionAll", "Aggregate"}
            and (left is None or right is None))


def can_retype_expression(x, y, common_keys, value_calls):
    if (x["kind"] != y["kind"] or x["type"] == y["type"]
            or any(n["state"] not in (0, 3) or n["constraints_available"] or n["has_result"]
                   or n["has_side_effects"] or n["position_aware"] or not n["cse_safe"] for n in (x, y))):
        return False
    kind = x["kind"]
    skip = {"type", "state"}
    if kind == "Argument":
        if not compatible_structs(x["type"], y["type"]):
            return False
        # The single-argument row lambda must also pass Lowerer.lambda_body.
        skip.add("argument_index")
    elif x["type"] is not None and y["type"] is not None:
        return False
    if kind in {"Atom", "Arguments"}:
        annotation = x["type"] or y["type"]
        if (annotation["kind"], annotation["text"]) != (1, "Unit"):
            return False
    elif kind == "Callable":
        name = unhex(x["content_hex"])
        if name not in value_calls and name not in {"Member", "SafeCast"}:
            return False
        if name == "==":
            # The type pass marks equality commutative. Operand order in the
            # native DAG is still compared, as are both evaluation contexts.
            skip.add("unordered_children")
    elif kind not in {"Argument", "Lambda"}:
        return False
    return all(x.get(k) == y.get(k) for k in common_keys - skip)


class CheckedTypes(Lowerer):
    """Observe actual type checks at the sites whose metadata changed."""

    def __init__(self, archive, sites):
        super().__init__(archive)
        self.sites = sites
        self.signatures = defaultdict(set)
        self.members = defaultdict(set)

    def atom(self, node_id):
        value = super().atom(node_id)
        if node_id in self.sites:
            self.signatures[node_id].add(("atom", value))
        return value

    def lambda_body(self, root):
        node, argument, body = super().lambda_body(root)
        parameters = node["children"][0]
        if parameters in self.sites:
            self.signatures[parameters].add(("parameters", 1))
        if argument["id"] in self.sites:
            # Whole-row uses would observe the shape itself. Require every
            # use to read a named member; scalar() records its resolved type.
            names = frozenset(name for name, _ in self.row_members(body, argument["id"]))
            self.signatures[argument["id"]].add(("row", names))
        return node, argument, body

    def scalar(self, node_id, row_argument, *args, **kwargs):
        result = super().scalar(node_id, row_argument, *args, **kwargs)
        if node_id in self.sites:
            self.signatures[node_id].add(result.signature)
        if row_argument in self.sites:
            node = self.archive.expressions[node_id]
            if node["kind"] == "Callable" and unhex(node["content_hex"]) == "Member" and node["children"][0] == row_argument:
                self.members[row_argument].add((self.atom(node["children"][1]), result.signature))
        return result

    def expression(self, root, *args, **kwargs):
        result = super().expression(root, *args, **kwargs)
        if root in self.sites:
            self.signatures[root].add(result.signature)
        return result

    def check(self):
        self.run(parsed=True)
        for key in self.sites:
            require(len(self.signatures[key]) == 1, "retyped site needs one independently checked signature")
            if self.archive.expressions[key]["kind"] == "Argument":
                kind, reads = next(iter(self.signatures[key]))
                members = self.members[key]
                require(kind == "row" and len(members) == len(reads) and {n for n, _ in members} == reads,
                        "missing or ambiguous type for a retyped row member")


def checked_pair(left, right, sites):
    try:
        a = CheckedTypes(left, {x for x, _ in sites})
        b = CheckedTypes(right, {y for _, y in sites})
        a.check()
        b.check()
        return (a.schemas == b.schemas and a.tuple_outputs == b.tuple_outputs
                and all(a.signatures[x] == b.signatures[y] and a.members[x] == b.members[y] for x, y in sites))
    except (ValueError, KeyError, TypeError, RecursionError):
        return False
