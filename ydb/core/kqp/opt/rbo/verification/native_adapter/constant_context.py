"""Prove a local constant fold in its original native evaluation context."""

from rbo_verifier.methods import Method
from rbo_verifier.native_context import ArchiveProof
from rbo_verifier import smt
from rbo_verifier.expression_types import infer_expression
from rbo_verifier.snapshot_reader import parse_expression
from rbo_verifier.scalar import Encoder
from rbo_verifier.types import FLOAT_TYPES

from .archive import MemberChecks, load_archive, unhex
from .lower import Lowerer
from .scalars import COMPARISON_CALLS
from . import reannotation


# Every child of these callables is a value operand. In particular a type
# descriptor, UDF configuration, quoted program or member name is not a site
# where comparing the result of evaluating two data expressions is sufficient.
_VALUE_CALLS = {
    "And", "Or", "Not", "If", "Coalesce", "Exists", "Just", *COMPARISON_CALLS,
    "+", "-", "*", "/", "%", "DecimalAdd", "DecimalSub", "DecimalMul", "DecimalDiv", "DecimalMod",
}
_CONSTANT_CALLS = _VALUE_CALLS | {
    "Bool", "Int8", "Int16", "Int32", "Int64", "Uint8", "Uint16", "Uint32", "Uint64",
    "Date", "Datetime", "Timestamp", "Interval", "Decimal", *FLOAT_TYPES, "String", "Utf8",
    "SafeCast", "Nothing", "OptionalType", "DataType",
}
_LINKS = {"id", "children", "dependency_scope", "result"}


def _closed_value(lowerer, root, encoder):
    nodes = lowerer.archive.expressions
    pending = [root]
    seen = set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        node = nodes[key]
        lowerer.safe(node, unordered=True)
        if (node["kind"] not in {"Atom", "Callable"} or any((node["dependency_scope"] or {}).values())
                or node["state"] not in {0, 3, 6}):
            return None
        if node["kind"] == "Atom":
            continue
        name = unhex(node["content_hex"])
        if name == "Apply":
            pending.extend(lowerer.udfs.application(key, "DateTime2.IntervalFromDays", ("Int32",), "Interval?", blocks=True))
        elif name in {"Map", "IfPresent"} and len(node["children"]) == (3 if name == "IfPresent" else 2):
            # The MakeDate lambda can only read its own TM argument.
            _, first, second = lowerer.udfs.calendar_operands(*node["children"])
            pending.extend((first, second))
        elif name in _CONSTANT_CALLS:
            pending.extend(node["children"])
        else:
            return None
    lowerer.scalar_budget = 0
    scalar = lowerer.scalar(root, None, {})
    expr = parse_expression(scalar.expression, "closed native constant")
    floating_literal = expr.kind == "literal" and scalar.type in FLOAT_TYPES and not scalar.nullable
    inferred = infer_expression(expr, {}, "closed native constant", binary64_mode=floating_literal)
    if (inferred.name, inferred.nullable) != scalar.signature:
        return None
    # Compare every result bit. The only arithmetic fold admitted here
    # is the correctly rounded quotient of two normal Double constants.
    if floating_literal:
        node = nodes[root]
        name = unhex(node["content_hex"])
        quotient = (scalar.type == "Double" and name == "/"
                    and all(unhex(nodes[k]["content_hex"]) == "Double" for k in node["children"]))
        if name != scalar.type and not quotient:
            return None
        return scalar.signature, smt.FALSE, scalar.expression["value"]["bits"]
    # Admit only exact scalar kernels, with neither error nor abstract values.
    pending = [expr]
    while pending:
        item = pending.pop()
        if item.kind not in {"literal", "null", "if", "cast_decimal", "add", "sub", "mul", "div", "rem", "eq", "lt",
                             "lte", "gt", "gte", "and", "or", "not", "exists", "coalesce"} or item.result_type in FLOAT_TYPES:
            return None
        pending.extend(item.args)
    value = encoder.evaluate(expr, {})
    return scalar.signature, value.is_null, None if value.is_null == smt.TRUE else value.value


def _same_in_items(before, after, a, b, encoder):
    """The first SqlIn operand can be a typed sequence of closed values."""
    x, y = before.archive.expressions[a], after.archive.expressions[b]
    # TypeComplete and ConstrComplete can describe the same fully typed
    # constant collection. Preserve populated constraints and runtime state.
    skip = {"children", "id", "state", "constraints_available", "dependency_scope"}
    for node in (x, y):
        if (node["kind"] != "List" and (node["kind"] != "Callable" or unhex(node["content_hex"]) != "AsList")
                or node["state"] not in {0, 3, 6} or node["constraints_text_hex"] or node["type"] is None
                or any((node["dependency_scope"] or {}).values())):
            return False
    before.safe(x)
    after.safe(y)
    if (len(x["children"]) != len(y["children"])
            or {k: v for k, v in x.items() if k not in skip} != {k: v for k, v in y.items() if k not in skip}):
        return False
    for cx, cy in zip(x["children"], y["children"]):
        first = _closed_value(before, cx, encoder)
        if first is None or first != _closed_value(after, cy, encoder):
            return False
    return True


def _strings(value):
    if isinstance(value, dict):
        for item in value.values():
            yield from _strings(item)
    elif isinstance(value, list):
        for item in value:
            yield from _strings(item)
    elif isinstance(value, str):
        yield value


def _operator_roots(node):
    fields = dict(node["fields"])
    roots = {(e["role"],): (e["root"], (node["kind"], e["role"]) == ("Filter", "predicate"))
             for e in node["expressions"]}
    if node["kind"] == "Root":
        # TOpRoot::Node records its original translation. Execution uses the
        # operator child and the ordered result columns.
        del roots[("source_root",)]
    if node["kind"] == "Map":
        fields["definitions"] = [dict(d) for d in fields["definitions"]]
        for i, d in enumerate(fields["definitions"]):
            roots["definition", i] = (d.pop("expression"), True)
    if node["kind"] == "Join":
        predicates = fields.pop("predicates")
        for i, predicate in enumerate(predicates):
            roots["predicate", i] = (predicate, True)
    return fields, roots


def proves_constant_context(left, right):
    """Both native interfaces must already be lowered and validated."""
    skip = {"expressions", "operators"}
    if (left.raw["stage_graph_present"]
            or not (left.raw["logical_complete"] or any("unstaged_properties" in n for n in left.operators.values()))
            or {k: v for k, v in left.raw.items() if k not in skip} != {k: v for k, v in right.raw.items() if k not in skip}
            or left.operators.keys() != right.operators.keys()):
        return False

    work = []
    changed_rows = False
    retyped = set()
    for key, node in left.operators.items():
        other = right.operators[key]
        # A reviewed unstaged join can remain opaque here. The exact property
        # record and the ports stay at the same site; only proved equal scalar
        # operands may change in the enclosing native program.
        retained = node["kind"] == "Join" and "unstaged_properties" in node
        if (node["stage_id"] is not None or (not retained and (not node["complete"] or node["physical_properties_present"]))
                or {k: v for k, v in node.items() if k not in {"expressions", "fields", "type"}}
                != {k: v for k, v in other.items() if k not in {"expressions", "fields", "type"}}):
            return False
        if node["type"] != other["type"]:
            if not reannotation.can_retype_operator(node, other):
                return False
            changed_rows = True
        fields, roots = _operator_roots(node)
        other_fields, targets = _operator_roots(other)
        if fields != other_fields or roots.keys() != targets.keys():
            return False
        for role, (root, value_site) in roots.items():
            typed = value_site or node["kind"] in {"Limit", "TopSort"} and role in {("count",), ("offset",), ("limit",)}
            work.append((root, targets[role][0], value_site, typed))
        # A field outside these executable lambdas can also reference an
        # expression (e.g. range points). Preserve its exact syntax.
        for ref in _strings(fields):
            if ref in left.expressions or ref in right.expressions:
                work.append((ref, ref, False, False))

    before, after = Lowerer(left), Lowerer(right)
    encoder = Encoder(smt.Script())
    seen = set()
    forward, reverse = {}, {}
    scopes = []
    while work:
        a, b, value_site, typed = work.pop()
        if a is None or b is None:
            if a != b:
                return False
            continue
        if (a, b, value_site, typed) in seen:
            continue
        seen.add((a, b, value_site, typed))
        x, y = left.expressions.get(a), right.expressions.get(b)
        if x is None or y is None:
            return False
        same = (len(x["children"]) == len(y["children"])
                and {k: v for k, v in x.items() if k not in _LINKS} == {k: v for k, v in y.items() if k not in _LINKS})
        shared = forward.get(a, b) == b and reverse.get(b, a) == a
        if (typed and not same and shared and len(x["children"]) == len(y["children"])
                and reannotation.can_retype_expression(x, y, x.keys() - _LINKS, _VALUE_CALLS)):
            retyped.add((a, b))
            same = True
        # Compare different spellings as typed values. The untyped atom
        # itself is never an independent constant-fold site.
        spelling_changed = (
            same and value_site and x["kind"] == "Callable" and unhex(x["content_hex"]) in FLOAT_TYPES
            and len(x["children"]) == 1
            and left.expressions[x["children"][0]]["content_hex"] != right.expressions[y["children"][0]]["content_hex"])
        if not same or not shared or spelling_changed:
            if not value_site:
                return False
            try:
                first = _closed_value(before, a, encoder)
                if first is None or first != _closed_value(after, b, encoder):
                    return False
            except (ValueError, KeyError, TypeError):
                return False
            continue
        forward[a], reverse[b] = b, a
        # The same enclosing lambda must own every retained bound occurrence.
        sx, sy = x["dependency_scope"], y["dependency_scope"]
        if (sx is None) != (sy is None):
            return False
        if sx is not None:
            scopes.extend((sx[k], sy[k]) for k in ("outer", "inner"))
        work.append((x["result"], y["result"], False, False))
        name = unhex(x["content_hex"]) if (value_site or typed) and x["kind"] == "Callable" else None
        call = name if value_site else None
        for i, (cx, cy) in enumerate(zip(x["children"], y["children"])):
            if call == "SqlIn" and i == 0:
                try:
                    if _same_in_items(before, after, cx, cy, encoder):
                        continue
                except (ValueError, KeyError, TypeError):
                    pass
            operand = (call in _VALUE_CALLS or call == "SqlIn" and i == 1 or call == "Unwrap" and i == 0
                       or call == "Ensure" and i < 2 or value_site and x["kind"] == "Lambda" and i == 1)
            typed_child = typed and (x["kind"] in {"Lambda", "Arguments"} or name in _CONSTANT_CALLS
                                     or name == "Member" or operand)
            work.append((cx, cy, operand, typed_child))
    if not all((a is None and b is None) or (a in forward and forward[a] == b) for a, b in scopes):
        return False
    return not (changed_rows or retyped) or reannotation.checked_pair(left, right, retyped)


def check_files(left, right, digests) -> ArchiveProof | None:
    # The native loader already hashed and validated the complete bytes for
    # both snapshots. Comparing their possible outcomes is reflexive even if
    # the common program is partial, unordered, or contains choices.
    if digests["before"] == digests["after"]:
        return ArchiveProof(Method.ARCHIVE_IDENTITY, digests["before"], digests["after"])
    try:
        checks = MemberChecks()
        archives = [load_archive(path, with_digest=True, share_types=True, checks=checks) for path in (left, right)]
        if ([digest for _, digest in archives] == [digests["before"], digests["after"]]
                and proves_constant_context(archives[0][0], archives[1][0])):
            return ArchiveProof(Method.NATIVE_EXPRESSION, archives[0][1], archives[1][1])
    except (OSError, ValueError, KeyError, TypeError, RecursionError):
        return None
    return None
