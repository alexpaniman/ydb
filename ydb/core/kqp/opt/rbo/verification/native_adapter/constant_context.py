"""Prove a local constant fold in its original native evaluation context."""

from rbo_verifier import smt
from rbo_verifier.ir import _infer_expr, _parse_expr
from rbo_verifier.scalar import Encoder

from .archive import load_archive, unhex
from .lower import Lowerer


# Every child of these callables is a value operand. In particular a type
# descriptor, UDF configuration, quoted program or member name is not a site
# where comparing the result of evaluating two data expressions is sufficient.
_VALUE_CALLS = {
    "And", "Or", "Not", "If", "Coalesce", "Exists", "Just", "==", "!=", "IsNotDistinctFrom", "<", "<=", ">", ">=",
    "+", "-", "*", "/", "DecimalAdd", "DecimalSub", "DecimalMul", "DecimalDiv",
}
_CONSTANT_CALLS = _VALUE_CALLS | {
    "Bool", "Int8", "Int16", "Int32", "Int64", "Uint8", "Uint16", "Uint32", "Uint64",
    "Date", "Datetime", "Timestamp", "Interval", "Decimal", "String", "Utf8", "SafeCast", "Nothing", "OptionalType", "DataType",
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
        elif name == "Map" and len(node["children"]) == 2:
            # The validated calendar lambda can only read its own TM argument.
            # The date and offset are the only remaining runtime inputs.
            _, day, offset = lowerer.udfs.calendar_shift_operands(*node["children"])
            pending.extend((day, offset))
        elif name in _CONSTANT_CALLS:
            pending.extend(node["children"])
        else:
            return None
    lowerer.scalar_budget = 0
    scalar = lowerer.scalar(root, None, {})
    expr = _parse_expr(scalar.expression, "closed native constant")
    inferred = _infer_expr(expr, {}, "closed native constant")
    if (inferred.name, inferred.nullable) != scalar.signature:
        return None
    # Admit only exact scalar kernels, with neither error nor abstract values.
    pending = [expr]
    while pending:
        item = pending.pop()
        if item.kind not in {"literal", "null", "if", "cast_decimal", "add", "sub", "mul", "div", "eq", "lt",
                             "lte", "gt", "gte", "and", "or", "not", "exists", "coalesce"} or item.result_type == "Double":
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
    """Both archives must have passed ordinary native lowering and validation."""
    skip = {"expressions", "operators"}
    if (not left.raw["logical_complete"] or left.raw["stage_graph_present"]
            or {k: v for k, v in left.raw.items() if k not in skip} != {k: v for k, v in right.raw.items() if k not in skip}
            or left.operators.keys() != right.operators.keys()):
        return False

    work = []
    for key, node in left.operators.items():
        other = right.operators[key]
        if (not node["complete"] or node["physical_properties_present"] or node["stage_id"] is not None
                or {k: v for k, v in node.items() if k not in {"expressions", "fields"}}
                != {k: v for k, v in other.items() if k not in {"expressions", "fields"}}):
            return False
        fields, roots = _operator_roots(node)
        other_fields, targets = _operator_roots(other)
        if fields != other_fields or roots.keys() != targets.keys():
            return False
        for role, (root, value_site) in roots.items():
            work.append((root, targets[role][0], value_site))
        # A field outside these executable lambdas can also reference an
        # expression (e.g. range points). Preserve its exact syntax.
        for ref in _strings(fields):
            if ref in left.expressions or ref in right.expressions:
                work.append((ref, ref, False))

    before, after = Lowerer(left), Lowerer(right)
    encoder = Encoder(smt.Script())
    seen = set()
    forward, reverse = {}, {}
    scopes = []
    while work:
        a, b, value_site = work.pop()
        if a is None or b is None:
            if a != b:
                return False
            continue
        if (a, b, value_site) in seen:
            continue
        seen.add((a, b, value_site))
        x, y = left.expressions.get(a), right.expressions.get(b)
        if x is None or y is None:
            return False
        same = (len(x["children"]) == len(y["children"])
                and {k: v for k, v in x.items() if k not in _LINKS} == {k: v for k, v in y.items() if k not in _LINKS})
        shared = forward.get(a, b) == b and reverse.get(b, a) == a
        if not same or not shared:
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
        work.append((x["result"], y["result"], False))
        call = unhex(x["content_hex"]) if value_site and x["kind"] == "Callable" else None
        for i, (cx, cy) in enumerate(zip(x["children"], y["children"])):
            if call == "SqlIn" and i == 0:
                try:
                    if _same_in_items(before, after, cx, cy, encoder):
                        continue
                except (ValueError, KeyError, TypeError):
                    pass
            operand = (call in _VALUE_CALLS or call == "SqlIn" and i == 1 or call == "Unwrap" and i == 0
                       or call == "Ensure" and i < 2 or value_site and x["kind"] == "Lambda" and i == 1)
            work.append((cx, cy, operand))
    return all((a is None and b is None) or (a in forward and forward[a] == b) for a, b in scopes)


def check_files(left, right, digests):
    # The native loader already hashed and validated the complete bytes for
    # both snapshots. Comparing their possible outcomes is reflexive even if
    # the common program is partial, unordered, or contains choices.
    if digests["before"] == digests["after"]:
        return "native_archive_identity"
    try:
        archives = [load_archive(path, with_digest=True) for path in (left, right)]
        if ([digest for _, digest in archives] == [digests["before"], digests["after"]]
                and proves_constant_context(archives[0][0], archives[1][0])):
            return "native_expression_congruence"
    except (OSError, ValueError, KeyError, TypeError, RecursionError):
        return None
    return None
