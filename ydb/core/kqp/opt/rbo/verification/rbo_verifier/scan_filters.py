"""Local bounds for stored rows that survive filters before a reduction."""

from dataclasses import replace

from .bounds import TableRowBounds
from .predicate_facts import integer_comparison_interval
from .types import ordinary_integer_comparison_compatible


def stored_filter(expr, aliases, columns):
    """Translate only the logical atoms used by the window filter analysis.

    An unrecognized expression is an unrestricted alternative, even when
    negated. Only a direct alias can name the original stored integer.
    """
    op = expr.kind
    if op == "column" and expr.column in aliases:
        name = aliases[expr.column]
        column = columns[name]
        return "stored", name, (column.type, column.nullable)
    if op == "literal":
        return "literal", expr.result_type, expr.value
    if op == "not":
        return "not", stored_filter(expr.args[0], aliases, columns)
    if op in {"and", "or"}:
        return op, tuple(stored_filter(a, aliases, columns) for a in expr.args)
    if op in {"eq", "lt", "lte", "gt", "gte"}:
        return op, expr.null_safe, *(stored_filter(a, aliases, columns) for a in expr.args)
    return ("unknown",)


def _intersect(ranges, other):
    for column, (low, end) in other.items():
        old_low, old_end = ranges.get(column, (low, end))
        ranges[column] = max(low, old_low), min(end, old_end)


def _required_ranges(term, truth=True):
    """Necessary, half-open ranges when the predicate is SQL TRUE (or FALSE).

    Every retained column must also be present. Neither outcome of an
    ordinary comparison is possible if its integer operand is NULL.
    """
    op = term[0]
    if op == "not":
        return _required_ranges(term[1], not truth)
    if op in {"and", "or"}:
        every = (op == "and") == truth
        parts = (_required_ranges(arg, truth) for arg in term[1])
        known = next(parts, {})
        for part in parts:
            if every:
                _intersect(known, part)
            else:
                # Any one alternative suffices. Keep only facts common
                # to every alternative and include gaps between ranges.
                known = {c: (min(known[c][0], part[c][0]), max(known[c][1], part[c][1]))
                         for c in known.keys() & part.keys()}
                if not known:
                    break
        return known
    if op not in {"eq", "lt", "lte", "gt", "gte"} or term[1]:
        return {}  # Includes NULL-safe comparisons.
    if not truth:
        if op == "eq":
            return {}  # A hole need not narrow the interval.
        op = {"lt": "gte", "lte": "gt", "gt": "lte", "gte": "lt"}[op]
    left, right = term[2:]
    reverse = left[0] == "literal"
    field, literal = (right, left) if reverse else (left, right)
    if field[0] != "stored" or literal[0] != "literal" or type(literal[2]) is not int:
        return {}
    dtype = field[2][0]
    if not ordinary_integer_comparison_compatible(dtype, literal[1]):
        return {}
    return {field[1]: integer_comparison_interval(dtype, op, literal[2], reverse=reverse)}


def filtered_domain(table, bound, filters):
    """Only for counting surviving occurrences and bounding their values.

    Keys, dependencies and absolute-sum limits are hereditary on subsets.
    This does not change the original database domain or its reported limits.
    """
    if table.derived_from is not None:
        return bound
    known = {}
    for predicate in filters:
        _intersect(known, _required_ranges(predicate))
    if not known:
        return bound
    domain = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    ranges = dict(domain.integer_ranges)
    for column, (low, end) in known.items():
        key = table.name, column
        old_low, old_high = ranges.get(key, (low, end - 1))
        low, high = max(low, old_low), min(end - 1, old_high)
        if low > high:
            return replace(domain, caps={**domain.caps, table.name: 0})
        ranges[key] = low, high
    return replace(domain, integer_ranges=ranges)
