"""A sufficient bag-algebra equality check for validated logical plans.

A product enumerates one occurrence of each independent factor. Filters
constrain those tuples and projections name scalar expressions on them. A
group contributes one row per distinct key, or one row for global aggregation,
with traits computed from the same multiset of selected tuples. Terminal
ORDER BY and LIMIT apply to the resulting rows. Interning uses structural
equality, including the complete scalar operation and its argument bindings.
"""

from collections import Counter
from dataclasses import dataclass, replace

from . import decimal
from .types import INTEGER_TYPES
from .ir import Aggregate, EmptySource, Expr, Filter, Join, Limit, Project, Scan, Sort


class _OutsideAlgebra(Exception):
    pass


# Total row-local constructors. The ordinary evaluator still validates every
# scalar, aggregate headroom bound and model-domain obligation on both sides.
_PURE = frozenset({
    "literal", "null", "void", "parameter", "bound", "exists", "not", "and", "or", "eq",
    "lt", "lte", "gt", "gte", "in", "add", "sub", "mul", "div", "if", "if_present",
    "utf8_bytes", "widen_integral", "cast_integral", "decimal_to_int", "decimal_abs",
    "cast_decimal", "utc_year", "to_timestamp",
})
_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


@dataclass(frozen=True)
class _Rows:
    factors: frozenset[int]
    predicates: frozenset[int]
    columns: dict[str, int]
    order: tuple | None = None
    limit: tuple | None = None

    def bag(self):
        if self.order is not None or self.limit is not None:
            raise _OutsideAlgebra
        return self.factors, self.predicates


def _signature(snapshot, intern):
    if snapshot.stage_graph is not None or snapshot.plan.subplans or snapshot.semantic_mode is not None:
        raise _OutsideAlgebra
    instances = Counter()
    nodes = snapshot.plan.node_map()
    memo = {}

    def call(expr, args):
        if expr.kind == "eq":
            args = tuple(sorted(args))
        return intern(("call", replace(expr, args=()), args))

    def scalar(expr, columns):
        if expr.kind == "column":
            return columns[expr.column]
        pure_text = expr.kind == "text_call" and expr.fingerprint in {
            "StartsWith", "EndsWith", "StringContains", "Substring", "Size", "Like", "ValidateUtf8", "ParseDate", "ParseTimestamp"}
        if expr.kind not in _PURE and not pure_text:
            raise _OutsideAlgebra
        args = tuple(scalar(arg, columns) for arg in expr.args)
        if expr.kind == "if" and expr.args[0] == _TRUE:
            return args[1]
        if expr.kind == "cast_decimal" and expr.args[0].kind == "literal" and expr.source_type in INTEGER_TYPES:
            target = decimal.parse_type(expr.result_type)
            scaled = expr.args[0].value * 10**target.scale
            if abs(scaled) < 10**target.precision:
                return call(Expr("literal", result_type=expr.result_type, nullable=False,
                                 value=decimal.Literal(decimal.FINITE, scaled)), ())
        return call(expr, args)

    def conjuncts(expr, columns):
        if expr.kind == "and":
            return frozenset().union(*(conjuncts(arg, columns) for arg in expr.args))
        if expr == _TRUE:
            return frozenset()
        return frozenset((scalar(expr, columns),))

    def visit(node_id):
        if node_id in memo:
            return memo[node_id]
        node = nodes[node_id]
        if isinstance(node, Scan) and node.predicate is None and node.pushed_limit is None and not node.predicate_columns:
            number = instances[node.table]
            instances[node.table] += 1
            factor = intern(("scan", node.table, number, node.storage))
            rows = _Rows(frozenset((factor,)), frozenset(),
                         {c.output: intern(("field", factor, c.source)) for c in node.columns})
        elif isinstance(node, EmptySource):
            rows = _Rows(frozenset(), frozenset(), {})
        elif isinstance(node, Project):
            source = visit(node.input)
            if node.logical_window or any(c.error_on_null or c.require_total or c.require_at_most_one is not None
                                          for c in node.columns):
                raise _OutsideAlgebra
            rows = replace(source, columns={c.output: scalar(c.expression, source.columns) for c in node.columns})
        elif isinstance(node, Filter):
            source = visit(node.input)
            source.bag()
            rows = replace(source, predicates=source.predicates | conjuncts(node.predicate, source.columns))
        elif isinstance(node, Join) and node.kind in {"cross", "inner"}:
            left, right = visit(node.left), visit(node.right)
            lvars, lp = left.bag()
            rvars, rp = right.bag()
            if any(k.equal_nulls for k in node.keys):
                raise _OutsideAlgebra
            if lvars & rvars:
                # A shared producer denotes two independent row occurrences.
                # This representation has only one binder for it.
                raise _OutsideAlgebra
            columns = left.columns | right.columns
            keys = frozenset(call(Expr("eq", null_safe=k.equal_nulls),
                                  (left.columns[k.left], right.columns[k.right])) for k in node.keys)
            rows = _Rows(lvars | rvars, lp | rp | keys | conjuncts(node.predicate, columns), columns)
        elif isinstance(node, Aggregate) and node.phase == "undefined":
            source = visit(node.input)
            domain = source.bag()
            keys = frozenset(source.columns[key] for key in node.keys)
            group = intern(("group", domain, keys))
            def group_key(name):
                return intern(("group key", group, source.columns[name]))
            columns = {} if node.distinct_all else {name: group_key(name) for name in node.keys}
            for trait in node.aggregates:
                if node.distinct_all and trait.function == "distinct":
                    columns[trait.output] = group_key(trait.input)
                elif trait.function in {"count", "min", "max", "sum"} and not trait.unwrap and trait.state is None:
                    spec = replace(trait, input="", output="")
                    columns[trait.output] = intern(("aggregate", group, spec, source.columns[trait.input]))
                else:
                    raise _OutsideAlgebra
            rows = _Rows(frozenset((group,)), frozenset(), columns)
        elif isinstance(node, Sort) and node.phase == "undefined":
            source = visit(node.input)
            source.bag()
            order = tuple((source.columns[k.column], k.ascending, k.nulls_first, k.comparison) for k in node.order)
            limit = None if node.limit is None else (scalar(node.limit, {}), None)
            rows = replace(source, order=order, limit=limit)
        elif isinstance(node, Limit) and node.phase == "undefined" and not node.ensure_at_most_one:
            source = visit(node.input)
            if source.limit is not None:
                raise _OutsideAlgebra
            rows = replace(source, limit=(scalar(node.count, {}), scalar(node.offset, {}) if node.offset else None))
        else:
            raise _OutsideAlgebra
        memo[node_id] = rows
        return rows

    root = visit(snapshot.plan.root)
    return root.factors, root.predicates, tuple(root.columns[c] for c in snapshot.plan.output), root.order, root.limit


def equivalent(before, after):
    """Recognize equality only. Any unrecognized pair takes the regular SMT path."""
    identifiers = {}
    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    try:
        return _signature(before, intern) == _signature(after, intern)
    except _OutsideAlgebra:
        return False
