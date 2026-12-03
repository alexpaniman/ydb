"""Equivalent subquery forms using the lookup keys of eligible outer rows."""

from dataclasses import replace
from itertools import count

from .analysis import _project_effects
from .ir import (
    Aggregate, Expr, Filter, InSubplan, Join, JoinKey, OuterBind, Project, Projection, ScalarSubplan, Scan,
    _conjuncts, _plan_descendants, _scalar_correlation_inner_column, expression_columns,
)
from .types import INTEGER_TYPES, STRING_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _and(terms):
    if not terms:
        return _TRUE
    return terms[0] if len(terms) == 1 else Expr("and", tuple(terms))


def _projection(name, source):
    return Projection(name, Expr("column", column=source))


def _bind_inner(expr, keys):
    if expr.kind == "column" and expr.column in keys:
        return replace(expr, column=keys[expr.column])
    return replace(expr, args=tuple(_bind_inner(a, keys) for a in expr.args)) if expr.args else expr


def _projects(nodes, node):
    wrappers = []
    while isinstance(node, Project):
        effects = _project_effects(node)
        if (node.logical_window or effects.ranks or effects.row_windows or effects.partition_windows
                or any(c.require_total or c.error_on_null or c.require_at_most_one is not None for c in node.columns)):
            return (), None
        wrappers.append(node)
        node = nodes[node.input]
    return reversed(wrappers), node


def _empty_group_columns(traits, domain_fields):
    columns = list(domain_fields)
    for trait in traits:
        column = _projection(trait.output, trait.output)
        if trait.function == "count":
            zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
            restored = Expr("if_present", (column.expression, Expr("bound", depth=0), zero), result_type="Uint64", nullable=False)
            column = replace(column, expression=restored)
        columns.append(column)
    return tuple(columns)


def _form(snapshot, nodes, keep, subplans):
    plan = replace(snapshot.plan, nodes=tuple(n for i, n in nodes.items() if i in keep), subplans=subplans)
    return replace(snapshot, plan=plan)


def _fresh_names(validated):
    plan = validated.snapshot.plan
    used = {n.id for n in plan.nodes} | {s.binding for s in plan.subplans} | {
        name for schema in validated.schemas.values() for name in schema
    }
    ids = count()

    def fresh(label):
        name = f"$subquery.{label}.{next(ids)}"
        while name in used:
            name = f"$subquery.{label}.{next(ids)}"
        return name

    return fresh


def restricted_membership(validated):
    """Restrict the IN relation to lookup keys from rows reaching the filter."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or len(plan.subplans) != 1:
        return
    sub, = plan.subplans
    if (not isinstance(sub, InSubplan) or sub.dependencies or sub.lookup.type != sub.output.type
            or sub.lookup.type not in INTEGER_TYPES | STRING_TYPES or sub.lookup.nullable or sub.output.nullable):
        return
    nodes = plan.node_map()
    consumer = nodes[sub.consumers[0]]
    if not isinstance(consumer, Filter):
        return
    # Both reads of the outer relation must supply the same bag of keys.
    # The subsequent signature check requires total predicates on every row.
    outer = _plan_descendants(nodes, consumer.input)
    if any(not isinstance(nodes[i], (Scan, Filter, Join)) or isinstance(nodes[i], Scan) and nodes[i].pushed_limit is not None
           for i in outer):
        return
    fresh = _fresh_names(validated)
    key = fresh("lookup_key")
    terms = [e for e in _conjuncts(consumer.predicate) if sub.binding not in expression_columns(e)]
    eligible = Filter(fresh("eligible"), consumer.input, _and(terms))
    project = Project(fresh("lookup_column"), eligible.id, (_projection(key, sub.lookup.column),), False)
    domain = Aggregate(fresh("lookup_domain"), project.id, (key,), (), "undefined", False)
    # Every eligible outer key is in the domain. For that key, testing IN
    # after this intersection has exactly the original truth value.
    members = Join(fresh("members"), sub.root, domain.id, "inner", (JoinKey(sub.output.column, key),), _TRUE)
    descriptor = replace(sub, root=members.id, output=replace(sub.output, column=key))
    yield replace(snapshot, plan=replace(plan, nodes=(*plan.nodes, eligible, project, domain, members), subplans=(descriptor,)))


def grouped_scalar_filters(validated):
    """Yield candidates for the ordinary total, order-independent bag proof.

    Construct the distinct lookup keys from the original outer relation and
    its binding-independent filter conjuncts. Every outer row passing those
    conjuncts supplies its own key, even when the key is NULL.
    """
    snapshot = validated.snapshot
    plan = snapshot.plan
    correlated = [s for s in plan.subplans if isinstance(s, ScalarSubplan) and s.dependencies]
    if snapshot.stage_graph or snapshot.semantic_mode or len(correlated) != 1:
        return
    sub, = correlated
    other_subplans = tuple(s for s in plan.subplans if s != sub)
    if len(sub.consumers) != 1:
        return
    nodes, schemas = plan.node_map(), validated.schemas
    consumer = nodes[sub.consumers[0]]
    if not isinstance(consumer, Filter) or any(schemas[consumer.input][d].type not in INTEGER_TYPES | STRING_TYPES
                                               for d in sub.dependencies):
        return
    if other_subplans:
        copied = _plan_descendants(nodes, consumer.input) | _plan_descendants(nodes, sub.root)
        if any(c in copied for s in other_subplans for c in s.consumers):
            return
    output_projects, group = _projects(nodes, nodes[sub.root])
    if not isinstance(group, Aggregate) or group.keys or group.phase != "undefined" or group.distinct_all:
        return
    if any(t.unwrap or t.function not in {"count", "sum", "avg", "min", "max"}
           or (t.function != "count" and not t.output_nullable) for t in group.aggregates):
        return
    input_projects, where = _projects(nodes, nodes[group.input])
    if not isinstance(where, Filter):
        return
    inner = nodes[where.input]
    captures = {}
    while isinstance(inner, OuterBind):
        captures[inner.dependency] = inner.local_column
        inner = nodes[inner.input]
    if set(captures) != set(sub.dependencies):
        return
    keys = {captures[d]: _scalar_correlation_inner_column(where.predicate, captures[d], schemas[inner.id],
                                                          where.id, "correlated scalar", "binding input")
            for d in sub.dependencies}

    bindings = {s.binding for s in plan.subplans}
    fresh = _fresh_names(validated)

    outer = nodes[consumer.input]
    outer_terms, dependent = [], []
    for expr in _conjuncts(consumer.predicate):
        (dependent if bindings.intersection(expression_columns(expr)) else outer_terms).append(expr)
    domain_keys = tuple(fresh("domain_key") for _ in keys)
    inner_keys = tuple(fresh("inner_key") for _ in keys)
    domain_fields = tuple(_projection(k, k) for k in domain_keys)
    eligible = Filter(fresh("eligible"), outer.id, _and(outer_terms))
    domain_columns = Project(fresh("domain_columns"), eligible.id, tuple(map(_projection, domain_keys, sub.dependencies)), False)
    domain = Aggregate(fresh("domain"), domain_columns.id, domain_keys, (), "undefined", False)

    # SQL equality excludes inner NULLs even for a NULL outer parameter.
    selected = replace(where, input=inner.id, predicate=_bind_inner(where.predicate, keys))
    common = [eligible, domain_columns, domain, selected]
    source, carried = selected.id, tuple(keys.values())
    for project in input_projects:
        columns = tuple(c for c in project.columns if c.output not in keys)
        common.append(replace(project, input=source, columns=columns + tuple(map(_projection, inner_keys, carried))))
        source, carried = project.id, inner_keys
    grouped = replace(group, input=source, keys=carried)
    # Missing groups supply NULL for SUM, MIN, MAX and AVG, and zero for
    # COUNT. Restore these values before evaluating the scalar expression.
    lookup = Join(fresh("lookup"), domain.id, grouped.id, "left", tuple(JoinKey(d, k, True) for d, k in zip(domain_keys, carried)), _TRUE)
    common.extend((grouped, lookup))
    source = lookup.id
    if any(t.function == "count" for t in group.aggregates):
        defaults = Project(fresh("defaults"), source, _empty_group_columns(group.aggregates, domain_fields), False)
        common.append(defaults)
        source = defaults.id
    for project in output_projects:
        common.append(replace(project, input=source, columns=project.columns + domain_fields))
        source = project.id
    result = Project(fresh("summary"), source, domain_fields + (_projection(sub.binding, sub.output.column),), False)
    common.append(result)

    # One row per eligible key can attach at any inner-join input retaining
    # the dependency. The rest of the outer query still enforces every
    # eligibility predicate before using the scalar result.
    path = []
    target = outer
    while True:
        early = [e for e in outer_terms if expression_columns(e) <= schemas[target.id].keys()]
        remaining = [e for e in outer_terms if e not in early]
        scope = Filter(fresh("scope"), target.id, _and(early))
        match = tuple(JoinKey(d, k, schemas[target.id][d].nullable) for d, k in zip(sub.dependencies, domain_keys))
        attach = Join(fresh("attach"), scope.id, result.id, "left", match, _TRUE)
        branch = [scope, attach]
        source = attach.id
        for parent, side in reversed(path):
            rebuilt = replace(parent, id=fresh("join"), **{side: source})
            branch.append(rebuilt)
            source = rebuilt.id
        selected = replace(consumer, input=source, predicate=_and(remaining + dependent))
        candidate = nodes | {n.id: n for n in (*common, *branch, selected)}
        keep = set(_plan_descendants(candidate, plan.root))
        for descriptor in other_subplans:
            keep.update(_plan_descendants(candidate, descriptor.root))

        yield _form(snapshot, candidate, keep, other_subplans)
        if not path:
            # At the consuming filter every eligible row has a summary. An
            # inner join may attach it, including with a superset of the keys.
            candidate[attach.id] = replace(attach, kind="inner")
            yield _form(snapshot, candidate, keep, other_subplans)
            if outer_terms:
                candidate[eligible.id] = replace(eligible, predicate=_TRUE)
                yield _form(snapshot, candidate, keep, other_subplans)
        if not isinstance(target, Join) or target.kind not in {"cross", "inner"}:
            break
        if all(d in schemas[target.left] for d in sub.dependencies):
            side = "left"
        elif all(d in schemas[target.right] for d in sub.dependencies):
            side = "right"
        else:
            break
        path.append((target, side))
        target = nodes[getattr(target, side)]
