"""Expand a lateral invocation into relational operators over the parameter rows.

A rewrite here changes the visitation order. Check all consumers before
expansion and preserve the original fields through fresh aliases. The
complete resulting bags still require an independent algebraic proof.
"""

from dataclasses import replace

from .analysis import ValidatedPlan
from .ir import (
    Aggregate, Expr, Filter, Join, JoinKey, LateralApply, OuterBind, Project, SnapshotError, Sort,
    _closed_probe_input, _plan_descendants, _total_probe_expression,
)
from .subquery_rules import (
    bag_consumer, bag_observed_nodes, copy_column, copy_origins, empty_group_columns, fresh_names, grouped_aggregate,
    is_scalar_group, projection_chain, subquery_form,
)
from .types import INTEGER_TYPES, STRING_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def expand_lateral_joins(validated):
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or plan.subplans or not any(isinstance(n, LateralApply) for n in plan.nodes):
        return validated
    nodes = plan.node_map()
    safe = bag_observed_nodes(validated, nodes, checked_counts=True)
    fresh = fresh_names(validated)
    rewritten = {}
    for node in plan.nodes:
        if isinstance(node, LateralApply) and safe[node.id]:
            changes = _lateral_aggregate(node, nodes, validated.schemas, fresh)
            if not changes:
                changes = _lateral_row_lookup(node, nodes, validated.schemas, fresh)
            rewritten.update((n.id, n) for n in changes)
    if not rewritten:
        return validated
    nodes.update(rewritten)
    form = subquery_form(snapshot, nodes, _plan_descendants(nodes, plan.root), ())
    try:
        return ValidatedPlan(form)
    except SnapshotError:
        return validated


def _closed_group_input(inner, nodes, stable_group):
    """A shared grouped input must be repeatable even for unrequested keys."""
    from .projection_congruence import _total_at_site
    while isinstance(inner, (Aggregate, Project, Filter)):
        if isinstance(inner, Aggregate):
            if inner.phase != "undefined" or not stable_group(inner.id):
                return False
        elif not bag_consumer(inner, total=_total_at_site):
            return False
        inner = nodes[inner.input]
    return _closed_probe_input(inner.id, nodes, {})


def _total_body_expression(expr):
    # COUNT(*) can use a Void marker. It is constant on every input row.
    return expr.kind == "void" or _total_probe_expression(expr)


def lateral_body(apply, inner, nodes, *, drop_sorts=False, stable_group=None, distinct_outer=False):
    """Collect total operators above the bindings and a repeatable closed input."""
    body = []
    while isinstance(inner, (Filter, Project, Sort, Aggregate)):
        if isinstance(inner, Sort) and not drop_sorts:
            break
        if isinstance(inner, Aggregate) and (not distinct_outer or not inner.keys or inner.distinct_all):
            break
        if not bag_consumer(inner, total=_total_body_expression):
            return None
        if not isinstance(inner, Sort):
            body.append(inner)
        inner = nodes[inner.input]
    bindings = dict(apply.bindings)
    local = {}
    while isinstance(inner, OuterBind) and inner.id in bindings:
        local[inner.local_column] = bindings.pop(inner.id)
        inner = nodes[inner.input]
    if bindings or not local:
        return None
    if stable_group is not None:
        if not _closed_group_input(inner, nodes, stable_group):
            return None
    elif not _closed_probe_input(inner.id, nodes, {}):
        return None
    return inner, local, reversed(body)


def _carry_lateral_fields(steps, body, carry, fresh):
    for node in body:
        if isinstance(node, Project):
            node = replace(node, columns=node.columns + carry)
        elif isinstance(node, Aggregate):
            # Grouped aggregation emits no row for an empty invocation.
            # A global aggregate would need separate missing-row restoration.
            node = replace(node, keys=tuple(c.output for c in carry) + node.keys)
        steps.append(replace(node, id=fresh("body"), input=steps[-1].id))


def _distinct_outer(node, nodes, schemas):
    """The carried fields must separate invocations even when keys contain NULL."""
    origin, aliases = copy_origins(node, nodes, schemas)
    group = nodes[origin]
    return (isinstance(group, Aggregate) and group.phase == "undefined" and not group.distinct_all
            and bool(group.keys) and set(group.keys) <= set(aliases.values())
            and all(c.type in INTEGER_TYPES | STRING_TYPES for c in schemas[node.id].values()))


def _lateral_row_lookup(apply, nodes, schemas, fresh):
    """Distribute a total lookup over the actual outer bag.

    Filters and maps retain duplicate invocations. A grouping step would
    combine them, so it needs a proved outer key. Carry all left fields
    under private names even if the body shadows their original names.
    """
    distinct = _distinct_outer(nodes[apply.left], nodes, schemas)
    parsed = lateral_body(apply, nodes[apply.right], nodes, drop_sorts=True, distinct_outer=distinct)
    if parsed is None:
        return ()
    inner, local, body = parsed
    outer = {name: fresh("outer") for name in schemas[apply.left]}
    saved = Project(fresh("left_rows"), apply.left, tuple(copy_column(a, d) for d, a in outer.items()), False)
    product = Join(fresh("pairs"), saved.id, inner.id, "cross", (), _TRUE)
    carry = tuple(copy_column(a, a) for a in outer.values())
    fields = tuple(copy_column(k, k) for k in schemas[inner.id])
    bound = tuple(copy_column(name, outer[d]) for name, d in local.items())
    steps = [saved, product, Project(fresh("bindings"), product.id, fields + bound + carry, False)]
    _carry_lateral_fields(steps, body, carry, fresh)
    result = tuple(copy_column(d, outer.get(d, d)) for d in schemas[apply.id])
    steps.append(Project(apply.id, steps[-1].id, result, False))
    return steps


def _lateral_aggregate(apply, nodes, schemas, fresh):
    """One global aggregate per invocation supplies exactly one right row."""
    output_projects, group = projection_chain(nodes, nodes[apply.right])
    if not is_scalar_group(group):
        return ()
    outer = nodes[apply.left]
    unique = (isinstance(outer, Aggregate) and outer.phase == "undefined" and not outer.aggregates
              and not outer.distinct_all and set(outer.keys) <= {d for _, d in apply.bindings})
    if not _closed_probe_input(outer.input if unique else outer.id, nodes, {}):
        return ()
    parsed = lateral_body(apply, nodes[group.input], nodes)
    if parsed is None:
        return ()
    inner, local, body = parsed
    outer_schema = schemas[outer.id]
    if any(outer_schema[d].type not in INTEGER_TYPES | STRING_TYPES for d in local.values()):
        return ()
    parameters = {d: fresh("parameter") for d in sorted(set(local.values()))}
    keys = tuple(parameters.values())
    domain = Project(fresh("parameters"), outer.id, tuple(copy_column(k, d) for d, k in parameters.items()), False)
    steps = [domain]
    if not unique:
        # Duplicate outer rows must not multiply the aggregate's input.
        steps.append(Aggregate(fresh("domain"), domain.id, keys, (), "undefined", False))
    steps.append(Join(fresh("parameter_rows"), steps[-1].id, inner.id, "cross", (), _TRUE))
    carry = tuple(copy_column(k, k) for k in keys)
    bound = tuple(copy_column(name, parameters[column]) for name, column in local.items())
    inner_fields = tuple(copy_column(k, k) for k in schemas[inner.id])
    steps.append(Project(fresh("bindings"), steps[-1].id, inner_fields + bound + carry, False))
    _carry_lateral_fields(steps, body, carry, fresh)
    grouped = grouped_aggregate(replace(group, id=fresh("group")), steps[-1].id, keys, schemas[group.input])
    outputs = tuple(output_projects)
    if not all(bag_consumer(p) for p in outputs):
        return ()
    steps.extend(restore_lateral_groups(apply, schemas, grouped, parameters.items(), outputs, fresh))
    return steps


def restore_lateral_groups(apply, schemas, grouped, parameters, output_projects, fresh):
    # Preserve the left row even when the right projections reuse its field
    # names. LateralApply exposes the left value for a colliding output name.
    outer_names = {d: fresh("outer") for d in schemas[apply.left]}
    saved = Project(fresh("left_rows"), apply.left, tuple(copy_column(a, d) for d, a in outer_names.items()), False)
    match = tuple(JoinKey(outer_names[d], k, True) for d, k in parameters)
    steps = [grouped, saved, Join(fresh("restore"), saved.id, grouped.id, "left", match, _TRUE)]
    outer_fields = tuple(copy_column(a, a) for a in outer_names.values())
    if any(t.function == "count" for t in grouped.aggregates):
        steps.append(Project(fresh("defaults"), steps[-1].id, empty_group_columns(grouped.aggregates, outer_fields), False))
    for node in output_projects:
        steps.append(replace(node, id=fresh("result"), input=steps[-1].id, columns=node.columns + outer_fields))
    result = tuple(copy_column(d, outer_names.get(d, d)) for d in schemas[apply.id])
    steps.append(Project(apply.id, steps[-1].id, result, False))
    return steps
