"""Expand a lateral invocation into relational operators over the parameter rows.

A rewrite here changes the visitation order. Check all consumers before
expansion and preserve the original fields through fresh aliases. The
complete resulting bags still require an independent algebraic proof.
"""

from collections import Counter
from dataclasses import dataclass, replace

from .analysis import ValidatedPlan
from .ir import (
    Aggregate, AggregateTrait, Expr, Filter, Join, JoinKey, LateralApply, Limit, OuterBind, Project, Projection, Scan,
    SnapshotError, Sort, SortOrder, UnionAll, UnionInput, WINDOW_RANK_FRAME,
    _closed_probe_input, _plan_descendants, _total_probe_expression, plan_node_inputs,
)
from .subquery_rules import (
    bag_consumer, bag_observed_nodes, copy_column, copy_origins, empty_group_columns, fresh_names, grouped_aggregate,
    is_key_only_group, is_scalar_group, parameter_keys, positive_prefix, projection_chain, repeatable_lookup_group, subquery_form,
)
from .types import INTEGER_TYPES, STRING_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _private_probes(nodes, schemas):
    """Which inner fields can affect the sole semi or anti join using this invocation?"""
    uses = Counter(child for n in nodes.values() for child in plan_node_inputs(n))
    for join in nodes.values():
        if (not isinstance(join, Join) or join.kind not in {"left_semi", "left_anti"}
                or join.predicate != _TRUE or uses[join.right] != 1):
            continue
        apply = nodes[join.right]
        if isinstance(apply, LateralApply):
            yield apply.id, tuple(k for k in join.keys if k.right not in schemas[apply.left])


def _closed_join_input(validated, nodes, root, row_bound):
    """A join inside an invocation may share a repeatable, total right bag.

    Closed scans, filters and projections need no grouping argument. For
    a grouped lookup, walk the entire input and check every producer guard
    at the requested bound, even when no invocation would request a row.
    """
    node = nodes[root]
    grouped = False
    while isinstance(node, (Project, Filter, Aggregate)):
        if not bag_consumer(node, checked_counts=True, total=_total_body_expression):
            return False
        if isinstance(node, Aggregate) or (isinstance(node, Project) and any(
                c.require_at_most_one is not None for c in node.columns)):
            grouped = True
        node = nodes[node.input]
    if not _closed_probe_input(node.id, nodes, {}):
        return False
    if not grouped:
        return True
    # The pre-evaluation algebra cannot derive a bound through a failing
    # count, a possible overflow or a non-total expression.
    from .logical_congruence import input_cardinality_bound
    return row_bound is not None and input_cardinality_bound(
        validated.snapshot, root, row_bound, validated.schemas) is not None


def expand_lateral_joins(validated, *, reduce_exists=False, row_bound=None):
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or plan.subplans or not any(isinstance(n, LateralApply) for n in plan.nodes):
        return validated
    nodes = plan.node_map()
    safe = bag_observed_nodes(validated, nodes, checked_counts=True, allow_row_number=True)
    probes = dict(_private_probes(nodes, validated.schemas))
    fresh = fresh_names(validated)
    rewritten = {}

    def closed_right(root):
        return _closed_join_input(validated, nodes, root, row_bound)

    for node in plan.nodes:
        if isinstance(node, LateralApply) and safe[node.id]:
            keys = probes.get(node.id)
            right = nodes[node.right]
            changes = ()
            if reduce_exists and keys == () and (positive_prefix(right) or is_key_only_group(right)):
                # Only outer fields are observed. A positive prefix or
                # a GROUP BY with keys preserves nonemptiness.
                # The remaining lookup must still pass the same totality
                # and repeatability checks after removing this operator.
                lookup = replace(node, right=right.input)
                changes = _lateral_row_lookup(lookup, nodes, validated.schemas, fresh)
            elif keys and len(keys) == 1 and not keys[0].equal_nulls:
                # Only this ordinary member equality tests an inner field.
                changes = _lateral_union(node, nodes, validated.schemas, fresh, member=keys[0].right)
            elif isinstance(right, UnionAll):
                changes = _lateral_union(node, nodes, validated.schemas, fresh)
            if not changes:
                changes = (_lateral_aggregate(node, nodes, validated.schemas, fresh, closed_right)
                           or _lateral_row_lookup(node, nodes, validated.schemas, fresh, closed_right))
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
    # A validated native pure UDF denotes one total function of its inputs.
    return expr.kind == "void" or _total_probe_expression(expr, native_udfs=True)


def lateral_body(apply, inner, nodes, *, drop_sorts=False, stable_group=None, distinct_outer=False,
                 closed_right=None):
    """Collect total operators above the bindings and a repeatable closed input."""
    body = []
    while isinstance(inner, (Filter, Project, Sort, Aggregate, Join)):
        if isinstance(inner, Join):
            # Only a join driven by its left rows can carry each invocation
            # through unchanged. A right-only output row has no parameter.
            if (closed_right is None or inner.kind not in {"inner", "left", "left_semi", "left_anti", "cross"}
                    or not bag_consumer(inner) or not closed_right(inner.right)):
                break
            body.append(inner)
            inner = nodes[inner.left]
            continue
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


def carry_lateral_fields(steps, body, carry, fresh):
    """Keep invocation keys through maps, filters and nonempty grouping keys."""
    for node in body:
        if isinstance(node, Join):
            steps.append(replace(node, id=fresh("body"), left=steps[-1].id))
            continue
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


@dataclass(frozen=True)
class _InvocationSlice:
    """A literal slice of a bag or a full sort, once per distinct invocation."""

    limit: Limit
    source: str
    order: tuple[SortOrder, ...]
    copies: tuple[Project, ...]

    @classmethod
    def parse(cls, limit, nodes, schemas):
        bounds = (limit.count,) if limit.offset is None else (limit.count, limit.offset)
        if (limit.phase != "undefined" or limit.ensure_at_most_one
                or any(x.kind != "literal" or x.result_type != "Uint64" for x in bounds)):
            return None
        copies, source = projection_chain(nodes, nodes[limit.input])
        copies = tuple(copies)
        if any(c.expression.kind != "column" for p in copies for c in p.columns):
            return None
        if isinstance(source, Sort):
            if (source.phase != "undefined" or source.limit is not None or not source.order
                    or any(k.comparison is not None or schemas[source.input][k.column].type not in INTEGER_TYPES
                           for k in source.order)):
                return None
            return cls(limit, source.input, source.order, copies)
        # The caller also checks that the unsorted source is a bag scan
        # followed only by bindings, filters and total projections.
        return cls(limit, limit.input, (), ())

    def append_to(self, steps, schemas, carry, fresh):
        # One permutation per partition corresponds to one order of the
        # original invocation, including every legal tie permutation. The
        # signature proof checks Uint64 capacity and shared window choices.
        position = fresh("position")
        rank = Expr("window_row_number", result_type="Uint64", nullable=False,
                    partition_by=tuple(c.output for c in carry), order_by=self.order,
                    window_name=fresh("rank"), execution_order=0, window_frame=WINDOW_RANK_FRAME)
        fields = tuple(copy_column(k, k) for k in schemas[self.source])
        steps.append(Project(fresh("numbered"), steps[-1].id, fields + carry + (Projection(position, rank),),
                             False, logical_window=True))
        index = Expr("column", column=position)
        count, offset = self.limit.count, self.limit.offset
        if offset is None:
            selected = Expr("lte", (index, count))
        else:
            # Subtract only on the accepted range. Adding offset to count
            # instead could wrap and discard legitimate rows.
            relative = Expr("sub", (index, offset), result_type="Uint64", nullable=False)
            selected = Expr("and", (Expr("gt", (index, offset)), Expr("lte", (relative, count))))
        steps.append(Filter(fresh("slice"), steps[-1].id, selected))
        carry_lateral_fields(steps, self.copies, carry, fresh)


def _orders_by_unique_key(selection, nodes, catalog):
    """Trace integral sort columns back to one complete, NULL-safe scan key.

    Filters and column copies cannot duplicate a scan row. A binding is
    constant for one invocation and cannot identify the inner row. Stop
    at any operator that might turn one row into multiple output rows.
    """
    ordered = {k.column for k in selection.order}
    node = nodes[selection.source]
    while isinstance(node, (Project, Filter, OuterBind)):
        if isinstance(node, Project):
            ordered = {c.expression.column for c in node.columns
                       if c.output in ordered and c.expression.kind == "column"}
        elif isinstance(node, OuterBind):
            ordered.discard(node.local_column)
        node = nodes[node.input]
    if not isinstance(node, Scan):
        return False
    table = catalog[node.table]
    sources = {c.source for c in node.columns if c.output in ordered}
    nullable = {c.name for c in table.columns if c.nullable}
    return any(set(key.columns) <= sources and (not key.nulls_distinct or nullable.isdisjoint(key.columns))
               for key in table.unique_keys)


def repeatable_ordered_slice(validated, sub, nodes):
    """Every selected position must return the same value on repeated invocations."""
    limit = nodes[sub.root]
    if not isinstance(limit, Limit):
        return None
    selection = _InvocationSlice.parse(limit, nodes, validated.schemas)
    if selection is None or not selection.order or sub.output.type not in INTEGER_TYPES:
        return None
    field = sub.output.column
    for project in reversed(selection.copies):
        field = {c.output: c.expression.column for c in project.columns}[field]
    # Peers agree on every sort key. A payload outside the order needs
    # a proof that no two input occurrences can be peers.
    if (field not in {k.column for k in selection.order}
            and not _orders_by_unique_key(selection, nodes, validated.snapshot.table_map())):
        return None
    return selection


def parameter_invocations(validated, sub, consumer, nodes, fresh):
    """Run a repeatable body once per DISTINCT parameter tuple.

    The attachment must recognize a copied NULL or Decimal NaN.
    Callers must justify sharing the result and retain any cardinality error.
    """
    if not _closed_probe_input(consumer.input, nodes, {}):
        return None
    names = {k: fresh("parameter") for k in sub.dependencies}
    keys = tuple(names.values())
    params = Project(fresh("parameters"), consumer.input, tuple(copy_column(v, k) for k, v in names.items()), False)
    domain = Aggregate(fresh("domain"), params.id, keys, (), "undefined", False)
    bindings = []
    for ident in _plan_descendants(nodes, sub.root):
        node = nodes[ident]
        if isinstance(node, LateralApply):
            return None
        if isinstance(node, OuterBind):
            if node.dependency not in names:
                return None
            name = names[node.dependency]
            nodes[ident] = replace(node, dependency=name, output=node.local_column)
            bindings.append((ident, name))
    apply = LateralApply(fresh("lookup"), domain.id, sub.root, tuple(sorted(bindings)))

    match = parameter_keys(validated.schemas[consumer.input], names)
    return params, domain, apply, match


def ordered_scalar_lookup(validated, sub, consumer, selection):
    """Share an admitted scalar slice over a repeatable outer domain."""
    snapshot, output = validated.snapshot, sub.output
    nodes = snapshot.plan.node_map()
    fresh = fresh_names(validated)
    invocation = parameter_invocations(validated, sub, consumer, nodes, fresh)
    if invocation is None or selection.limit.id != sub.root or selection.limit.count.value != 1:
        return None
    params, domain, apply, match = invocation
    # MIN of a nonempty singleton returns its value, including NULL.
    # A missing group gives the scalar's empty result through the left join.
    value = AggregateTrait(output.column, "min", sub.binding, output.type, output.nullable, False, False)
    grouped = Aggregate(fresh("scalar"), apply.id, domain.keys, (value,), "undefined", False)
    attach = Join(fresh("attach"), consumer.input, grouped.id, "left", match, _TRUE)
    steps = (params, domain, apply, grouped, attach, replace(consumer, input=attach.id))
    return expand_parameter_lookup(snapshot, nodes, steps)


def expand_parameter_lookup(snapshot, nodes, steps, *, row_bound=None):
    """Require the full domain and lateral body to validate and expand together."""
    nodes.update((n.id, n) for n in steps)
    try:
        form = ValidatedPlan(subquery_form(snapshot, nodes, _plan_descendants(nodes, snapshot.plan.root), ()))
    except SnapshotError:
        return None
    expanded = expand_lateral_joins(form, row_bound=row_bound)
    if any(isinstance(n, LateralApply) for n in expanded.snapshot.plan.nodes):
        return None
    return expanded


def _lateral_row_lookup(apply, nodes, schemas, fresh, closed_right=None):
    """Distribute a total lookup over the actual outer bag.

    Filters and maps retain duplicate invocations. A grouping step would
    combine them, so it needs a proved outer key. Carry all left fields
    under private names even if the body shadows their original names.
    """
    distinct = _distinct_outer(nodes[apply.left], nodes, schemas)
    right = nodes[apply.right]
    selection = None
    if isinstance(right, Limit):
        if not distinct:
            return ()
        selection = _InvocationSlice.parse(right, nodes, schemas)
        if selection is None:
            return ()
        parsed = lateral_body(apply, nodes[selection.source], nodes)
    else:
        parsed = lateral_body(apply, right, nodes, drop_sorts=True, distinct_outer=distinct, closed_right=closed_right)
    if parsed is None:
        return ()
    return _expand_rows(apply, parsed, schemas, fresh, schemas[apply.id], selection)


def _union_body(branch, nodes, distinct, member):
    """An empty grouping set may emit a NULL member even with no input.

    Grouping by the carried tuple instead loses that row on an empty
    invocation. It cannot change a semi/anti test of just the member by
    ordinary equality. This argument never applies to a returned IN,
    a NULL-safe key or an existence test.
    """
    result = nodes[branch.right]
    if distinct and member is not None and isinstance(result, Project) and bag_consumer(result):
        group = nodes[result.input]
        if (isinstance(group, Aggregate) and group.phase == "undefined" and not group.distinct_all
                and not group.keys and not group.aggregates
                and any(c.output == member and c.expression.kind == "null" for c in result.columns)):
            parsed = lateral_body(branch, nodes[group.input], nodes, distinct_outer=True)
            if parsed is None:
                return None
            inner, local, body = parsed
            return inner, local, (*body, group, result)
    return lateral_body(branch, result, nodes, distinct_outer=distinct)


def _lateral_union(apply, nodes, schemas, fresh, *, member=None):
    """Distribute a repeatable outer bag over each arm of UNION ALL.

    An outer occurrence contributes each arm's rows with their original
    multiplicities. Repeated arms need separate ports. Leave ordered
    unions and arms with their own execution choices to the row model.
    """
    union = nodes[apply.right]
    index = None
    if member is not None:
        origin, aliases = copy_origins(union, nodes, schemas)
        union = nodes[origin]
        if isinstance(union, UnionAll):
            index = union.output.index(aliases[member])
    if not isinstance(union, UnionAll):
        return ()
    outputs = (member,) if member is not None else union.output
    left = nodes[apply.left]
    source = left.input if is_key_only_group(left) else left.id
    columns = tuple(schemas[apply.left])
    if union.ordered or set(columns).intersection(outputs) or not _closed_probe_input(source, nodes, {}):
        return ()
    distinct = _distinct_outer(left, nodes, schemas)
    steps, arms = [], []
    for arm in union.inputs:
        if set(columns).intersection(schemas[arm.node]):
            return ()
        inside = _plan_descendants(nodes, arm.node)
        bindings = tuple(pair for pair in apply.bindings if pair[0] in inside)
        branch = LateralApply(fresh("arm"), apply.left, arm.node, bindings)
        item = arm.columns[index] if index is not None else None
        parsed = _union_body(branch, nodes, distinct, item)
        if parsed is None:
            return ()
        fields = columns + ((item,) if item is not None else arm.columns)
        steps.extend(_expand_rows(branch, parsed, schemas, fresh, dict.fromkeys(fields)))
        arms.append(UnionInput(branch.id, fields))
    steps.append(UnionAll(apply.id, tuple(arms), columns + outputs, False))
    return steps


def _expand_rows(apply, parsed, schemas, fresh, outputs, selection=None):
    """Carry outer values through one already checked body and restore field names."""
    inner, local, body = parsed
    if selection and not selection.order and not isinstance(inner, Scan):
        return ()
    outer = {name: fresh("outer") for name in schemas[apply.left]}
    saved = Project(fresh("left_rows"), apply.left, tuple(copy_column(a, d) for d, a in outer.items()), False)
    product = Join(fresh("pairs"), saved.id, inner.id, "cross", (), _TRUE)
    carry = tuple(copy_column(a, a) for a in outer.values())
    fields = tuple(copy_column(k, k) for k in schemas[inner.id])
    bound = tuple(copy_column(name, outer[d]) for name, d in local.items())
    steps = [saved, product, Project(fresh("bindings"), product.id, fields + bound + carry, False)]
    carry_lateral_fields(steps, body, carry, fresh)
    if selection:
        selection.append_to(steps, schemas, carry, fresh)
    result = tuple(copy_column(d, outer.get(d, d)) for d in outputs)
    steps.append(Project(apply.id, steps[-1].id, result, False))
    return steps


def _lateral_aggregate(apply, nodes, schemas, fresh, closed_right):
    """One global aggregate per invocation supplies exactly one right row."""
    output_projects, group = projection_chain(nodes, nodes[apply.right])
    if not is_scalar_group(group):
        return ()
    outer = nodes[apply.left]
    unique = is_key_only_group(outer) and set(outer.keys) <= {d for _, d in apply.bindings}
    if unique:
        # A domain of distinct parameters can itself come from GROUP BY.
        # It is read once for the lookup and again to restore empty groups.
        if not _closed_group_input(nodes[outer.input], nodes, lambda key: repeatable_lookup_group(nodes[key])):
            return ()
    elif not _closed_probe_input(outer.id, nodes, {}):
        return ()
    parsed = lateral_body(apply, nodes[group.input], nodes, closed_right=closed_right)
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
    carry_lateral_fields(steps, body, carry, fresh)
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
