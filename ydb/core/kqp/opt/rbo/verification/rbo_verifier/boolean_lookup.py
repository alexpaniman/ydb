"""Build relational candidates for total EXISTS and IN predicates.

A predicate can test a different column from the parameter that selects
its input. Keep the two comparisons separate. Only a positive filter
can ignore a NULL membership result. Returned values need a three-valued
mark or explicit evidence for both missing and NULL members.

Every candidate must be validated and compared with the complete target.
"""

from dataclasses import replace

from . import decimal
from .analysis import ValidatedPlan
from .effects import decimal_excludes_nan
from .grouped_lookup import bind_inner, filtered_parameter_rows, inner_group_key
from .ir import (
    Aggregate, AggregateTrait, EmptySource, ExistsSubplan, Expr, Filter, InSubplan, Join, JoinKey,
    Limit, MarkJoin, OuterBind, Project, Projection, Scan, SnapshotError, Sort, UnionAll, _conjuncts,
    _plan_descendants, _total_probe_expression, expression_columns, plan_node_inputs,
)
from .lateral_expansion import (
    carry_lateral_fields, expand_parameter_lookup, lateral_body, parameter_invocations, repeatable_ordered_slice,
)
from .logical_congruence import input_cardinality_bound
from .subquery_rules import (
    bag_consumer, bag_observed_nodes, conjunction, copy_column, fresh_names, inline_binding,
    parameter_keys, terminal_lookup_slice,
)
from .types import BOOL, INTEGER_TYPES, STRING_TYPES, equality_comparison_compatible, is_decimal_type, is_exact_group_type


_TRUE = Expr("literal", result_type=BOOL, nullable=False, value=True)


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
    fresh = fresh_names(validated)
    key = fresh("lookup_key")
    terms = [e for e in _conjuncts(consumer.predicate) if sub.binding not in expression_columns(e)]
    eligible = Filter(fresh("eligible"), consumer.input, conjunction(terms))
    project = Project(fresh("lookup_column"), eligible.id, (copy_column(key, sub.lookup.column),), False)
    domain = Aggregate(fresh("lookup_domain"), project.id, (key,), (), "undefined", False)
    # Every eligible outer key is in the domain. For that key, testing IN
    # after this intersection has exactly the original truth value.
    members = Join(fresh("members"), sub.root, domain.id, "inner", (JoinKey(sub.output.column, key),), _TRUE)
    descriptor = replace(sub, root=members.id, output=replace(sub.output, column=key))
    yield replace(snapshot, plan=replace(plan, nodes=(*plan.nodes, eligible, project, domain, members), subplans=(descriptor,)))


def closed_boolean_input(validated, root, nodes, consumers):
    """A repeatable bag, including the counted and joined results of earlier Boolean lookups."""
    for ident in _plan_descendants(nodes, root):
        node = nodes[ident]
        if ident in consumers:
            return False
        if isinstance(node, Aggregate):
            if (node.phase != "undefined" or node.distinct_all
                    or any(not is_exact_group_type(validated.schemas[node.input][k].type) for k in node.keys)
                    or any(t.function != "count" or t.distinct or t.unwrap or t.state is not None for t in node.aggregates)):
                return False
        elif isinstance(node, Scan):
            if node.pushed_limit is not None or node.predicate and not _total_probe_expression(node.predicate):
                return False
        elif not isinstance(node, EmptySource) and not (isinstance(node, (Project, Filter, Join, UnionAll)) and bag_consumer(node)):
            return False
    return True


def sibling_probes(validated, after, row_bound):
    """Inline independent, total Boolean calls in their captured order at one consumer."""
    plan = validated.snapshot.plan
    if len(plan.subplans) < 2 or validated.snapshot.semantic_mode or validated.snapshot.stage_graph:
        return
    nodes = plan.node_map()
    sites = {c for s in plan.subplans for c in s.consumers}
    if len(sites) != 1:
        return
    # A semijoin can reduce the rows reaching a sibling. A partial or
    # invocation-dependent sibling cannot move across that filter.
    for sub in plan.subplans:
        if (not isinstance(sub, (InSubplan, ExistsSubplan)) or sub.bound_body
                or not closed_boolean_input(validated, sub.root, nodes, sites)
                or sub.predicate and not _total_probe_expression(sub.predicate)
                or isinstance(sub, InSubplan) and sub.element and not _total_probe_expression(sub.element)):
            return
    survivors = {s.binding for s in after.plan.subplans}
    # Projecting each IN value attaches one marker and (for nullable IN)
    # one count row without removing or duplicating outer rows. All siblings
    # can therefore draw their lookup keys from the same original input.
    consumer = nodes[next(iter(sites))]
    domain = (consumer.input if isinstance(consumer, Project)
              and all(isinstance(s, InSubplan) and not s.dependencies for s in plan.subplans) else None)
    original = validated
    for selected in plan.subplans:
        if selected.binding in survivors:
            continue
        sub = next(s for s in validated.snapshot.plan.subplans if s.binding == selected.binding)
        prefix = _next_probe(validated, sub, row_bound, domain)
        if prefix is not None:
            yield prefix
        if (validated is not original and isinstance(consumer, Project)
                and isinstance(selected, InSubplan) and not selected.dependencies):
            # A later IN may read the entire preceding result, or the
            # earlier call may already match a mark join directly. Try
            # this one alternative without branching the prefix search.
            base, call = (validated, sub) if domain is not None else (original, selected)
            alternative = _next_probe(base, call, row_bound)
            if alternative is not None:
                yield alternative
        if prefix is not None:
            validated = prefix


def _next_probe(validated, sub, row_bound, domain=None):
    forms = (membership_values(validated, row_bound, sub, domain_input=domain) if isinstance(sub, InSubplan)
             else domain_exists_probes(validated, sub))
    form = next(forms, None)
    if form is not None:
        try:
            return ValidatedPlan(form)
        except SnapshotError:
            pass
    return None


def _matching_parameters(validated, sub, outer, names, fresh, *, inner_keys):
    """Produce matching inner rows with their complete parameter tuple."""
    if inner_keys:
        # A TRUE arm fixes every parameter to a non-NULL inner column.
        # Retain k = k after substitution to reject NULL even when the
        # final lookup uses NULL-safe equality. No outer domain is needed.
        inner = validated.schemas[sub.root]
        if sub.predicate is None or not inner.keys().isdisjoint(names):
            return None
        mapping = {d: inner_group_key(sub.predicate, d, inner, outer[d].type) for d in names}
        if None in mapping.values():
            return None
        selected = Filter(fresh("matches"), sub.root, bind_inner(sub.predicate, mapping))
        outputs = tuple(copy_column(k, mapping[d]) for d, k in names.items())
        fields = tuple(copy_column(k, k) for k in inner)
        return [selected, Project(fresh("parameters"), selected.id, fields + outputs, False)]

    # Evaluate the predicate for every actual tuple, including NULLs.
    source = validated.snapshot.plan.node_map()[sub.consumers[0]].input
    outputs = tuple(copy_column(k, d) for d, k in names.items())
    params = Project(fresh("parameters"), source, outputs, False)
    domain = Aggregate(fresh("domain"), params.id, tuple(names.values()), (), "undefined", False)
    matched = Join(fresh("matches"), domain.id, sub.root, "inner", (), bind_inner(sub.predicate or _TRUE, names))
    return [params, domain, matched]


def _false_on_missing(optional):
    branches = (optional, Expr("bound", depth=0), replace(_TRUE, value=False))
    return Expr("if_present", branches, result_type=BOOL, nullable=False)


def _member_equality(sub, *, unique_hit=False):
    """A marker joined by element must match at most one distinct stored value."""
    left, right = sub.lookup.type, sub.output.type
    if not (is_exact_group_type(left) and is_exact_group_type(right) and equality_comparison_compatible(left, right)):
        return False
    # DataCompare can saturate many different finite values to infinity.
    # A semijoin or a mark can observe all hits. A left join to DISTINCT
    # elements would instead duplicate the probe for each matching value.
    if unique_hit and (is_decimal_type(left) or is_decimal_type(right)):
        return decimal.exact_alignment(left, right)
    return True


def _reflexive_needle(nodes, source, lookup):
    """A Decimal cast of an integer can overflow to infinity, never NaN."""
    if not is_decimal_type(lookup.type):
        return True
    name = lookup.column
    node = nodes[source]
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            term = next(c.expression for c in node.columns if c.output == name)
            if term.kind != "column":
                return decimal_excludes_nan(term)
            name = term.column
        node = nodes[node.input]
    return False


def _boolean_consumer(validated, nodes, consumer):
    # A total Boolean lookup is single-valued even for a missing group.
    # An unordered scan can thus feed a terminal slice after this consumer.
    return (isinstance(consumer, (Filter, Project)) and bag_consumer(consumer)
            and (bag_observed_nodes(validated, nodes).get(consumer.id)
                 or terminal_lookup_slice(validated.snapshot, nodes, consumer)))


def domain_mark_probes(validated):
    """Derive a mark over each distinct tuple used by a correlated predicate.

    The needle is a comparison key, not an extra restriction on the group.
    Include it in the domain only if the predicate itself uses its value.
    """
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or len(plan.subplans) != 1:
        return
    sub, = plan.subplans
    if (not isinstance(sub, (InSubplan, ExistsSubplan)) or sub.bound_body or len(sub.consumers) != 1
            or sub.predicate is None or not _total_probe_expression(sub.predicate)):
        return
    nodes = plan.node_map()
    consumer = nodes[sub.consumers[0]]
    sites = set(sub.consumers)
    if (not _boolean_consumer(validated, nodes, consumer)
            or not closed_boolean_input(validated, consumer.input, nodes, sites)
            or not closed_boolean_input(validated, sub.root, nodes, sites)):
        return
    outer = validated.schemas[consumer.input]
    used = expression_columns(sub.predicate)
    parameters = tuple(k for k in sub.dependencies if k in used)
    if (not parameters or not set(parameters).isdisjoint(validated.schemas[sub.root])
            or any(not is_exact_group_type(outer[k].type) for k in parameters)):
        return
    mark_keys = ()
    if isinstance(sub, InSubplan):
        if (sub.element is not None or not _member_equality(sub)
                or not sub.nullable and (sub.lookup.nullable or sub.output.nullable)):
            return
        mark_keys = (JoinKey(sub.lookup.column, sub.output.column),)

    fresh = fresh_names(validated)
    names = {k: fresh("parameter") for k in parameters}
    steps = _matching_parameters(validated, sub, outer, names, fresh, inner_keys=False)
    # Reattach NULL parameter tuples by identity. Only the comparison of
    # a needle with an eligible element can contribute SQL UNKNOWN.
    groups = parameter_keys(outer, names)
    optional = isinstance(sub, InSubplan) and sub.nullable
    flag = sub.binding if optional else fresh("flag")
    mark = MarkJoin(fresh("mark"), consumer.input, steps[-1].id, groups, mark_keys, flag)
    steps.append(mark)
    if not optional:
        # The physical mark column is Optional<Bool> even for EXISTS.
        # Restore the binding's required type before substituting its uses.
        fields = tuple(copy_column(k, k) for k in outer)
        value = _false_on_missing(Expr("column", column=flag))
        steps.append(Project(fresh("probe"), mark.id, (*fields, Projection(sub.binding, value)), False))
    steps.append(replace(consumer, input=steps[-1].id))
    candidate = nodes | {n.id: n for n in steps}
    yield inline_binding(validated, sub, candidate, fresh, drop_binding=isinstance(consumer, Filter))


def membership_forms(validated, row_bound):
    """Try both the captured tuple and the parameters used by the member relation."""
    plan = validated.snapshot.plan
    if len(plan.subplans) != 1 or not isinstance(plan.subplans[0], InSubplan):
        return
    for compact in (False, True):
        for inner_keys in (True, False):
            yield from membership_values(validated, row_bound, inner_keys=inner_keys, compact=compact)


def membership_values(validated, row_bound, sub=None, *, inner_keys=False, domain_input=None, compact=False):
    """Compute SQL membership as a marker per match and NULL evidence per parameter tuple."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or sub is None and len(plan.subplans) != 1:
        return
    sub = sub or plan.subplans[0]
    if (not isinstance(sub, InSubplan) or sub.bound_body or len(sub.consumers) != 1
            or not _member_equality(sub)
            or not sub.nullable and (sub.output.nullable or sub.lookup.nullable)
            or any(expr is not None and not _total_probe_expression(expr) for expr in (sub.predicate, sub.element))
            or not sub.dependencies and (sub.predicate or sub.element)):
        return
    nodes = plan.node_map()
    consumer = nodes[sub.consumers[0]]
    sites = {c for s in plan.subplans for c in s.consumers}
    if (not _boolean_consumer(validated, nodes, consumer)
            or not closed_boolean_input(validated, consumer.input, nodes, sites)
            or not closed_boolean_input(validated, sub.root, nodes, sites)):
        return
    outer = validated.schemas[consumer.input]
    needle = sub.lookup.column
    parameters = tuple(dict.fromkeys((*sub.dependencies, needle)))
    if compact:
        # A needle can participate in the final IN test without selecting
        # any rows or computing any values in its right-hand relation.
        used = set().union(*(expression_columns(e) for e in (sub.predicate, sub.element) if e is not None))
        active = tuple(k for k in sub.dependencies if k in used)
        if not active or active == parameters:
            return
        parameters = active
    if (not set(sub.dependencies).isdisjoint(validated.schemas[sub.root])
            or any(not is_exact_group_type(outer[k].type) for k in parameters)):
        return

    def col(name):
        return Expr("column", column=name)

    fresh = fresh_names(validated)
    names = {k: fresh("parameter") for k in parameters}
    keys = tuple(names.values())
    if sub.dependencies:
        steps = _matching_parameters(validated, sub, outer, names, fresh, inner_keys=inner_keys)
        if steps is None:
            return
        eligible = steps[-1]
        member = fresh("element")
        element = bind_inner(sub.element, names) if sub.element is not None else col(sub.output.column)
        items = Project(fresh("elements"), eligible.id, (*(copy_column(k, k) for k in keys), Projection(member, element)), False)
        hits = Aggregate(fresh("hits"), items.id, (*keys, member), (), "undefined", False)
        match_keys = parameter_keys(outer, names) + (JoinKey(needle, member),)
        steps.extend((items, hits))
        counted, groups = hits.id, keys
    else:
        if inner_keys:
            return
        source = consumer.input if domain_input is None else domain_input
        params = Project(fresh("parameters"), source, tuple(copy_column(v, k) for k, v in names.items()), False)
        domain = Aggregate(fresh("domain"), params.id, keys, (), "undefined", False)
        steps = [params, domain]
        member = sub.output.column
        key = names[needle]
        matches = Join(fresh("matches"), domain.id, sub.root, "inner", (JoinKey(key, member),), _TRUE)
        hits = Aggregate(fresh("hits"), matches.id, (key,), (), "undefined", False)
        match_keys = (JoinKey(needle, key),)
        steps.extend((matches, hits))
        counted, groups = sub.root, ()

    if isinstance(consumer, Filter):
        terms = _conjuncts(consumer.predicate)
        uses = [term for term in terms if sub.binding in expression_columns(term)]
        if uses == [col(sub.binding)] or not sub.nullable and uses == [Expr("not", (col(sub.binding),))]:
            # A positive conjunct accepts only TRUE. Even for a nullable
            # membership, ordinary equality on the member implements this
            # test without a NULL count. Negation requires two-valued IN.
            side = items.id if sub.dependencies else matches.id
            probe = Join(fresh("probe"), consumer.input, side, "left_semi" if uses[0].kind == "column" else "left_anti",
                         match_keys, _TRUE)
            filtered = replace(consumer, input=probe.id, predicate=conjunction([t for t in terms if t != uses[0]]))
            yield inline_binding(validated, sub, nodes | {n.id: n for n in (*steps, probe, filtered)}, fresh)

    if sub.dependencies and not _member_equality(sub, unique_hit=True):
        return
    if sub.nullable:
        # Even with correlations, a parameter tuple sees at most the original
        # inner rows. The NULL test below compares two exact Uint64 counts.
        body_nodes = _plan_descendants(nodes, sub.root)
        body = replace(snapshot, plan=replace(plan, root=sub.root, output=tuple(validated.schemas[sub.root]), subplans=(),
                                              nodes=tuple(n for n in plan.nodes if n.id in body_nodes)))
        maximum = input_cardinality_bound(body, sub.root, row_bound, validated.schemas)
        if maximum is None or maximum >= 1 << 64:
            return

    marker = fresh("matched")
    marked = Project(fresh("mark"), hits.id, (*(copy_column(k, k) for k in hits.keys), Projection(marker, _TRUE)), False)
    attach = Join(fresh("attach"), consumer.input, marked.id, "left", match_keys, _TRUE)
    steps.extend((marked, attach))
    source = attach.id
    result = _false_on_missing(col(marker))
    if sub.nullable:
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        unit, total, present = fresh("unit"), fresh("total"), fresh("nonnull")
        count_columns = tuple(copy_column(k, k) for k in (*groups, member)) + (Projection(unit, one),)
        counts_input = Project(fresh("items"), counted, count_columns, False)
        sizes = Aggregate(fresh("sizes"), counts_input.id, groups, (
            AggregateTrait(member, "count", present, "Uint64", False, False, False),
            AggregateTrait(unit, "count", total, "Uint64", False, False, False)), "undefined", False)
        steps.extend((counts_input, sizes))
        unknown = Expr("gt", (col(total), col(present)))
        if groups:
            # Missing groups have neither a NULL member nor any rows. Reattach
            # with null-safe parameter equality even when the needle is NULL.
            aliases = {k: fresh("group") for k in parameters}
            has_null, has_rows = fresh("has_null"), fresh("has_rows")
            flag_columns = tuple(copy_column(aliases[k], names[k]) for k in parameters)
            flags = Project(fresh("flags"), sizes.id, (*flag_columns, Projection(has_null, unknown), Projection(has_rows, _TRUE)), False)
            lookup = tuple(JoinKey(k, v, True) for k, v in aliases.items())
            stats = Join(fresh("with_sizes"), source, flags.id, "left", lookup, _TRUE)
            unknown, nonempty = _false_on_missing(col(has_null)), _false_on_missing(col(has_rows))
            steps.append(flags)
        else:
            # A keyless aggregate supplies one row even on empty input.
            stats = Join(fresh("with_sizes"), source, sizes.id, "cross", (), _TRUE)
            nonempty = Expr("gt", (col(total), replace(one, value=0)))
        steps.append(stats)
        source = stats.id
        if sub.lookup.nullable:
            if _reflexive_needle(nodes, consumer.input, sub.lookup):
                present = _false_on_missing(Expr("eq", (col(needle), col(needle))))
            else:
                # A present NaN is a miss. Only an actual NULL needle
                # contributes UNKNOWN on a nonempty right-hand side.
                present = Expr("exists", (col(needle),))
            missing = Expr("not", (present,))
            unknown = Expr("or", (unknown, Expr("and", (missing, nonempty))))
        result = Expr("or", (result, Expr("and", (unknown, Expr("null", result_type=BOOL, nullable=True)))))
    bound = Project(fresh("membership"), source, (*(copy_column(k, k) for k in outer), Projection(sub.binding, result)), False)
    steps.extend((bound, replace(consumer, input=bound.id)))
    candidate = nodes | {n.id: n for n in steps}
    yield inline_binding(validated, sub, candidate, fresh, drop_binding=isinstance(consumer, Filter))


def domain_exists_probes(validated, sub=None, *, inner_keys=False):
    """Reattach existence from a set of parameter tuples that have a match."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or sub is None and len(plan.subplans) != 1:
        return
    sub = sub or plan.subplans[0]
    if (not isinstance(sub, ExistsSubplan) or sub.predicate is None or not sub.dependencies or len(sub.consumers) != 1
            or not _total_probe_expression(sub.predicate)):
        return
    nodes = plan.node_map()
    consumer = nodes[sub.consumers[0]]
    if not _boolean_consumer(validated, nodes, consumer):
        return
    sites = {c for s in plan.subplans for c in s.consumers}
    if not (closed_boolean_input(validated, consumer.input, nodes, sites) and closed_boolean_input(validated, sub.root, nodes, sites)):
        return
    columns = validated.schemas[consumer.input]
    if any(not is_exact_group_type(columns[d].type) for d in sub.dependencies):
        return
    terms = _conjuncts(consumer.predicate) if isinstance(consumer, Filter) else ()
    uses = [term for term in terms if sub.binding in expression_columns(term)]
    binding = Expr("column", column=sub.binding)
    fresh = fresh_names(validated)
    names = {d: fresh("parameter") for d in sub.dependencies}
    keys = tuple(names.values())
    direct_test = len(uses) == 1 and uses[0] in (binding, Expr("not", (binding,)))
    if inner_keys and direct_test:
        return
    steps = _matching_parameters(validated, sub, columns, names, fresh, inner_keys=inner_keys)
    if steps is None:
        return
    matched = steps[-1]
    # A domain is grouped by identity. Even required Decimal keys need
    # identity equality here when the parameter is NaN.
    attach_keys = parameter_keys(columns, names, null_safe=inner_keys)
    if direct_test:
        attach = Join(fresh("attach"), consumer.input, matched.id, "left_semi" if uses[0] == binding else "left_anti",
                      attach_keys, _TRUE)
        steps.extend((attach, replace(consumer, input=attach.id, predicate=conjunction([t for t in terms if t != uses[0]]))))
    else:
        # A distinct set of matches lets each original occurrence reattach
        # exactly once. Only the required TRUE marker becomes NULL on misses.
        grouped = Aggregate(fresh("hits"), matched.id, keys, (), "undefined", False)
        marker = fresh("present")
        marked = Project(fresh("mark"), grouped.id, (*(copy_column(k, k) for k in keys), Projection(marker, _TRUE)), False)
        attach = Join(fresh("attach"), consumer.input, marked.id, "left", attach_keys, _TRUE)
        flag = Expr("column", column=marker)
        hit = _false_on_missing(flag) if inner_keys else Expr("exists", (flag,))
        probe = Project(fresh("probe"), attach.id, (*(copy_column(k, k) for k in columns), Projection(sub.binding, hit)), False)
        steps.extend((grouped, marked, attach, probe, replace(consumer, input=probe.id)))
    candidate = nodes | {n.id: n for n in steps}
    yield inline_binding(validated, sub, candidate, fresh, drop_binding=isinstance(consumer, Filter) and attach.kind == "left")


def _inner_key_filter(validated, nodes, apply, attach, selected, fresh):
    """Partition a Boolean body directly by the inner copies of all parameters."""
    parsed = lateral_body(apply, nodes[apply.right], nodes, drop_sorts=True, distinct_outer=True)
    if parsed is None:
        return None
    inner, local, body = parsed
    where = next(body, None)
    if not isinstance(where, Filter):
        return None
    # A true equality fixes the entire tuple before any aggregation.
    # Keep the substituted equality (k = k) to reject NULL. Other inner
    # tuples cannot affect this probe because every group keeps the tuple.
    schema = validated.schemas[inner.id]
    params = {k.right: validated.schemas[attach.left][k.left] for k in attach.keys}
    keys = tuple(local.values())
    if len(set(keys)) != len(keys) or set(keys) != {key for _, key in apply.bindings} or not set(keys) <= params.keys():
        return None
    captures = {name: inner_group_key(where.predicate, name, schema, params[key].type)
                for name, key in local.items()}
    if None in captures.values():
        return None
    steps = filtered_parameter_rows(where, (), schema, inner.id, captures, keys, fresh)
    carry = tuple(copy_column(k, k) for k in keys)
    carry_lateral_fields(steps, body, carry, fresh)
    match = tuple(JoinKey(k.left, k.right) for k in attach.keys)
    fields = tuple(copy_column(name, name) for name in params)
    result = Project(apply.id, steps[-1].id, fields, False)
    return expand_parameter_lookup(validated.snapshot, nodes, (*steps, result, replace(attach, keys=match), selected))


def _without_unused_needle(validated, sub):
    """Omit a captured IN needle only if its local copies have no reader.

    An OuterBind adds a field and preserves every row. Bypass that node
    and delete only unchecked identity projections of its field. Revalidate
    the complete plan, including every UNION port, sort, key, expression
    and the returned member. A surviving reference blocks the reduction.
    """
    needle = sub.lookup.column
    if len(sub.dependencies) < 2 or needle not in sub.dependencies:
        return None
    snapshot = validated.snapshot
    plan = snapshot.plan
    nodes = plan.node_map()
    body = _plan_descendants(nodes, sub.root)
    removed = {k: nodes[k] for k in body if isinstance(nodes[k], OuterBind) and nodes[k].dependency == needle}
    if not removed or sub.root in removed:
        return None

    def source(name):
        while name in removed:
            name = removed[name].input
        return name

    copies = {n.local_column: copy_column(n.local_column, n.local_column) for n in removed.values()}
    updated = []
    for node in plan.nodes:
        if node.id in removed:
            continue
        if any(k in removed for k in plan_node_inputs(node)):
            if node.id not in body:
                return None
            if isinstance(node, (OuterBind, Project, Filter, Sort, Limit, Aggregate)):
                node = replace(node, input=source(node.input))
            elif isinstance(node, Join) and node.right not in removed:
                # The left input can feed a lookup inside this invocation.
                node = replace(node, left=source(node.left))
            else:
                return None
        if node.id in body and isinstance(node, Project):
            node = replace(node, columns=tuple(c for c in node.columns if c != copies.get(c.output)))
        updated.append(node)
    call = replace(sub, dependencies=tuple(k for k in sub.dependencies if k != needle))
    try:
        return ValidatedPlan(replace(snapshot, plan=replace(plan, nodes=tuple(updated), subplans=(call,))))
    except SnapshotError:
        return None


def bound_boolean_filters(validated, *, row_bound=None):
    """Share a repeatable IN or EXISTS body used as a positive filter conjunct."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or len(plan.subplans) != 1:
        return
    sub, = plan.subplans
    if (not isinstance(sub, (InSubplan, ExistsSubplan)) or not sub.bound_body or not sub.dependencies
            or len(sub.consumers) != 1 or sub.predicate is not None):
        return
    yield from _bound_filters(validated, sub, row_bound)
    if isinstance(sub, InSubplan) and (smaller := _without_unused_needle(validated, sub)):
        # Recheck repeatability for this domain. Different needles may
        # now share one invocation, including any ordered slice it takes.
        yield from _bound_filters(smaller, smaller.snapshot.plan.subplans[0], row_bound)


def _bound_filters(validated, sub, row_bound):
    snapshot = validated.snapshot
    member = ()
    if isinstance(sub, InSubplan):
        if not _member_equality(sub) or sub.element is not None:
            return
        member = (JoinKey(sub.lookup.column, sub.output.column),)
    nodes = snapshot.plan.node_map()
    consumer = nodes[sub.consumers[0]]
    if (not isinstance(consumer, Filter) or not bag_consumer(consumer)
            or not bag_observed_nodes(validated, nodes).get(consumer.id)
            or any(not is_exact_group_type(validated.schemas[consumer.input][k].type) for k in sub.dependencies)):
        return
    terms = list(_conjuncts(consumer.predicate))
    binding = Expr("column", column=sub.binding)
    if binding not in terms:
        return
    terms.remove(binding)
    if any(sub.binding in expression_columns(t) for t in terms):
        return
    # Lateral expansion checks closed inputs, complete grouping keys and
    # total body expressions. A slice additionally needs stable choices:
    # duplicate outer parameters can otherwise choose different members.
    for ident in _plan_descendants(nodes, sub.root):
        if isinstance(nodes[ident], Limit):
            if ident != sub.root or not member or repeatable_ordered_slice(validated, sub, nodes) is None:
                return
    fresh = fresh_names(validated)
    invocation = parameter_invocations(validated, sub, consumer, nodes, fresh)
    if invocation is None:
        return
    # Parameter equality identifies the invocation even for NULL. The
    # separate membership comparison must be TRUE, so NULL never matches.
    params, domain, apply, match = invocation
    attach = Join(fresh("attach"), consumer.input, apply.id, "left_semi", match + member, _TRUE)
    selected = replace(consumer, input=attach.id, predicate=conjunction(terms))
    steps = (params, domain, apply, attach, selected)
    expanded = expand_parameter_lookup(snapshot, nodes.copy(), steps, row_bound=row_bound)
    if expanded is not None:
        yield expanded
    keyed = _inner_key_filter(validated, nodes, apply, attach, selected, fresh)
    if keyed is not None:
        yield keyed
