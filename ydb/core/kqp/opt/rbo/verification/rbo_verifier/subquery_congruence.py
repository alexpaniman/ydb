"""Equivalent subquery forms using the lookup keys of eligible outer rows."""

from collections import Counter
from dataclasses import replace
from itertools import chain, count

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, AggregateTrait, EmptySource, ExistsSubplan, Expr, Filter, InSubplan, Join, JoinKey, LateralApply, Limit, MarkJoin, OuterBind, Project, Projection,
    ScalarSubplan, Scan, SnapshotError, Sort, SubplanOutput, UnionAll, _closed_probe_input, _conjuncts, _disjuncts,
    _plan_descendants, _total_probe_expression, expression_columns, plan_node_inputs, query_parameters, snapshot_expressions,
)
from .scalar_inputs import closed_lookup, counted_scalar, has_only_blocking_limits
from .types import BOOL, DATE_TIME_BOUNDS, INTEGER_TYPES, STRING_TYPES, is_decimal_type, key_matches_itself
from .logical_congruence import input_cardinality_bound, proven_observation, required_filter_columns
from .shared_subtrees import order_independent_groups
from .group_cardinality import singleton_numbered_group
from .lateral_expansion import (
    carry_lateral_fields, expand_lateral_joins, expand_parameter_lookup, lateral_body, ordered_scalar_lookup, parameter_invocations,
    repeatable_ordered_slice, restore_lateral_groups,
)
from .subquery_rules import (
    bag_consumer, bag_observed_nodes, copy_column, copy_origins, empty_group_columns, fresh_names,
    grouped_aggregate, is_key_only_group, is_scalar_group, null_on_empty_group, projection_chain, repeatable_lookup_group,
    subquery_form,
)


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def subquery_observation(before, after, after_schemas, row_bound):
    """Compare an equivalent relational form under the total bag algebra."""
    for form in chain(domain_mark_probes(before), grouped_scalar_lookups(before, row_bound), restricted_membership(before),
                      domain_exists_probes(before, inner_keys=True), domain_exists_probes(before),
                      membership_values(before, row_bound, inner_keys=True),
                      membership_values(before, row_bound)):
        try:
            schemas = ValidatedPlan(form).schemas
        except SnapshotError:
            continue
        result = proven_observation(form, after, before_evaluation=True, row_bound=row_bound,
                                    schemas=(schemas, after_schemas), preserve_scan_order=False)
        if result is not None:
            return result
    for form in chain(_inline_sibling_probes(before, after, row_bound), singleton_scalar_lookups(before, row_bound),
                      bound_boolean_filters(before)):
        result = proven_observation(form.snapshot, after, before_evaluation=True, row_bound=row_bound,
                                    schemas=(form.schemas, after_schemas), preserve_scan_order=False)
        if result is not None:
            return result
    return None


def correlated_bag_observation(before, after, row_bound):
    """Compare logical boundaries under an independently established bag observation."""
    if _same_parameterized_body(before, after, row_bound):
        return "bag"
    from .projection_congruence import projected_observation
    for form in folded_boolean_probes(before, after, row_bound):
        # The fold proves bag equality at the semijoin. Check the original
        # invocation, its consumer and every subsequent computation as well.
        if projected_observation(before, form, require_layout_change=False) is not None:
            return "bag"
    for form in scalar_domain_lookups(before, after, row_bound):
        if projected_observation(form, after, require_layout_change=False) is not None:
            return "bag"
    # Scalar inlining can stop at an Apply, including inside an IN set.
    # Derive a grouped lookup independently from each side and compare
    # the complete plans, including any surrounding membership filters.
    grouped = _grouped_lateral_lookups(before, row_bound)
    if grouped is not None and projected_observation(grouped, after, require_layout_change=False) is not None:
        return "bag"
    if grouped is not None or any(isinstance(s, ScalarSubplan) and s.dependencies for s in before.snapshot.plan.subplans):
        target = _grouped_lateral_lookups(after, row_bound)
        if grouped is not None:
            target = target or after
            if proven_observation(grouped.snapshot, target.snapshot, before_evaluation=True, row_bound=row_bound,
                                  schemas=(grouped.schemas, target.schemas), preserve_scan_order=False) is not None:
                return "bag"
        elif target is not None and subquery_observation(before, target.snapshot, target.schemas, row_bound) is not None:
            return "bag"
    direct = _grouped_lateral_lookups(before, row_bound, direct=True)
    if direct is not None:
        # Projection congruence keeps any surrounding scalar errors at
        # their original sites. The bag algebra instead checks totality.
        if projected_observation(direct, after, require_layout_change=False) is not None:
            return "bag"
        if proven_observation(direct.snapshot, after.snapshot, before_evaluation=True, row_bound=row_bound,
                              schemas=(direct.schemas, after.schemas), preserve_scan_order=False) is not None:
            return "bag"
    # EXISTS under OR can leave several correlated TRUE markers. Unlike
    # scalar probes, each one only needs the set of keys with a match.
    source = _distinct_lateral_probes(before, row_bound)
    target = _distinct_lateral_probes(after, row_bound)
    if source is not None or target is not None:
        lhs, rhs = source or before, target or after
        if projected_observation(lhs, rhs, require_layout_change=False) is not None:
            return "bag"
        result = proven_observation(lhs.snapshot, rhs.snapshot, before_evaluation=True, row_bound=row_bound,
                                    schemas=(lhs.schemas, rhs.schemas), preserve_scan_order=False)
        if result is not None:
            return result
    left = expand_lateral_joins(_inline_lateral_test(before), row_bound=row_bound)
    # An EXISTS subplan has no visible row position. In comparisons
    # between two relational forms keep the slice to match ROW_NUMBER.
    compares_exists = any(isinstance(s, ExistsSubplan) for s in left.snapshot.plan.subplans)
    right = expand_lateral_joins(_inline_lateral_test(after), reduce_exists=compares_exists, row_bound=row_bound)
    if left is not before or right is not after:
        result = proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
                                    schemas=(left.schemas, right.schemas), preserve_scan_order=False)
        if result is not None:
            return result
    if left.snapshot.plan.subplans:
        return subquery_observation(left, right.snapshot, right.schemas, row_bound)
    return None


def _and(terms):
    if not terms:
        return _TRUE
    return terms[0] if len(terms) == 1 else Expr("and", tuple(terms))


def _inline_lateral_test(validated):
    """Replace a positive filter conjunct inside a lateral body by a semijoin.

    IN passes a row iff some eligible member compares TRUE. A NULL
    member or needle cannot supply that match. NOT, OR and projected
    membership can distinguish FALSE from UNKNOWN and stay untouched.
    """
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or len(plan.subplans) != 1:
        return validated
    sub, = plan.subplans
    if (not isinstance(sub, (InSubplan, ExistsSubplan)) or sub.bound_body or len(sub.consumers) != 1
            or sub.predicate is not None and not _total_probe_expression(sub.predicate)):
        return validated
    nodes = plan.node_map()
    site = nodes[sub.consumers[0]]
    if (not isinstance(site, Filter) or not bag_consumer(site)
            or not any(isinstance(n, LateralApply) and site.id in _plan_descendants(nodes, n.right) for n in plan.nodes)
            or not bag_observed_nodes(validated, nodes, expand_lateral=True)[site.id]
            or not _closed_probe_input(sub.root, nodes, {site.id})):
        return validated
    terms = list(_conjuncts(site.predicate))
    binding = Expr("column", column=sub.binding)
    if binding not in terms:
        return validated
    terms.remove(binding)
    if any(sub.binding in expression_columns(term) for term in terms):
        return validated
    keys = ()
    if isinstance(sub, InSubplan):
        if (sub.element is not None or sub.lookup.type != sub.output.type
                or sub.lookup.type not in INTEGER_TYPES | STRING_TYPES):
            return validated
        keys = (JoinKey(sub.lookup.column, sub.output.column),)
    join = Join(fresh_names(validated)("matches"), site.input, sub.root, "left_semi", keys, sub.predicate or _TRUE)
    nodes[join.id] = join
    nodes[site.id] = replace(site, input=join.id, predicate=_and(terms))
    try:
        return ValidatedPlan(subquery_form(snapshot, nodes, nodes.keys(), ()))
    except SnapshotError:
        return validated


def _bind_inner(expr, keys):
    if expr.kind == "column" and expr.column in keys:
        return replace(expr, column=keys[expr.column])
    return replace(expr, args=tuple(_bind_inner(a, keys) for a in expr.args)) if expr.args else expr


def _inner_group_key(predicate, local, inner_schema, outer_type, *, allow_null_safe=False, integer_test_only=False):
    """Every disjunct must match this parameter to the same inner key."""
    common = None
    for branch in _disjuncts(predicate):
        terms = [t for t in _conjuncts(branch) if local in expression_columns(t)]
        if len(terms) != 1:
            return None
        term, = terms
        if (term.kind != "eq" or (term.null_safe and not allow_null_safe) or len(term.args) != 2 or
                any(a.kind != "column" for a in term.args)):
            return None
        key = next((a.column for a in term.args if a.column != local), None)
        if key not in inner_schema or common not in (None, key):
            return None
        if inner_schema[key].type != outer_type and not (
                integer_test_only and not term.null_safe
                and outer_type in INTEGER_TYPES and inner_schema[key].type in INTEGER_TYPES):
            return None
        common = key
    return common


def _presence_filter(selected, keys):
    """Expose the NULL test left by substituting a reflexive parameter key.

    Both callers have checked the key types and totality of the filter.
    Only a positive conjunct observes FALSE and NULL in the same way.
    Leave null-safe comparisons and expressions inside NOT/OR untouched.
    """
    rest, checks = [], []
    for term in _conjuncts(selected.predicate):
        if (term.kind == "eq" and not term.null_safe and term.args[0] == term.args[1]
                and term.args[0].kind == "column" and term.args[0].column in keys):
            checks.append(Expr("exists", term.args[:1]))
        else:
            rest.append(term)
    return replace(selected, predicate=_and(rest + checks)) if checks else selected


def _lookup_bindings(nodes, where, parameters):
    """Recognize the direct capture chain used by the grouped lookup proof."""
    inner = nodes[where.input]
    captures = {}
    while isinstance(inner, OuterBind):
        if inner.dependency in captures:
            return None
        captures[inner.dependency] = inner.local_column
        inner = nodes[inner.input]
    if captures.keys() == set(parameters):
        return inner, tuple(captures[k] for k in parameters)
    return None


def _filtered_parameter_rows(where, body, inner_schema, source, captures, keys, fresh):
    selected = replace(where, input=source, predicate=_bind_inner(where.predicate, captures))
    # Restore the filter's original names once. Keep the grouping fields
    # distinct as subsequent maps can rename or redefine any bound field.
    fields = tuple(copy_column(k, k) for k in inner_schema)
    bound = tuple(copy_column(name, value) for name, value in captures.items())
    keep = tuple(map(copy_column, keys, captures.values()))
    steps = [selected, Project(fresh("bindings"), selected.id, fields + bound + keep, False)]
    carry = tuple(copy_column(k, k) for k in keys)
    for step in body:
        if isinstance(step, Aggregate):
            # Deduplicate within each invocation. Keeping the parameter tuple
            # prevents equal values from different lookups from coalescing.
            steps.append(replace(step, input=steps[-1].id, keys=keys + step.keys))
        else:
            steps.append(replace(step, input=steps[-1].id, columns=step.columns + carry))
    return steps


def _boolean_body(validated):
    """Find a private relational body and the descriptors invoked inside it."""
    plan = validated.snapshot.plan
    if not any(isinstance(s, (ExistsSubplan, InSubplan)) and s.bound_body for s in plan.subplans):
        return None
    nodes = plan.node_map()
    main = _plan_descendants(nodes, plan.root)
    top = [s for s in plan.subplans if main.intersection(s.consumers)]
    if len(top) != 1 or not isinstance(top[0], (ExistsSubplan, InSubplan)) or not top[0].bound_body:
        return None
    owner, = top
    inside = _plan_descendants(nodes, owner.root)
    nested = tuple(s for s in plan.subplans if s is not owner)
    if any(not set(s.consumers) <= inside for s in nested):
        return None
    for sub in nested:
        inside |= _plan_descendants(nodes, sub.root)
    if main & inside:
        return None
    try:
        context = analyze_validated(validated)
    except AnalysisError:
        return None
    # Scalars at these binds must be plain typed values. An intermediate
    # aggregate state can carry more information than a query parameter.
    if any(b.type not in INTEGER_TYPES and b.type not in STRING_TYPES and b.type not in DATE_TIME_BOUNDS and b.type != BOOL
           for b in context.subplan_outer_binds[owner.binding]):
        return None
    if not all(_closed_probe_input(k, nodes, context.subplans_by_consumer) for k in context.subplan_closed_inputs[owner.binding]):
        return None
    return context, owner, nested, inside


def _parameterized_relation(validated, body, parameters, output):
    context, owner, nested, inside = body
    nodes = {n.id: n for n in validated.snapshot.plan.nodes if n.id in inside}
    for bind in context.subplan_outer_binds[owner.binding]:
        # A formal is constant within this invocation and arbitrary across
        # input tuples. Retain the local alias and original row scope.
        fields = tuple(copy_column(k, k) for k in context.schemas[bind.input])
        value = Expr("parameter", parameter=parameters[bind.dependency], result_type=bind.type, nullable=bind.nullable)
        nodes[bind.id] = Project(bind.id, bind.input, fields + (Projection(bind.local_column, value),), True)
    observable = Expr("column", column=owner.output.column) if isinstance(owner, InSubplan) else _TRUE
    project = Project(fresh_names(validated)("body_result"), owner.root, (Projection(output, observable),), False)
    plan = replace(validated.snapshot.plan, nodes=(*nodes.values(), project), root=project.id, output=(output,), subplans=nested)
    return ValidatedPlan(replace(validated.snapshot, plan=plan, unordered_result=True))


def _same_parameterized_body(before, after, row_bound):
    left, right = before.snapshot, after.snapshot
    if (left.stage_graph or right.stage_graph or left.semantic_mode or right.semantic_mode
            or not left.plan.subplans or not right.plan.subplans or before.output_schema != after.output_schema):
        return False
    first, second = _boolean_body(before), _boolean_body(after)
    if not first or not second or first[1].dependencies != second[1].dependencies:
        return False
    from .projection_congruence import same_boolean_enclosure
    if not same_boolean_enclosure(first[0], second[0], first[1], second[1]):
        return False
    occupied = query_parameters(left).keys() | query_parameters(right).keys()
    names = (f"$rbo_verifier_formal_{i}" for i in count())
    parameters = {k: next(n for n in names if n not in occupied) for k in first[1].dependencies}
    bindings = {s.binding for plan in (left.plan, right.plan) for s in plan.subplans}
    outputs = (f"$body_result_{i}" for i in count())
    output = next(name for name in outputs if name not in bindings)
    try:
        a = _parameterized_relation(before, first, parameters, output)
        b = _parameterized_relation(after, second, parameters, output)
    except SnapshotError:
        return False
    if a.output_schema != b.output_schema or query_parameters(a.snapshot) != query_parameters(b.snapshot):
        return False
    # Only total bag certificates can discharge the hole. Row examples or
    # matching the enclosure alone cannot establish the result of the call.
    if proven_observation(a.snapshot, b.snapshot, before_evaluation=True, row_bound=row_bound,
                          schemas=(a.schemas, b.schemas), preserve_scan_order=False) is not None:
        return True
    return subquery_observation(a, b.snapshot, b.schemas, row_bound) is not None


def _checked_comparison(context, source, term, guards, *, needle=None):
    """Trace a probe field and a checked scalar through a cross product."""
    nodes, schemas = context.nodes, context.schemas
    if term.kind != "eq" or term.null_safe or len(term.args) != 2 or any(a.kind != "column" for a in term.args):
        return None
    root, fields = copy_origins(nodes[source], nodes, schemas)
    cross = nodes[root]
    if not isinstance(cross, Join) or cross.kind != "cross" or cross.keys or cross.predicate != _TRUE:
        return None
    guard, right = copy_origins(nodes[cross.right], nodes, schemas)
    if guard not in guards or not _closed_probe_input(cross.left, nodes, {}):
        return None
    checked = {k for k, v in fields.items() if right.get(v) == guards[guard]}
    probe = {k for k, v in fields.items() if v in schemas[cross.left]}
    a, b = (arg.column for arg in term.args)
    if needle is not None and needle not in probe:
        return None
    if (a in probe and b in checked) or (b in probe and a in checked):
        return guard
    return None


def _scalar_count_fits(context, group, row_bound):
    """Keep the COUNT guard meaningful even when the probe can be much larger."""
    maximum = input_cardinality_bound(context.snapshot, group.input, row_bound, context.schemas)
    return maximum is not None and maximum < 1 << 64


def _distinct_count_source(context, guard, row_bound):
    """Find a bag whose distinct integer keys are counted by the scalar guard."""
    nodes = context.nodes
    group = nodes[nodes[guard].input]
    # counted_scalar established COUNT of a required field, so every
    # group counts once, including a group for the NULL key.
    _, unique = projection_chain(nodes, nodes[group.input])
    if (not isinstance(unique, Aggregate) or len(unique.keys) != 1
            or any(t.function != "distinct" for t in unique.aggregates)):
        return None
    if not _scalar_count_fits(context, group, row_bound):
        return None
    key, = unique.keys
    source = nodes[unique.input]
    kind = context.schemas[source.id][key].type
    if kind not in INTEGER_TYPES:
        return None
    while isinstance(source, Project):
        value = next(c.expression for c in source.columns if c.output == key)
        if value.kind in {"add", "sub"} and value.result_type == kind:
            # x + c, x - c and c - x permute the same fixed-width
            # integer domain even across wraparound. NULL stays NULL.
            a, b = value.args
            if a.kind == "literal":
                a, b = b, a
            if b.kind != "literal" or b.result_type != kind or type(b.value) is not int:
                return None
            value = a
        if value.kind != "column" or context.schemas[source.input][value.column].type != kind:
            return None
        source, key = nodes[source.input], value.column
    return closed_lookup(context.snapshot, nodes, source.id, key)


def _checked_join_form(context, guard, value, row_bound):
    """Fuse the only comparison of a global checked scalar with its private cross join."""
    from .logical_scalar import comparison_probe
    from .projection_congruence import _live_fields

    nodes = context.nodes
    source, field = guard, value
    while True:
        if len(context.parents[source]) != 1:
            return None
        parent_id, = context.parents[source]
        parent = nodes[parent_id]
        if not isinstance(parent, Project):
            break
        # Forwarding a value through a private alias preserves its sole use.
        if any(c.expression.kind != "column" for c in parent.columns):
            return None
        aliases = [c.output for c in parent.columns if c.expression.column == field]
        if len(aliases) != 1:
            return None
        source, field = parent.id, aliases[0]
    cross = parent
    if (not isinstance(cross, Join) or cross.kind != "cross" or cross.right != source
            or cross.keys or cross.predicate != _TRUE or len(context.parents[cross.id]) != 1):
        return None
    site_id, = context.parents[cross.id]
    site = nodes[site_id]
    if not isinstance(site, Filter) or site.predicate.null_safe:
        return None
    probe = comparison_probe(site.predicate, field, context.schemas[cross.left])
    if (probe is None or probe.nullable or probe.type not in INTEGER_TYPES
            or probe.type != context.schemas[guard][value].type
            or value in _live_fields(context, skip_predicates={site_id})[guard]):
        return None
    # counted_scalar established a keyless COUNT/MIN with one output
    # even on empty input. Each probe reaches the same comparison once.
    # With no probes the guarded right input remains in the same position.
    group = nodes[nodes[guard].input]
    if not _scalar_count_fits(context, group, row_bound):
        return None
    rewritten = dict(nodes)
    rewritten[site_id] = replace(cross, id=site_id, kind="inner", predicate=site.predicate)
    del rewritten[cross.id]
    return ValidatedPlan(subquery_form(context.snapshot, rewritten, rewritten, ()))


def _checked_range_form(context, guards, row_bound):
    """Move a pair of checked bounds onto the corresponding private join predicates."""
    from .projection_congruence import _live_fields
    nodes = context.nodes
    for site in nodes.values():
        if not isinstance(site, Filter) or site.predicate.kind != "and" or len(site.predicate.args) != 2:
            continue
        high = nodes[site.input]
        if not isinstance(high, Join) or not isinstance(low := nodes[high.left], Join):
            continue
        if (context.parents[high.id] != {site.id} or context.parents[low.id] != {high.id}
                or {low.right, high.right} != guards.keys()
                or any(j.kind != "cross" or j.keys or j.predicate != _TRUE or context.parents[j.right] != {j.id}
                       for j in (low, high))):
            continue
        first, second = site.predicate.args
        if (first.kind not in {"gt", "gte"} or second.kind not in {"lt", "lte"}
                or any(e.null_safe or len(e.args) != 2 or any(a.kind != "column" for a in e.args)
                       for e in (first, second))):
            continue
        probe = first.args[0].column
        if (probe not in context.schemas[low.left] or second.args[0].column != probe
                or first.args[1].column != guards[low.right] or second.args[1].column != guards[high.right]):
            continue
        kind = context.schemas[low.left][probe].type
        if kind not in INTEGER_TYPES or any(context.schemas[k][field].type != kind for k, field in guards.items()):
            continue
        live = _live_fields(context, skip_predicates={site.id})
        if any(field in live[k] for k, field in guards.items()):
            return None
        # Both scalar inputs produce one row. Every probe therefore
        # reaches the first comparison. Splitting AND can skip the second
        # comparison on UNKNOWN, so require that its check cannot fail
        # independently of the first one.
        a, b = (_distinct_count_source(context, k, row_bound) for k in (low.right, high.right))
        if (a is None or b is None or proven_observation(
                a, b, before_evaluation=True, row_bound=row_bound,
                schemas=(context.schemas, context.schemas), preserve_scan_order=False) != "bag"):
            return None
        rewritten = dict(nodes)
        rewritten[low.id] = replace(low, kind="inner", predicate=first)
        rewritten[site.id] = replace(high, id=site.id, kind="inner", predicate=second)
        del rewritten[high.id]
        return ValidatedPlan(subquery_form(context.snapshot, rewritten, rewritten, ()))
    return None


def _fused_scalar_comparisons(context, guards, row_bound):
    """Move predicates only onto private, keyless joins with singleton right inputs."""
    if context.snapshot.plan.subplans:
        return None
    if len(guards) == 2:
        return _checked_range_form(context, guards, row_bound)
    if len(guards) == 1:
        guard, = guards
        return _checked_join_form(context, guard, guards[guard], row_bound)
    return None


def _split_checked_filter(context, guards):
    """Split only at a leading test, retaining the checked Project at its original site."""
    from .projection_congruence import _live_fields
    nodes = context.nodes
    plan = context.snapshot.plan
    calls = {}
    for sub in plan.subplans:
        if (not isinstance(sub, InSubplan) or sub.dependencies or sub.predicate or sub.element or sub.bound_body
                or sub.nullable or sub.lookup.nullable or sub.output.nullable or len(sub.consumers) != 1
                or sub.lookup.type != sub.output.type or sub.lookup.type not in INTEGER_TYPES | STRING_TYPES):
            return None
        site, = sub.consumers
        if site in calls or not guards.keys().isdisjoint(_plan_descendants(nodes, sub.root)):
            return None
        calls[site] = sub
    fresh = fresh_names(context)
    rewritten = dict(nodes)
    uses = {}
    for node in plan.nodes:
        if (not isinstance(node, Filter) or node.predicate.kind != "and" or len(node.predicate.args) != 2):
            continue
        first, second = node.predicate.args
        if node.id in calls:
            # A total, two-valued IN as the first conjunct admits exactly
            # the rows on which the checked equality must be evaluated.
            sub = calls[node.id]
            if first != Expr("column", column=sub.binding):
                return None
            guard = _checked_comparison(context, node.input, second, guards, needle=sub.lookup.column)
            if guard is None:
                return None
            test = node.id
            key = JoinKey(sub.lookup.column, sub.output.column)
            semi = Join(fresh("members"), node.input, sub.root, "left_semi", (key,), _TRUE)
            rewritten[semi.id] = semi
            rewritten[node.id] = replace(node, input=semi.id, predicate=second)
        else:
            # Every left row contributes at least one result, even on a
            # miss. Moving its first comparison before the join preserves
            # demand. A NULL comparison can skip only a total residual.
            join = nodes[node.input]
            if (len(guards) != 1 or not isinstance(join, Join) or join.kind != "left" or join.predicate != _TRUE
                    or context.parents[join.id] != {node.id}
                    or not expression_columns(first) <= context.schemas[join.left].keys()):
                continue
            guard = _checked_comparison(context, join.left, first, guards)
            if guard is None:
                continue
            early = Filter(fresh("left_test"), join.left, first)
            test = early.id
            rewritten[early.id] = early
            rewritten[join.id] = replace(join, left=early.id)
            rewritten[node.id] = replace(node, predicate=second)
        if guard in uses:
            return None
        uses[guard] = test
    if uses.keys() != guards.keys() or any(rewritten[k] is nodes[k] for k in calls):
        return None
    form = ValidatedPlan(subquery_form(context.snapshot, rewritten, rewritten, ()))
    # The equality must be the only use of this partial field. In
    # particular, no join key, residual or second consumer of a shared
    # producer may depend on it, even through a chain of aliases.
    live = _live_fields(analyze_validated(form), skip_predicates=set(uses.values()))
    if any(field in live[k] for k, field in guards.items()):
        return None
    return form


def checked_filter_observation(before, after, row_bound, originals):
    """Compare the guarded sites as well as the complete successful bags."""
    from .projection_congruence import _total_at_site, projected_observation

    if (after.snapshot.plan.subplans or before.snapshot.semantic_mode or after.snapshot.semantic_mode
            or not any(isinstance(n, Project) and any(c.require_at_most_one is not None for c in n.columns)
                       for n in before.snapshot.plan.nodes)
            or any(s.stage_graph or not has_only_blocking_limits(s) for s in originals)):
        return None
    forms = []
    checks = []
    try:
        for side in (before, after):
            snapshot = side.snapshot
            # A Decimal conversion outside the integer range returns NULL.
            # Check its operands as well as the conversion itself.
            if any(e.kind != "decimal_to_int" and not _total_at_site(replace(e, args=())) and not (
                    e.kind == "stable_pickle" and e.source_type in INTEGER_TYPES)
                   for e in snapshot_expressions(snapshot)):
                return None
            nodes = snapshot.plan.node_map()
            guards = {}
            for node in snapshot.plan.nodes:
                if not isinstance(node, (EmptySource, Scan, Filter, Project, Aggregate, Join, UnionAll)):
                    return None
                if isinstance(node, Scan) and node.pushed_limit is not None:
                    return None
                if isinstance(node, Aggregate) and (node.phase != "undefined" or any(t.unwrap for t in node.aggregates)):
                    return None
                if not isinstance(node, Project):
                    continue
                if node.logical_window or any(c.require_total or c.error_on_null for c in node.columns):
                    return None
                for c in node.columns:
                    if c.require_at_most_one is not None:
                        if node.id in guards or counted_scalar(nodes, node, c, side.schemas) is None:
                            return None
                        guards[node.id] = c.output
                        nodes[node.id] = replace(node, columns=tuple(
                            replace(item, require_at_most_one=None) for item in node.columns))
            checks.append(guards)
            forms.append(subquery_form(snapshot, nodes, nodes, snapshot.plan.subplans))
        if len(checks[0]) != len(checks[1]) or len(checks[0]) > 16:
            return None
        context = analyze_validated(before)
        transformed = _fused_scalar_comparisons(context, checks[0], row_bound)
        if transformed is not None:
            # Each right side emits exactly one row even on empty input.
            # The keyless join visits each left occurrence once. Applying
            # the same comparisons there instead of in a following filter
            # preserves the live stream, including duplicates. Replay the
            # same reduction visits and merges through the unchanged DAG.
            if projected_observation(transformed, after, require_layout_change=False, preserve_traits=True) == "bag":
                return "bag"
        else:
            transformed = _split_checked_filter(context, checks[0])
        if transformed is None or projected_observation(transformed, after, require_layout_change=False) != "bag":
            return None
        left, right = map(ValidatedPlan, forms)
    except (AnalysisError, SnapshotError):
        return None
    # Other changes can reorder joined rows. Check ordinary values and
    # reductions separately with no scan-order assumption.
    return proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
                              schemas=(left.schemas, right.schemas), preserve_scan_order=False)


def _repeatable_body_node(node):
    if isinstance(node, (OuterBind, Scan)):
        return isinstance(node, OuterBind) or (node.pushed_limit is None and (
            node.predicate is None or _total_probe_expression(node.predicate)))
    if isinstance(node, Project):
        return not node.logical_window and all(
            (c.expression.kind == "void" or _total_probe_expression(c.expression)) and not c.error_on_null
            and not c.require_total and c.require_at_most_one is None for c in node.columns
        )
    return bag_consumer(node)


def _singleton_scalar_body(context, sub, stable_group):
    """Prove at most one row and a repeatable result for each parameter tuple."""
    nodes = context.nodes
    body = _plan_descendants(nodes, sub.root)
    root = nodes[sub.root]
    while isinstance(root, (Filter, Project, Sort)):
        root = nodes[root.input]
    if not (isinstance(root, Aggregate) and not root.keys and not root.distinct_all):
        return False
    for ident in body:
        n = nodes[ident]
        if isinstance(n, Aggregate):
            if n.phase != "undefined" or not stable_group(ident):
                return False
        elif not _repeatable_body_node(n):
            return False
    for nested in context.snapshot.plan.subplans:
        if nested is sub:
            continue
        if (not isinstance(nested, (InSubplan, ExistsSubplan)) or nested.bound_body
                or not set(nested.consumers) <= body
                or not _closed_probe_input(nested.root, nodes, context.subplans_by_consumer)
                or nested.predicate and not _total_probe_expression(nested.predicate)
                or isinstance(nested, InSubplan) and nested.element and not _total_probe_expression(nested.element)):
            return False
    return True


def scalar_domain_lookups(before, after, row_bound):
    """Attach the scalar result for each distinct tuple reaching its consumer."""
    left, right = before.snapshot, after.snapshot
    if (left.stage_graph or right.stage_graph or left.semantic_mode or right.semantic_mode
            or not any(isinstance(n, LateralApply) for n in right.plan.nodes)):
        return
    scalars = [s for s in left.plan.subplans if isinstance(s, ScalarSubplan)]
    if len(scalars) != 1 or not scalars[0].dependencies or len(scalars[0].consumers) != 1:
        return
    sub, = scalars
    try:
        context = analyze_validated(before)
    except AnalysisError:
        return
    nodes = context.nodes
    consumer = nodes[sub.consumers[0]]
    stable_group = order_independent_groups(context, row_bound, 4 * (len(nodes) + len(right.plan.nodes)))
    if (not isinstance(consumer, (Filter, Project)) or not bag_consumer(consumer)
            or not bag_observed_nodes(before, nodes, stable_group=stable_group).get(consumer.id)
            or not _closed_probe_input(consumer.input, nodes, context.subplans_by_consumer)
            or not _singleton_scalar_body(context, sub, stable_group)):
        return
    outer = context.schemas[consumer.input]
    param_types = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {BOOL}
    if any(outer[k].type not in param_types or outer[k].integral_avg_rank for k in sub.dependencies):
        return
    inner = right.plan.node_map()
    tried = set()
    for join in right.plan.nodes:
        if not isinstance(join, Join) or join.kind != "left" or not isinstance(inner[join.right], LateralApply):
            continue
        model = inner[join.right]
        domain = inner[model.left]
        # Borrow the target's parameter spelling and key order only. All
        # data, scalar computations and consumers come from the original.
        keys = {k.left: k.right for k in join.keys}
        if (not isinstance(domain, Aggregate) or set(keys) != set(sub.dependencies)
                or len(join.keys) != len(keys) or len(domain.keys) != len(keys)
                or set(keys.values()) != set(domain.keys) or not set(keys.values()).isdisjoint(before.schemas[sub.root])
                or any(not k.matches_copy(outer[k.left]) for k in join.keys)
                or (join.keys, domain.keys) in tried):
            continue
        tried.add((join.keys, domain.keys))
        fresh = fresh_names(before)
        params = Project(fresh("parameters"), consumer.input,
                         tuple(copy_column(keys[k], k) for k in sub.dependencies), True)
        distinct = Aggregate(fresh("domain"), params.id, domain.keys, (), "undefined", False)
        binds = context.subplan_outer_binds[sub.binding]
        lateral = LateralApply(fresh("apply"), distinct.id, sub.root, tuple((b.id, keys[b.dependency]) for b in binds))
        value = copy_column(sub.binding, sub.output.column)
        # Keep domain keys disjoint from the outer columns, including a
        # target that happens to use an outer name for a parameter.
        names = {k: fresh("key") for k in domain.keys}
        right_fields = Project(fresh("result"), lateral.id, (value, *(copy_column(v, k) for k, v in names.items())), False)
        match = tuple(replace(k, right=names[k.right]) for k in join.keys)
        attach = Join(fresh("attach"), consumer.input, right_fields.id, "left", match, _TRUE)
        use = replace(consumer, input=attach.id)
        steps = [params, distinct, lateral, right_fields, attach]
        if isinstance(use, Filter):
            # A scalar call's virtual lane expires at the filter. Drop it
            # and the domain keys before any subsequent operator sees them.
            filtered = replace(use, id=fresh("filter"))
            steps.append(filtered)
            use = Project(consumer.id, filtered.id, tuple(copy_column(k, k) for k in outer), False)
        rebuilt = dict(nodes)
        for b in binds:
            rebuilt[b.id] = replace(b, dependency=keys[b.dependency], output=b.local_column)
        rebuilt.update((n.id, n) for n in (*steps, use))
        try:
            yield ValidatedPlan(subquery_form(left, rebuilt, rebuilt.keys(), tuple(s for s in left.plan.subplans if s is not sub)))
        except SnapshotError:
            continue


def folded_boolean_probes(before, after, row_bound):
    """Recognize a semijoin against a Boolean body evaluated per distinct parameter tuple."""
    left, right = before.snapshot, after.snapshot
    if (left.stage_graph or right.stage_graph or left.semantic_mode or right.semantic_mode
            or len(left.plan.subplans) != 1 or right.plan.subplans):
        return
    sub, = left.plan.subplans
    if not isinstance(sub, (InSubplan, ExistsSubplan)) or not sub.bound_body:
        return
    nodes = right.plan.node_map()
    safe = bag_observed_nodes(after, nodes)
    for probe in right.plan.nodes:
        if not (isinstance(probe, Join) and probe.kind == "left_semi" and safe[probe.id] and probe.predicate == _TRUE):
            continue
        apply = nodes[probe.right]
        if not isinstance(apply, LateralApply):
            continue
        domain = nodes[apply.left]
        if not (isinstance(domain, Aggregate) and domain.phase == "undefined" and domain.keys
                and not domain.aggregates and not domain.distinct_all):
            continue
        source, outer = copy_origins(nodes[probe.left], nodes, after.schemas)
        base, inner = copy_origins(nodes[domain.input], nodes, after.schemas)
        if source != base or not _closed_probe_input(source, nodes, {}):
            continue
        captures = {}
        for key in probe.keys:
            if key.right not in domain.keys or outer[key.left] != inner[key.right]:
                continue
            column = after.schemas[probe.left][key.left]
            if key.matches_copy(column):
                captures[key.right] = key.left
        if (captures.keys() != set(domain.keys) or set(captures.values()) != set(sub.dependencies)
                or len(captures) != len(sub.dependencies) or set(dict(apply.bindings).values()) != captures.keys()):
            continue

        # Every actual parameter tuple is represented once, including NULL.
        # Extra join conditions must implement exactly the membership test.
        other = [k for k in probe.keys if k.right not in captures]
        if len(probe.keys) != len(domain.keys) + len(other):
            continue
        descriptor = replace(sub, root=apply.right, consumers=(probe.id,))
        if isinstance(sub, InSubplan):
            if len(other) != 1 or not other[0].sql_equality:
                continue
            key, = other
            field = after.schemas[apply.right][key.right]
            lookup = after.schemas[probe.left][key.left]
            descriptor = replace(descriptor, output=SubplanOutput(key.right, field.type, field.nullable),
                                 lookup=SubplanOutput(key.left, lookup.type, lookup.nullable))
        elif other:
            continue

        body = _plan_descendants(nodes, apply.right)
        if not all(_repeatable_body_node(nodes[i]) for i in body):
            # Two equal outer rows may choose different tied inner rows.
            # Deduplicating such invocations requires uniqueness of the tuple.
            if input_cardinality_bound(right, probe.left, row_bound, after.schemas,
                                       group_columns=sub.dependencies) != 1:
                continue
            # Both invocation conventions share only deterministic closed inputs.
            try:
                closed = analyze_validated(after).lateral_closed_inputs[apply.id]
            except AnalysisError:
                continue
            if not all(_closed_probe_input(i, nodes, {}) for i in closed):
                continue
        rewritten = dict(nodes)
        for site, parameter in apply.bindings:
            bind = nodes[site]
            rewritten[site] = replace(bind, dependency=captures[parameter], output=bind.local_column)
        rewritten[probe.id] = Filter(probe.id, probe.left, Expr("column", column=sub.binding))
        keep = _plan_descendants(rewritten, right.plan.root) | body
        try:
            yield ValidatedPlan(subquery_form(right, rewritten, keep, (descriptor,)))
        except SnapshotError:
            continue


def _direct_group_result(grouped, projects, outputs, fresh):
    """Carry the group keys through the scalar computation on matching rows."""
    if not null_on_empty_group(grouped, projects, outputs):
        return None
    fields = tuple(copy_column(k, k) for k in grouped.keys)
    steps = [grouped]
    for node in projects:
        steps.append(replace(node, id=fresh("value"), input=steps[-1].id, columns=node.columns + fields))
    return steps


def _direct_lateral_group(attach, apply, nodes, schemas, grouped, parameters, projects, fresh):
    """Fuse the domain and its consumer only if every probe has exactly one tuple."""
    domain = nodes[apply.left]
    if (attach.predicate != _TRUE or not is_key_only_group(domain)
            or set(domain.keys) != parameters.keys() or len(attach.keys) != len(parameters)
            or {k.right for k in attach.keys} != parameters.keys()):
        return None
    outer, probes = copy_origins(nodes[attach.left], nodes, schemas)
    base, fields = copy_origins(nodes[domain.input], nodes, schemas)
    if outer != base:
        return None
    bindings = {}
    for key in attach.keys:
        slot = schemas[attach.left][key.left]
        if (fields[key.right] != probes[key.left]
                or not key.matches_copy(slot)):
            return None
        bindings[key.right] = key.left

    # Every field exposed by Apply, including hidden fields, must agree
    # when the grouped input is empty. Preserve the domain key on a miss
    # by copying the original probe value instead of the padded NULL.
    payload = schemas[apply.id].keys() - parameters.keys()
    steps = _direct_group_result(grouped, projects, payload, fresh)
    if steps is None:
        return None
    match = tuple(replace(k, right=parameters[k.right]) for k in attach.keys)
    steps.append(replace(attach, id=fresh("lookup"), right=steps[-1].id, keys=match))
    outputs = tuple(copy_column(k, bindings.get(k, k)) for k in schemas[attach.id])
    steps.append(Project(attach.id, steps[-1].id, outputs, False))
    return steps


def _grouped_lateral_lookup(apply, nodes, schemas, fresh, stable_group, attach=None):
    """Replace per-row scalar aggregation by a lookup in the grouped inner bag."""
    from .projection_congruence import _total_at_site
    outputs, group = projection_chain(nodes, nodes[apply.right])
    if not is_scalar_group(group):
        return None
    inputs, where = projection_chain(nodes, nodes[group.input])
    if not isinstance(where, Filter) or not bag_consumer(where):
        return None
    inputs, outputs = tuple(inputs), tuple(outputs)
    if not all(bag_consumer(p, total=_total_at_site) for p in (*inputs, *outputs)):
        return None
    if not isinstance(nodes[where.input], OuterBind):
        return None
    parsed = lateral_body(apply, where, nodes, stable_group=stable_group)
    if parsed is None:
        return None
    inner, local, _ = parsed
    params = tuple(local.values())
    if len(set(params)) != len(params):
        return None
    outer = nodes[apply.left]
    # A DISTINCT domain has already evaluated every parameter as a grouping
    # key. Preserve that very producer, including its shared inputs and errors.
    # Otherwise require a total outer bag before changing when its keys are read.
    if not (isinstance(outer, Aggregate) and outer.phase == "undefined" and not outer.distinct_all
            and not outer.aggregates and set(params) == set(outer.keys)) and not _closed_probe_input(outer.id, nodes, {}):
        return None
    outer_schema, inner_schema = schemas[outer.id], schemas[inner.id]
    compares = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys() | {BOOL}
    if any(outer_schema[d].type not in compares or outer_schema[d].integral_avg_rank for d in params):
        return None
    source_keys = tuple(_inner_group_key(where.predicate, name, inner_schema, outer_schema[d].type, allow_null_safe=True)
                        for name, d in local.items())
    if None in source_keys:
        return None
    # Each surviving inner row determines its own tuple of parameter values.
    # Retain the predicate. A NULL group survives exactly the disjuncts
    # that accept NULL, and the restoring join matches it to a NULL parameter.
    keys = tuple(fresh("inner_key") for _ in params)
    steps = _filtered_parameter_rows(replace(where, id=fresh("matching")),
                                     (replace(p, id=fresh("values")) for p in inputs), inner_schema, inner.id,
                                     dict(zip(local, source_keys)), keys, fresh)
    grouped = grouped_aggregate(replace(group, id=fresh("by_key")), steps[-1].id, keys, schemas[group.input])
    if attach is not None:
        direct = _direct_lateral_group(attach, apply, nodes, schemas, grouped, dict(zip(params, keys)), outputs, fresh)
        if not direct:
            return None
        steps[0] = _presence_filter(steps[0], source_keys)
        steps.extend(direct)
    else:
        steps.extend(restore_lateral_groups(apply, schemas, grouped, zip(params, keys), outputs, fresh))
    return steps, grouped.id


def _grouped_lateral_lookups(validated, row_bound, *, direct=False):
    from .projection_congruence import _total_at_site
    snapshot = validated.snapshot
    if (snapshot.stage_graph or snapshot.semantic_mode or not any(isinstance(n, LateralApply) for n in snapshot.plan.nodes)
            or any(not isinstance(s, InSubplan) or s.bound_body or s.dependencies or s.element or s.predicate
                   for s in snapshot.plan.subplans)):
        return None
    try:
        context = analyze_validated(validated)
    except AnalysisError:
        return None
    nodes = context.nodes
    stable = order_independent_groups(context, row_bound, 4 * len(nodes))
    fresh = fresh_names(validated)
    rewritten = dict(nodes)
    groups = {}
    # A closed membership set observes the bag at its root. Keep its exact
    # consumer and binding. A call in the parameterized body could instead
    # move across the lookup, changing when that call is evaluated.
    members = snapshot.plan.subplans
    consumers = {c for s in members for c in s.consumers}
    attachments = {}
    if direct:
        uses = Counter(child for n in nodes.values() for child in plan_node_inputs(n))
        uses.update(s.root for s in members)
        attachments = {n.right: n for n in nodes.values() if isinstance(n, Join) and n.kind == "left"
                       and uses[n.right] == 1 and n.id not in consumers}
    for key, node in nodes.items():
        if isinstance(node, LateralApply):
            if consumers and not consumers.isdisjoint(_plan_descendants(nodes, node.right)):
                return None
            attach = attachments.get(key)
            if direct and attach is None:
                continue
            change = _grouped_lateral_lookup(node, nodes, context.schemas, fresh, stable, attach)
            if change is not None:
                steps, group = change
                rewritten.update((n.id, n) for n in steps)
                groups[attach.id if attach else key] = group
    if not groups:
        return None
    try:
        keep = _plan_descendants(rewritten, snapshot.plan.root)
        for sub in members:
            keep = keep.union(_plan_descendants(rewritten, sub.root))
        form = ValidatedPlan(subquery_form(snapshot, rewritten, keep, members))
        # The decorrelated plan can visit a group no outer row asks for.
        # Prove totality and visitation independence on the entire new input.
        normalized = analyze_validated(form)
        stable = order_independent_groups(normalized, row_bound, 4 * len(form.schemas))
        # Check consumers of the replacement site (the Apply or its
        # enclosing left join). Each lookup returns one row per probe.
        # This lets the bag proof bound downstream aggregates by key.
        safe = bag_observed_nodes(form, normalized.nodes, stable_group=stable, total=_total_at_site,
                                  bag_roots=(s.root for s in members))
        if all(safe.get(key) and g in form.schemas and stable(g) for key, g in groups.items()):
            return form
    except (AnalysisError, SnapshotError):
        pass
    return None


def _distinct_lateral_probe(join, nodes, schemas, fresh):
    """Derive the hit set for an EXISTS probe of its own DISTINCT domain."""
    if not join.keys or any(not k.sql_equality for k in join.keys):
        return ()
    marked = nodes[join.right]
    if isinstance(join, MarkJoin):
        # EXISTS consumes just the presence of a match. There is no
        # key-only GROUP BY, nor a synthetic TRUE payload to restore.
        if join.mark_keys or not isinstance(marked, LateralApply):
            return ()
        apply = marked
        params = tuple(k.right for k in join.keys)
    else:
        if join.kind != "left" or join.predicate != _TRUE or not isinstance(marked, Project) or not bag_consumer(marked):
            return ()
        aliases = {c.output: c.expression.column for c in marked.columns if c.expression.kind == "column"}
        if any(c.output not in aliases and c.expression != _TRUE for c in marked.columns):
            return ()
        hits = nodes[marked.input]
        if not is_key_only_group(hits) or not isinstance(apply := nodes[hits.input], LateralApply):
            return ()
        params = tuple(aliases.get(k.right) for k in join.keys)
        if set(params) != set(hits.keys):
            return ()
    domain = nodes[apply.left]
    if not is_key_only_group(domain) or len(set(params)) != len(params) or set(params) != set(domain.keys):
        return ()
    # The same producer must supply the entire tuple. Independent projections
    # of the same table can have different filters, limits or row choices.
    base, probes = copy_origins(nodes[join.left], nodes, schemas)
    producer, inputs = copy_origins(nodes[domain.input], nodes, schemas)
    if base != producer or any(probes[k.left] != inputs[d] for k, d in zip(join.keys, params)):
        return ()
    where = nodes[apply.right]
    if not isinstance(where, Filter) or not isinstance(nodes[where.input], OuterBind):
        return ()
    parsed = lateral_body(apply, where, nodes)
    if parsed is None:
        return ()
    inner, local, _ = parsed
    if len(local) != len(params) or set(local.values()) != set(params):
        return ()
    keys = {}
    for name, d in local.items():
        field = schemas[domain.id][d]
        if field.type not in INTEGER_TYPES | STRING_TYPES or field.integral_avg_rank:
            return ()
        keys[name] = _inner_group_key(where.predicate, name, schemas[inner.id], field.type)
        if keys[name] is None:
            return ()
    # Each successful invocation fixes every parameter to an inner key.
    # Keep the entire predicate, including k = k to reject NULL. Keys not
    # requested by the domain cannot match the left side of this join.
    matches = Filter(fresh("matches"), inner.id, _bind_inner(where.predicate, keys))
    if isinstance(join, MarkJoin):
        matches = _presence_filter(matches, keys.values())
        lookup = {d: keys[k] for k, d in local.items()}
        probes = tuple(replace(k, right=lookup[k.right]) for k in join.keys)
        return matches, replace(join, right=matches.id, keys=probes)
    values = Project(fresh("keys"), matches.id, tuple(copy_column(d, keys[k]) for k, d in local.items()), False)
    distinct = replace(hits, id=fresh("hits"), input=values.id)
    flags = replace(marked, id=fresh("marked"), input=distinct.id)
    return matches, values, distinct, flags, replace(join, right=flags.id)


def distinct_lateral_form(validated):
    """Return a candidate and the lookup joins whose consumers still need checking."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or plan.subplans or not any(isinstance(n, LateralApply) for n in plan.nodes):
        return None
    nodes = plan.node_map()
    fresh = fresh_names(validated)
    rewritten = dict(nodes)
    changed = set()
    for node in plan.nodes:
        if isinstance(node, (Join, MarkJoin)):
            steps = _distinct_lateral_probe(node, nodes, validated.schemas, fresh)
            if steps:
                rewritten.update((n.id, n) for n in steps)
                changed.add(node.id)
    if not changed:
        return None
    keep = _plan_descendants(rewritten, plan.root)
    if any(isinstance(rewritten[key], LateralApply) for key in keep):
        return None
    try:
        form = ValidatedPlan(subquery_form(snapshot, rewritten, keep, ()))
        if all(key in form.schemas and form.schemas[key] == validated.schemas[key] for key in changed):
            return form, changed
    except SnapshotError:
        pass
    return None


def _distinct_lateral_probes(validated, row_bound):
    from .projection_congruence import _total_at_site
    candidate = distinct_lateral_form(validated)
    if candidate is None:
        return None
    form, changed = candidate
    try:
        context = analyze_validated(form)
        stable = order_independent_groups(context, row_bound, 4 * len(form.schemas))
        safe = bag_observed_nodes(form, context.nodes, stable_group=stable, total=_total_at_site)
        # An EXISTS mark emits one row per left occurrence in its input
        # order. Its right side is total and only contributes a Boolean,
        # so the reduction cannot change the sequence fed to a LIMIT.
        # A left join still needs a bag-only consumer on every path.
        if all(isinstance(context.nodes[key], MarkJoin) or safe.get(key) for key in changed):
            return form
    except (AnalysisError, SnapshotError):
        pass
    return None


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
    eligible = Filter(fresh("eligible"), consumer.input, _and(terms))
    project = Project(fresh("lookup_column"), eligible.id, (copy_column(key, sub.lookup.column),), False)
    domain = Aggregate(fresh("lookup_domain"), project.id, (key,), (), "undefined", False)
    # Every eligible outer key is in the domain. For that key, testing IN
    # after this intersection has exactly the original truth value.
    members = Join(fresh("members"), sub.root, domain.id, "inner", (JoinKey(sub.output.column, key),), _TRUE)
    descriptor = replace(sub, root=members.id, output=replace(sub.output, column=key))
    yield replace(snapshot, plan=replace(plan, nodes=(*plan.nodes, eligible, project, domain, members), subplans=(descriptor,)))


def _closed_boolean_input(validated, root, nodes, consumers):
    """A repeatable bag, including the counted and joined results of earlier Boolean lookups."""
    for ident in _plan_descendants(nodes, root):
        node = nodes[ident]
        if ident in consumers:
            return False
        if isinstance(node, Aggregate):
            if (node.phase != "undefined" or node.distinct_all
                    or any(validated.schemas[node.input][k].type not in INTEGER_TYPES | STRING_TYPES | {BOOL} for k in node.keys)
                    or any(t.function != "count" or t.distinct or t.unwrap or t.state is not None for t in node.aggregates)):
                return False
        elif isinstance(node, Scan):
            if node.pushed_limit is not None or node.predicate and not _total_probe_expression(node.predicate):
                return False
        elif not isinstance(node, EmptySource) and not (isinstance(node, (Project, Filter, Join, UnionAll)) and bag_consumer(node)):
            return False
    return True


def _scalar_groups_hide_order(context, site, stable_group):
    """Every use must consume the same bag before reaching a single-row reduction."""
    pending, seen = [site], set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        if key == context.snapshot.plan.root:
            return False
        for parent in context.parents[key]:
            node = context.nodes[parent]
            if isinstance(node, Aggregate):
                if (any(t.state is not None or (parent, t.output) in context.decimal_sum_state_producers for t in node.aggregates)
                        or not stable_group(parent)):
                    return False
                # With no grouping keys, zero or one output rows are possible.
                # Both the values and the absence of an empty partial are fixed.
                if not node.keys:
                    continue
            elif not isinstance(node, (Project, Filter)) or not bag_consumer(node):
                return False
            pending.append(parent)
    return True


def _boolean_input_plan(context, site, columns):
    plan = context.snapshot.plan
    inputs = _plan_descendants(context.nodes, site)
    for sub in plan.subplans:
        inputs |= _plan_descendants(context.nodes, sub.root)
    selected = replace(plan, nodes=tuple(n for n in plan.nodes if n.id in inputs), root=site, output=columns)
    return replace(context.snapshot, plan=selected, unordered_result=True)


def grouped_boolean_observation(before, after, row_bound):
    """Prove the filtered rows and then compare every use of their common bag."""
    left, right = before.snapshot, after.snapshot
    calls = left.plan.subplans
    if (not calls or right.plan.subplans or left.stage_graph or right.stage_graph or left.semantic_mode or right.semantic_mode
            or left.tables != right.tables or left.unordered_result != right.unordered_result
            or before.output_schema != after.output_schema or left.plan.output != right.plan.output):
        return None
    sites = {c for s in calls for c in s.consumers}
    if len(sites) != 1 or not any(isinstance(n, Aggregate) and not n.keys for n in left.plan.nodes):
        return None
    site, = sites
    nodes = left.plan.node_map()
    use = nodes[site]
    if (not isinstance(use, Filter) or not bag_consumer(use) or not _closed_boolean_input(before, use.input, nodes, sites)
            or any(not isinstance(s, (InSubplan, ExistsSubplan)) or s.bound_body
                   or s.predicate and not _total_probe_expression(s.predicate)
                   or isinstance(s, InSubplan) and s.element and not _total_probe_expression(s.element)
                   or not _closed_boolean_input(before, s.root, nodes, sites) for s in calls)):
        return None
    candidates = [n for n in right.plan.nodes if isinstance(n, Join) and n.kind in {"left_semi", "left_anti", "right_semi", "right_anti"}
                  and after.schemas[n.id] == before.schemas[site]]
    if not candidates:
        return None
    from .projection_congruence import same_enclosure
    try:
        a, b = analyze_validated(before), analyze_validated(after)
        work = 4 * (len(a.nodes) + len(b.nodes))
        if not _scalar_groups_hide_order(a, site, order_independent_groups(a, row_bound, work)):
            return None
        stable = order_independent_groups(b, row_bound, work)
        columns = tuple(before.schemas[site])
        first = ValidatedPlan(_boolean_input_plan(a, site, columns))
        for candidate in candidates:
            target = candidate.id
            if not _closed_boolean_input(after, target, b.nodes, ()) or not _scalar_groups_hide_order(b, target, stable):
                continue
            second = ValidatedPlan(_boolean_input_plan(b, target, columns))
            if not same_enclosure(a, b, inputs=((first,), (second,))):
                continue
            if proven_observation(first.snapshot, second.snapshot, before_evaluation=True, row_bound=row_bound,
                                  schemas=(first.schemas, second.schemas), preserve_scan_order=False) == "bag":
                return "sequence" if a.logical_result_ordered() else "bag"
    except (AnalysisError, SnapshotError):
        pass
    return None


def _inlined_probe(validated, sub, nodes, fresh, *, drop_binding=False):
    snapshot = validated.snapshot
    remaining = tuple(s for s in snapshot.plan.subplans if s != sub)
    if drop_binding:
        # A virtual value expires at its Filter. A physical column carrying
        # the same name must not shadow a field on a later join's other port.
        site, = sub.consumers
        filtered = replace(nodes[site], id=fresh("filter"))
        nodes[filtered.id] = filtered
        nodes[site] = Project(site, filtered.id, tuple(copy_column(k, k) for k in validated.schemas[site]), False)
        remaining = tuple(replace(s, consumers=(filtered.id,)) if s.consumers == (site,) else s for s in remaining)
    keep = _plan_descendants(nodes, snapshot.plan.root)
    for sibling in remaining:
        keep |= _plan_descendants(nodes, sibling.root)
    return subquery_form(snapshot, nodes, keep, remaining)


def _inline_sibling_probes(validated, after, row_bound):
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
                or not _closed_boolean_input(validated, sub.root, nodes, sites)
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
    for selected in plan.subplans:
        if selected.binding in survivors:
            continue
        sub = next(s for s in validated.snapshot.plan.subplans if s.binding == selected.binding)
        forms = (membership_values(validated, row_bound, sub, domain_input=domain) if isinstance(sub, InSubplan)
                 else domain_exists_probes(validated, sub))
        form = next(forms, None)
        if form is None:
            # The algebra can compare a surviving call with its target form
            # directly, for example EXISTS with COUNT over a nonempty prefix.
            continue
        try:
            validated = ValidatedPlan(form)
        except SnapshotError:
            return
        # A later IN may already match a direct semijoin. Comparing here
        # avoids building a second, unnecessary domain for that predicate.
        yield validated


def _matching_parameters(validated, sub, outer, names, fresh, *, inner_keys):
    """Produce matching inner rows with their complete parameter tuple."""
    if inner_keys:
        # A TRUE arm fixes every parameter to a non-NULL inner column.
        # Retain k = k after substitution to reject NULL even when the
        # final lookup uses NULL-safe equality. No outer domain is needed.
        inner = validated.schemas[sub.root]
        if sub.predicate is None or not inner.keys().isdisjoint(names):
            return None
        mapping = {d: _inner_group_key(sub.predicate, d, inner, outer[d].type) for d in names}
        if None in mapping.values():
            return None
        selected = Filter(fresh("matches"), sub.root, _bind_inner(sub.predicate, mapping))
        outputs = tuple(copy_column(k, mapping[d]) for d, k in names.items())
        fields = tuple(copy_column(k, k) for k in inner)
        return [selected, Project(fresh("parameters"), selected.id, fields + outputs, False)]

    # Evaluate the predicate for every actual tuple, including NULLs.
    source = validated.snapshot.plan.node_map()[sub.consumers[0]].input
    outputs = tuple(copy_column(k, d) for d, k in names.items())
    params = Project(fresh("parameters"), source, outputs, False)
    domain = Aggregate(fresh("domain"), params.id, tuple(names.values()), (), "undefined", False)
    matched = Join(fresh("matches"), domain.id, sub.root, "inner", (), _bind_inner(sub.predicate or _TRUE, names))
    return [params, domain, matched]


def _false_on_missing(optional):
    branches = (optional, Expr("bound", depth=0), replace(_TRUE, value=False))
    return Expr("if_present", branches, result_type=BOOL, nullable=False)


def _boolean_consumer(validated, nodes, consumer):
    # A total Boolean lookup is single-valued even for a missing group.
    # An unordered scan can thus feed a terminal slice after this consumer.
    return (isinstance(consumer, (Filter, Project)) and bag_consumer(consumer)
            and (bag_observed_nodes(validated, nodes).get(consumer.id)
                 or _terminal_lookup_slice(validated.snapshot, nodes, consumer)))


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
            or not _closed_boolean_input(validated, consumer.input, nodes, sites)
            or not _closed_boolean_input(validated, sub.root, nodes, sites)):
        return
    outer = validated.schemas[consumer.input]
    used = expression_columns(sub.predicate)
    parameters = tuple(k for k in sub.dependencies if k in used)
    if (not parameters or not set(parameters).isdisjoint(validated.schemas[sub.root])
            or any(outer[k].type not in INTEGER_TYPES | STRING_TYPES for k in parameters)):
        return
    mark_keys = ()
    if isinstance(sub, InSubplan):
        if (sub.element is not None or sub.lookup.type != sub.output.type
                or sub.lookup.type not in INTEGER_TYPES | STRING_TYPES
                or not sub.nullable and (sub.lookup.nullable or sub.output.nullable)):
            return
        mark_keys = (JoinKey(sub.lookup.column, sub.output.column),)

    fresh = fresh_names(validated)
    names = {k: fresh("parameter") for k in parameters}
    steps = _matching_parameters(validated, sub, outer, names, fresh, inner_keys=False)
    # Reattach NULL parameter tuples by identity. Only the comparison of
    # a needle with an eligible element can contribute SQL UNKNOWN.
    groups = tuple(JoinKey(k, v, outer[k].nullable) for k, v in names.items())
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
    yield _inlined_probe(validated, sub, candidate, fresh, drop_binding=isinstance(consumer, Filter))


def membership_values(validated, row_bound, sub=None, *, inner_keys=False, domain_input=None):
    """Compute SQL membership as a marker per match and NULL evidence per parameter tuple."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph or snapshot.semantic_mode or sub is None and len(plan.subplans) != 1:
        return
    sub = sub or plan.subplans[0]
    if (not isinstance(sub, InSubplan) or sub.bound_body or len(sub.consumers) != 1
            or sub.lookup.type != sub.output.type or sub.lookup.type not in INTEGER_TYPES | STRING_TYPES
            or not sub.nullable and (sub.output.nullable or sub.lookup.nullable)
            or any(expr is not None and not _total_probe_expression(expr) for expr in (sub.predicate, sub.element))
            or not sub.dependencies and (sub.predicate or sub.element)):
        return
    nodes = plan.node_map()
    consumer = nodes[sub.consumers[0]]
    sites = {c for s in plan.subplans for c in s.consumers}
    if (not _boolean_consumer(validated, nodes, consumer)
            or not _closed_boolean_input(validated, consumer.input, nodes, sites)
            or not _closed_boolean_input(validated, sub.root, nodes, sites)):
        return
    outer = validated.schemas[consumer.input]
    needle = sub.lookup.column
    parameters = tuple(dict.fromkeys((*sub.dependencies, needle)))
    if (not set(sub.dependencies).isdisjoint(validated.schemas[sub.root])
            or any(outer[k].type not in INTEGER_TYPES | STRING_TYPES for k in parameters)):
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
        element = _bind_inner(sub.element, names) if sub.element is not None else col(sub.output.column)
        items = Project(fresh("elements"), eligible.id, (*(copy_column(k, k) for k in keys), Projection(member, element)), False)
        hits = Aggregate(fresh("hits"), items.id, (*keys, member), (), "undefined", False)
        match_keys = tuple(JoinKey(k, v, outer[k].nullable) for k, v in names.items()) + (JoinKey(needle, member),)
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
            filtered = replace(consumer, input=probe.id, predicate=_and([t for t in terms if t != uses[0]]))
            yield _inlined_probe(validated, sub, nodes | {n.id: n for n in (*steps, probe, filtered)}, fresh)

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
            # For these reflexive types x = x is TRUE for every present x.
            missing = Expr("not", (_false_on_missing(Expr("eq", (col(needle), col(needle)))),))
            unknown = Expr("or", (unknown, Expr("and", (missing, nonempty))))
        result = Expr("or", (result, Expr("and", (unknown, Expr("null", result_type=BOOL, nullable=True)))))
    bound = Project(fresh("membership"), source, (*(copy_column(k, k) for k in outer), Projection(sub.binding, result)), False)
    steps.extend((bound, replace(consumer, input=bound.id)))
    candidate = nodes | {n.id: n for n in steps}
    yield _inlined_probe(validated, sub, candidate, fresh, drop_binding=isinstance(consumer, Filter))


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
    if not (_closed_boolean_input(validated, consumer.input, nodes, sites) and _closed_boolean_input(validated, sub.root, nodes, sites)):
        return
    columns = validated.schemas[consumer.input]
    if any(columns[d].type not in INTEGER_TYPES | STRING_TYPES and not is_decimal_type(columns[d].type)
           for d in sub.dependencies):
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
    attach_keys = tuple(JoinKey(d, k, inner_keys or not key_matches_itself(
        columns[d].type, columns[d].nullable, equal_nulls=False)) for d, k in names.items())
    if direct_test:
        attach = Join(fresh("attach"), consumer.input, matched.id, "left_semi" if uses[0] == binding else "left_anti",
                      attach_keys, _TRUE)
        steps.extend((attach, replace(consumer, input=attach.id, predicate=_and([t for t in terms if t != uses[0]]))))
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
    yield _inlined_probe(validated, sub, candidate, fresh, drop_binding=isinstance(consumer, Filter) and attach.kind == "left")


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
    captures = {name: _inner_group_key(where.predicate, name, schema, params[key].type)
                for name, key in local.items()}
    if None in captures.values():
        return None
    steps = _filtered_parameter_rows(where, (), schema, inner.id, captures, keys, fresh)
    carry = tuple(copy_column(k, k) for k in keys)
    carry_lateral_fields(steps, body, carry, fresh)
    match = tuple(JoinKey(k.left, k.right) for k in attach.keys)
    fields = tuple(copy_column(name, name) for name in params)
    result = Project(apply.id, steps[-1].id, fields, False)
    return expand_parameter_lookup(validated.snapshot, nodes, (*steps, result, replace(attach, keys=match), selected))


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
    member = ()
    if isinstance(sub, InSubplan):
        if sub.lookup.type != sub.output.type or sub.lookup.type not in INTEGER_TYPES | STRING_TYPES or sub.element is not None:
            return
        member = (JoinKey(sub.lookup.column, sub.output.column),)
    nodes = plan.node_map()
    consumer = nodes[sub.consumers[0]]
    if (not isinstance(consumer, Filter) or not bag_consumer(consumer)
            or not bag_observed_nodes(validated, nodes).get(consumer.id)
            or any(validated.schemas[consumer.input][k].type not in INTEGER_TYPES | STRING_TYPES for k in sub.dependencies)):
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
    selected = replace(consumer, input=attach.id, predicate=_and(terms))
    steps = (params, domain, apply, attach, selected)
    expanded = expand_parameter_lookup(snapshot, nodes.copy(), steps, row_bound=row_bound)
    if expanded is not None:
        yield expanded
    keyed = _inner_key_filter(validated, nodes, apply, attach, selected, fresh)
    if keyed is not None:
        yield keyed


def singleton_scalar_lookups(validated, row_bound):
    """Scalarize a row-valued lookup only after bounding its true rows per tuple."""
    snapshot = validated.snapshot
    calls = snapshot.plan.subplans
    if snapshot.stage_graph or snapshot.semantic_mode or len(calls) not in (1, 2):
        return
    if len(calls) == 1:
        yield from _singleton_forms(validated, calls[0], row_bound)
        return
    # A nested scalar must be total even on keys that the enclosing
    # Boolean call never requests. Only then can we share its result.
    for sub, enclosing in (calls, calls[::-1]):
        if (isinstance(sub, ScalarSubplan) and isinstance(enclosing, (InSubplan, ExistsSubplan))
                and enclosing.bound_body and len(sub.consumers) == 1
                and sub.consumers[0] in _plan_descendants(snapshot.plan.node_map(), enclosing.root)):
            for form in _singleton_forms(validated, sub, row_bound, enclosing=enclosing):
                yield from bound_boolean_filters(form, row_bound=row_bound)


def _terminal_lookup_slice(snapshot, nodes, consumer):
    """A total, single-valued lookup can be attached before a result slice.

    Start from an unordered scan. The lookup preserves one occurrence per
    probe, including a NULL for a missing key. The same filter or projection
    therefore gives the same bag before the optional Sort. The final proof
    still compares the sort keys, ties, count, offset and returned columns.
    """
    if len(snapshot.plan.subplans) != 1 or not isinstance(consumer, (Filter, Project)):
        return False

    def copies(node):
        while (node.id != consumer.id and isinstance(node, Project) and bag_consumer(node)
               and all(c.expression.kind == "column" for c in node.columns)):
            node = nodes[node.input]
        return node

    source = copies(nodes[snapshot.plan.root])
    # Even a zero prefix preserves equivalence here. The caller must
    # independently rule out a second lookup row for every parameter.
    # Leave every Take intact for the final result signature, including
    # client caps outside an SQL limit and offset.
    if not isinstance(source, Limit):
        return False
    while isinstance(source, Limit):
        if (source.phase != "undefined" or source.ensure_at_most_one
                or source.count.kind != "literal" or source.count.value < 0):
            return False
        source = copies(nodes[source.input])
    if isinstance(source, Sort) and bag_consumer(source):
        source = copies(nodes[source.input])
    if source.id != consumer.id:
        return False
    probe = nodes[consumer.input]
    while isinstance(probe, (Project, Filter)) and bag_consumer(probe):
        probe = nodes[probe.input]
    return isinstance(probe, Scan) and _closed_probe_input(probe.id, nodes, {})


def _singleton_forms(validated, sub, row_bound, *, enclosing=None):
    snapshot = validated.snapshot
    if not isinstance(sub, ScalarSubplan) or not sub.dependencies or len(sub.consumers) != 1:
        return
    nodes, schemas = snapshot.plan.node_map(), validated.schemas
    consumer = nodes[sub.consumers[0]]
    roots = (enclosing.root,) if enclosing else ()
    if not bag_consumer(consumer):
        return
    if (not bag_observed_nodes(validated, nodes, bag_roots=roots).get(consumer.id)
            and not _terminal_lookup_slice(snapshot, nodes, consumer)):
        return
    outer = consumer.input
    parameters = sub.dependencies
    if any(schemas[outer][k].type not in INTEGER_TYPES | STRING_TYPES for k in parameters):
        return
    body = []
    current = nodes[sub.root]
    selection = None
    if isinstance(current, Limit):
        if enclosing:
            return
        selection = repeatable_ordered_slice(validated, sub, nodes)
        if selection is None or selection.limit.count.value != 1:
            return
        sliced = ordered_scalar_lookup(validated, sub, consumer, selection)
        if sliced is not None:
            yield sliced
        current = nodes[selection.source]
    while isinstance(current, (Project, Sort, Aggregate)) and bag_consumer(current):
        if selection is not None and isinstance(current, Sort):
            return
        if isinstance(current, Aggregate) and (selection is not None or not is_key_only_group(current)):
            return
        # A full sort has no observable effect on a zero- or one-row lookup.
        if not isinstance(current, Sort):
            body.append(current)
        current = nodes[current.input]
    if not isinstance(current, Filter) or not bag_consumer(current):
        return
    where = current
    bindings = _lookup_bindings(nodes, where, parameters)
    if bindings is None:
        return
    inner, local_columns = bindings
    if not _closed_probe_input(inner.id, nodes, {}):
        return
    direct = tuple(_inner_group_key(where.predicate, local, schemas[inner.id], schemas[outer][k].type)
                   for k, local in zip(parameters, local_columns))
    # The outer-domain form of an ordered slice was already tried above.
    for use_domain in ((False,) if selection is not None or enclosing else (False, True)):
        fresh = fresh_names(validated)
        keys = tuple(fresh("key") for _ in parameters)
        source, supplied, steps = inner.id, direct, []
        if use_domain:
            if not _closed_probe_input(outer, nodes, {}):
                continue
            project = Project(fresh("parameters"), outer, tuple(map(copy_column, keys, parameters)), False)
            domain = Aggregate(fresh("domain"), project.id, keys, (), "undefined", False)
            pairs = Join(fresh("pairs"), domain.id, inner.id, "cross", (), _TRUE)
            steps.extend((project, domain, pairs))
            source, supplied = pairs.id, keys
        elif None in direct:
            continue
        steps.extend(_filtered_parameter_rows(where, reversed(body), schemas[inner.id], source,
                                              dict(zip(local_columns, supplied)), keys, fresh))
        if selection is not None:
            # Every surviving row supplies the entire lookup tuple via
            # strict equalities. Number the rows separately per tuple.
            selection.append_to(steps, schemas, tuple(copy_column(k, k) for k in keys), fresh)
        values = steps[-1].id
        output = sub.output
        trait = AggregateTrait(output.column, "min", sub.binding, output.type, output.nullable, False, False)
        group = Aggregate(fresh("scalar"), values, keys, (trait,), "undefined", False)
        match = tuple(JoinKey(d, k, use_domain and schemas[outer][d].nullable) for d, k in zip(parameters, keys))
        attach = Join(fresh("lookup"), outer, group.id, "left", match, _TRUE)
        steps.extend((group, attach, replace(consumer, input=attach.id)))
        candidate = nodes | {n.id: n for n in steps}
        keep = _plan_descendants(candidate, snapshot.plan.root)
        if enclosing:
            keep |= _plan_descendants(candidate, enclosing.root)
        try:
            form = ValidatedPlan(subquery_form(snapshot, candidate, keep, (enclosing,) if enclosing else ()))
            producer = form
            if enclosing:
                # Check the independent inner bag without assuming any
                # correlation predicates from the surrounding invocation.
                body = subquery_form(snapshot, candidate, _plan_descendants(candidate, values), ())
                plan = replace(body.plan, root=values, output=(*keys, output.column))
                producer = ValidatedPlan(replace(body, plan=plan, unordered_result=True))
        except SnapshotError:
            continue
        maximum = input_cardinality_bound(producer.snapshot, values, row_bound, producer.schemas, group_columns=keys)
        # The cardinality walk checks Uint64 capacity before we rely on
        # ROW_NUMBER selecting at most one position in this partition.
        if maximum is not None and (maximum <= 1 or selection is not None and singleton_numbered_group(group, candidate)):
            yield form


def _repeatable_scalar_lookup(validated, sub, consumer, row_bound):
    nodes = validated.snapshot.plan.node_map()
    if (len(validated.snapshot.plan.subplans) != 1 or not bag_consumer(consumer)
            or not (bag_observed_nodes(validated, nodes).get(consumer.id)
                    or _terminal_lookup_slice(validated.snapshot, nodes, consumer))
            or not _closed_probe_input(consumer.input, nodes, {}, allow_outer_joins=True)
            or any(isinstance(nodes[i], UnionAll) and nodes[i].ordered
                   for i in _plan_descendants(nodes, consumer.input))):
        return False
    try:
        context = analyze_validated(validated)
    except AnalysisError:
        return False
    stable_group = order_independent_groups(context, row_bound, 4 * len(nodes))
    return _singleton_scalar_body(context, sub, stable_group)


def _inline_global_sibling(validated, sub):
    """Expose an independent one-row aggregate to the correlated lookup's domain."""
    plan = validated.snapshot.plan
    if len(plan.subplans) != 2 or len(sub.consumers) != 1:
        return None
    other, = (s for s in plan.subplans if s != sub)
    if not isinstance(other, ScalarSubplan) or other.dependencies or other.consumers != sub.consumers:
        return None
    nodes = plan.node_map()
    site = nodes[sub.consumers[0]]
    # The cross product must preserve every outer row, even on an empty
    # lookup. Only a total, repeatable global group can supply that row.
    # In particular, a raw scalar with a possible cardinality error cannot.
    if (not isinstance(site, Filter) or not is_scalar_group(nodes[other.root])
            or not all(_repeatable_body_node(nodes[i]) for i in _plan_descendants(nodes, other.root))):
        return None
    fresh = fresh_names(validated)
    value = Project(fresh("value"), other.root, (copy_column(other.binding, other.output.column),), False)
    product = Join(fresh("cross"), site.input, value.id, "cross", (), _TRUE)
    nodes.update({value.id: value, product.id: product, site.id: replace(site, input=product.id)})
    try:
        return ValidatedPlan(_inlined_probe(validated, other, nodes, fresh, drop_binding=True))
    except SnapshotError:
        return None


def grouped_scalar_lookups(validated, row_bound):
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
    bindings = {s.binding for s in plan.subplans}
    yield from _grouped_scalar_lookups(validated, sub, row_bound, bindings)
    sibling = _inline_global_sibling(validated, sub)
    if sibling is not None:
        # Keep both original bindings dependent. The keys are collected
        # before either scalar comparison, even though one value now
        # travels in an ordinary column. Compare the entire resulting plan.
        remaining, = sibling.snapshot.plan.subplans
        yield from _grouped_scalar_lookups(sibling, remaining, row_bound, bindings)


def _retained_boolean_filter(call, where, inner_fields, nodes, sites):
    """The same total probe still runs on each inner row at the original Filter."""
    if (not isinstance(call, (InSubplan, ExistsSubplan)) or call.bound_body or call.consumers != (where.id,)
            or not set(call.dependencies) <= inner_fields or not _closed_probe_input(call.root, nodes, sites)
            or call.predicate is not None and not _total_probe_expression(call.predicate)):
        return False
    return (not isinstance(call, InSubplan) or call.lookup.column in inner_fields
            and (call.element is None or _total_probe_expression(call.element)))


def _rejects_empty_summary(sub, group, consumer, nodes, schemas):
    """Missing scalar groups give NULL only for a direct non-COUNT result."""
    if (not isinstance(consumer, Filter) or not bag_consumer(consumer)
            or sub.binding not in required_filter_columns(consumer.predicate)):
        return False
    origin, names = copy_origins(nodes[sub.root], nodes, schemas)
    return origin == group.id and any(t.output == names[sub.output.column] and t.function != "count"
                                      for t in group.aggregates)


def _grouped_scalar_lookups(validated, sub, row_bound, scalar_bindings):
    snapshot = validated.snapshot
    plan = snapshot.plan
    other_subplans = tuple(s for s in plan.subplans if s != sub)
    if len(sub.consumers) != 1:
        return
    nodes, schemas = plan.node_map(), validated.schemas
    consumer = nodes[sub.consumers[0]]
    if not isinstance(consumer, (Filter, Project)) or any(
            schemas[consumer.input][d].type not in INTEGER_TYPES | STRING_TYPES for d in sub.dependencies):
        return
    output_projects, group = projection_chain(nodes, nodes[sub.root])
    if not is_scalar_group(group):
        return
    if isinstance(consumer, Project) and not _repeatable_scalar_lookup(validated, sub, consumer, row_bound):
        return
    input_projects, where = projection_chain(nodes, nodes[group.input])
    if not isinstance(where, Filter):
        return
    bindings = _lookup_bindings(nodes, where, sub.dependencies)
    if bindings is None:
        return
    inner, local_columns = bindings
    if other_subplans:
        copied = _plan_descendants(nodes, consumer.input) | _plan_descendants(nodes, sub.root)
        sites = {c for s in plan.subplans for c in s.consumers}
        for call in other_subplans:
            if (not copied.isdisjoint(call.consumers)
                    and not _retained_boolean_filter(call, where, schemas[inner.id].keys(), nodes, sites)):
                return
    # A bounded read, ordering choice or ordered union in the shared input
    # needs a separate proof before evaluating the aggregate by groups.
    for ident in _plan_descendants(nodes, inner.id):
        source = nodes[ident]
        if (isinstance(source, (Limit, Sort)) or isinstance(source, Scan) and source.pushed_limit is not None
                or isinstance(source, UnionAll) and source.ordered):
            return
    # Exact integer equality can identify a group across widths and signs.
    # Only the filter may substitute the inner key for a differently typed
    # argument. Follow aggregate inputs through aliases and treat every
    # computation as a possible read, even when its output is unused.
    # Extra groups outside the probe's range must also be total.
    input_projects = tuple(input_projects)
    test_only = set()
    if isinstance(consumer, Project) and repeatable_lookup_group(group):
        used = {t.input for t in group.aggregates}
        for project in reversed(input_projects):
            used = {k for c in project.columns if c.output in used or c.expression.kind != "column"
                    for k in expression_columns(c.expression)}
        test_only = set(local_columns) - used
    inner_columns = tuple(_inner_group_key(where.predicate, local, schemas[inner.id],
                                           schemas[consumer.input][d].type, integer_test_only=local in test_only)
                          for d, local in zip(sub.dependencies, local_columns))

    fresh = fresh_names(validated)

    outer = nodes[consumer.input]
    outer_terms, dependent = [], []
    if isinstance(consumer, Filter):
        for expr in _conjuncts(consumer.predicate):
            (dependent if scalar_bindings.intersection(expression_columns(expr)) else outer_terms).append(expr)
    use_parameters = None in inner_columns or len(set(inner_columns)) != len(inner_columns)
    # A returned scalar has already passed _repeatable_scalar_lookup.
    # Its parameter domain includes the original join's padded rows.
    if use_parameters and not (_total_probe_expression(where.predicate)
                               and _closed_probe_input(inner.id, nodes, {})
                               and (isinstance(consumer, Project) or _closed_probe_input(outer.id, nodes, {}))):
        return
    domain_keys = tuple(fresh("domain_key") for _ in sub.dependencies)
    inner_keys = tuple(fresh("inner_key") for _ in sub.dependencies)
    domain_fields = tuple(copy_column(k, k) for k in domain_keys)
    # A general scalar predicate can be evaluated before the outer filter.
    # Include every outer tuple that could demand the aggregate.
    eligible = Filter(fresh("eligible"), outer.id, _TRUE if use_parameters else _and(outer_terms))
    domain_columns = Project(fresh("domain_columns"), eligible.id, tuple(map(copy_column, domain_keys, sub.dependencies)), False)
    domain = Aggregate(fresh("domain"), domain_columns.id, domain_keys, (), "undefined", False)

    common = [eligible, domain_columns, domain]
    source, carried = inner.id, inner_columns
    if use_parameters:
        # Evaluate the full predicate for each distinct tuple of outer parameters.
        # A separate set of field names keeps the later null-safe lookup disjoint.
        params = Project(fresh("parameters"), domain.id, tuple(map(copy_column, inner_keys, domain_keys)), False)
        product = Join(fresh("parameter_rows"), params.id, inner.id, "cross", (), _TRUE)
        common.extend((params, product))
        source, carried = product.id, inner_keys
    common.extend(_filtered_parameter_rows(where, input_projects, schemas[inner.id], source,
                                           dict(zip(local_columns, carried)), inner_keys, fresh))
    grouped = grouped_aggregate(group, common[-1].id, inner_keys, schemas[group.input])
    output_projects = tuple(output_projects)
    direct = None
    if not use_parameters or isinstance(consumer, Project):
        direct = _direct_group_result(grouped, output_projects, (sub.output.column,), fresh)
    if direct:
        # An ordinary equality supplies its own non-NULL inner key.
        # Otherwise the exact outer tuple was carried through the full
        # predicate. In both cases each nonempty invocation yields one
        # group. The projection returns NULL on every empty invocation.
        fields = tuple(copy_column(k, k) for k in inner_keys)
        summary = Project(fresh("summary"), direct[-1].id, fields + (copy_column(sub.binding, sub.output.column),), False)
        match = tuple(JoinKey(d, k, schemas[outer.id][d].nullable) for d, k in zip(sub.dependencies, inner_keys))
        attach = Join(fresh("attach"), outer.id, summary.id, "left", match, _TRUE)
        selected = replace(consumer, input=attach.id)
        candidate = nodes | {n.id: n for n in (*common, *direct, summary, attach, selected)}
        keep = set(_plan_descendants(candidate, plan.root))
        for descriptor in other_subplans:
            keep.update(_plan_descendants(candidate, descriptor.root))
        yield subquery_form(snapshot, candidate, keep, other_subplans)
        if (not other_subplans and isinstance(consumer, Filter) and bag_consumer(consumer)
                and sub.binding in required_filter_columns(consumer.predicate)):
            candidate[attach.id] = replace(attach, kind="inner")
            yield subquery_form(snapshot, candidate, keep, other_subplans)

    # Missing groups supply NULL for SUM, MIN, MAX and AVG, and zero for
    # COUNT. Restore these values before evaluating the scalar expression.
    lookup = Join(fresh("lookup"), domain.id, grouped.id, "left", tuple(JoinKey(d, k, True) for d, k in zip(domain_keys, inner_keys)), _TRUE)
    common.extend((grouped, lookup))
    source = lookup.id
    if any(t.function == "count" for t in group.aggregates):
        defaults = Project(fresh("defaults"), source, empty_group_columns(group.aggregates, domain_fields), False)
        common.append(defaults)
        source = defaults.id
    for project in output_projects:
        common.append(replace(project, input=source, columns=project.columns + domain_fields))
        source = project.id
    result = Project(fresh("summary"), source, domain_fields + (copy_column(sub.binding, sub.output.column),), False)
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
        selected = (replace(consumer, input=source, predicate=_and(remaining + dependent))
                    if isinstance(consumer, Filter) else replace(consumer, input=source))
        candidate = nodes | {n.id: n for n in (*common, *branch, selected)}
        keep = set(_plan_descendants(candidate, plan.root))
        for descriptor in other_subplans:
            keep.update(_plan_descendants(candidate, descriptor.root))

        yield subquery_form(snapshot, candidate, keep, other_subplans)
        if isinstance(consumer, Project):
            # Return the scalar on every original row, preserving duplicates.
            # The full target comparison retains every visible field and sort key.
            return
        if not path:
            # At the consuming filter every eligible row has a summary. An
            # inner join may attach it, including with a superset of the keys.
            candidate[attach.id] = replace(attach, kind="inner")
            yield subquery_form(snapshot, candidate, keep, other_subplans)
            if not other_subplans and _rejects_empty_summary(sub, group, consumer, nodes, schemas):
                # Rejecting NULL removes every unmatched group even across
                # the alias projections between the two lookup joins.
                matched = candidate | {lookup.id: replace(lookup, kind="inner")}
                yield subquery_form(snapshot, matched, keep, other_subplans)
            if outer_terms and not use_parameters:
                candidate[eligible.id] = replace(eligible, predicate=_TRUE)
                yield subquery_form(snapshot, candidate, keep, other_subplans)
                # Extra keys may be summarized even if no surviving outer row
                # requests them. Their aggregate must be total and repeatable.
                if _repeatable_scalar_lookup(validated, sub, consumer, row_bound):
                    candidate[attach.id] = attach
                    yield subquery_form(snapshot, candidate, keep, other_subplans)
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
