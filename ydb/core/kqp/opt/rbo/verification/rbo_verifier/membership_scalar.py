"""Logical scalar failures while building an IN or semijoin input.

Match the demanded lookups first. Successful comparisons use revalidated
plans with the corresponding counts discharged. A physical endpoint can
share the source-side extraction, but must check its own routes and uses.
"""

from collections import Counter
from dataclasses import replace

from .analysis import AnalysisError, ValidatedPlan
from .effects import closed_probe_input, discardable_input
from .ir import (
    Aggregate, AggregateTrait, Expr, Filter, InSubplan, Join, Project, ScalarSubplan, Scan, SnapshotError,
    _conjuncts, _plan_descendants, plan_node_inputs,
)
from .logical_congruence import input_cardinality_bound, proven_observation
from .logical_empty import mandatory_nodes
from .scalar_inputs import (
    counted_scalar, guarded_columns, has_only_blocking_limits, input_subtree, lookup_survives_probe, singleton_extrema,
)
from .types import REFLEXIVE_TYPES


def _through_projects(nodes, node):
    while isinstance(node, Project):
        node = nodes[node.input]
    return node


def _membership_filters(plan, nodes, members):
    """Roots of closed IN sets whose bindings are required by the main filter."""
    main = _plan_descendants(nodes, plan.root)
    return {_through_projects(nodes, nodes[m.root]).id for m in members
            if all(c in main and isinstance(nodes[c], Filter) and
                   Expr("column", column=m.binding) in _conjuncts(nodes[c].predicate) for c in m.consumers)}


def membership_scalar_inputs(before, row_bound):
    """Record each demanded scalar input and replace the call by MIN on successful executions."""
    left = before.snapshot
    nodes = left.plan.node_map()
    scalars = [s for s in left.plan.subplans if isinstance(s, ScalarSubplan)]
    members = [s for s in left.plan.subplans if isinstance(s, InSubplan)]
    if not members or any(m.dependencies for m in members) or not scalars or len(scalars) > 16 or len(scalars) + len(members) != len(left.plan.subplans):
        return None

    # A conditional expression or an empty filtered probe can suppress a
    # cardinality failure. A contributing lookup row must pass every other
    # conjunct before its comparison with the scalar is needed.
    filters = _membership_filters(left.plan, nodes, members)
    bound_at = {c for s in left.plan.subplans for c in s.consumers}
    pending = []
    left_nodes = list(left.plan.nodes)
    descriptors = list(members)
    for sub in scalars:
        if sub.dependencies or len(sub.consumers) != 1 or sub.consumers[0] not in filters:
            return None
        consumer = nodes[sub.consumers[0]]
        if not isinstance(consumer, Filter):
            return None
        probe = nodes[consumer.input]
        if not isinstance(probe, Scan):
            return None
        terms = _conjuncts(consumer.predicate)
        comparisons = [t for t in terms if t.kind == "eq" and not t.null_safe and len(t.args) == 2
                       and all(a.kind == "column" for a in t.args) and Expr("column", column=sub.binding) in t.args
                       and any(a.column in before.schemas[probe.id] for a in t.args)]
        if len(comparisons) != 1 or not bound_at.isdisjoint(_plan_descendants(nodes, sub.root)):
            return None
        # More than one scalar row implies this table is nonempty. The IN
        # producer therefore invokes the scalar and propagates its failure
        # even when the main lookup has no rows. On success MIN has the same
        # value for both the empty relation and the singleton (including NULL).
        inner = input_subtree(replace(left, plan=replace(left.plan, subplans=())), nodes, sub.root, (sub.output.column,))
        if not lookup_survives_probe(inner, probe, [t for t in terms if t != comparisons[0]], before.schemas, row_bound):
            return None
        pending.append((probe.table, inner))
        name = "$scalar_min." + sub.binding
        if name in nodes:
            return None
        value = sub.output.column
        minimum = AggregateTrait(value, "min", value, sub.output.type, True, False, False)
        left_nodes.append(Aggregate(name, sub.root, (), (minimum,), "undefined", False))
        descriptors.append(replace(sub, root=name, output=replace(sub.output, nullable=True)))

    return replace(left, plan=replace(left.plan, nodes=tuple(left_nodes), subplans=tuple(descriptors))), pending


def _guard_probe(checked, value, nodes, schemas, parent, sets):
    """Follow a checked field through copies to an equality building the membership set."""
    names = {value.output}
    source = checked
    join = parent(source)
    while isinstance(join, Project):
        if join.logical_window or any(c.expression.kind != "column" or c.error_on_null
                                      or c.require_total or c.require_at_most_one is not None for c in join.columns):
            return None
        names = {c.output for c in join.columns if c.expression.column in names}
        source, join = join, parent(join)
    if not isinstance(join, Join) or join.predicate != Expr("literal", result_type="Bool", nullable=False, value=True):
        return None
    on_left = join.left == source.id
    probe = nodes[join.right if on_left else join.left]
    if not isinstance(probe, Scan) or names.intersection(schemas[probe.id]):
        return None
    if join.kind == "inner" and len(join.keys) == 1 and join.id in sets:
        key, = join.keys
        if not key.equal_nan and (key.left if on_left else key.right) in names:
            return probe, join
    if join.kind == "cross" and not join.keys:
        # Prior to join extraction this is a scalar cross product and a
        # direct equality. An earlier conjunct could suppress the lookup.
        use = parent(join)
        if isinstance(use, Filter) and use.id in sets:
            term = use.predicate
            if (term.kind == "eq" and not term.null_safe and len(term.args) == 2
                    and all(a.kind == "column" for a in term.args)
                    and any(a.column in names for a in term.args)
                    and any(a.column in schemas[probe.id] for a in term.args)):
                return probe, None
    return None


def _same_lookup(first, second, row_bound, schemas):
    return proven_observation(first, second, before_evaluation=True, row_bound=row_bound,
                              schemas=(schemas, schemas), preserve_scan_order=False) == "bag"


def _full_count_candidates(nodes, guards, uses):
    """Propose ordinary counts. Each change needs an independent full guard."""
    changes = {}
    for checked, value in guards:
        group = nodes[checked.input]
        if not isinstance(group, Aggregate) or uses[group.id] != 1:
            continue
        traits = tuple(replace(t, distinct=False)
                       if t.function == "count" and t.output == value.require_at_most_one else t
                       for t in group.aggregates)
        if traits != group.aggregates:
            changes[group.id] = replace(group, aggregates=traits)
    return changes


def _strict_membership_keys(snapshot, lookups, row_bound, schemas):
    """Use a mandatory strict sibling to exclude a NULL/NULL match.

    Each entry describes a membership-building inner join on one checked
    global scalar. On success equal lookup bags give equal scalar values,
    including the NULL for an empty bag. If this value is NULL, a strict
    sibling cannot contribute any row. Its absence must empty the entire
    result, and evaluating the other branches must not raise an error.
    """
    plan = snapshot.plan
    nodes = plan.node_map()
    changed = [nodes[name] for name in lookups if nodes[name].keys[0].equal_nulls]
    if not changed:
        return snapshot
    if not discardable_input(snapshot, plan.root, nodes):
        return None
    strict = [n for n in mandatory_nodes(nodes, plan.root) if n.id in lookups and n.keys[0].sql_equality]
    for join in changed:
        key, = join.keys
        dtype = schemas[join.left][key.left].type
        if dtype not in REFLEXIVE_TYPES or dtype != schemas[join.right][key.right].type:
            return None
        # Only an original strict key can be a premise. Two changed
        # comparisons must never justify each other.
        lookup = lookups[join.id]
        if not any(_same_lookup(lookup, lookups[peer.id], row_bound, schemas) for peer in strict):
            return None
        nodes[join.id] = replace(join, keys=(replace(key, equal_nulls=False),))
    return replace(snapshot, plan=replace(plan, nodes=tuple(nodes.values())))


def _checked_membership_inputs(validated, guards, row_bound):
    """Prove that a multirow lookup forces the use of its checked join key."""
    if len(guards) > 16 or any(not isinstance(s, InSubplan) or s.dependencies for s in validated.snapshot.plan.subplans):
        return None
    try:
        validated = singleton_extrema(validated, row_bound, {n.id for n, _ in guards})
    except (AnalysisError, SnapshotError):
        return None
    snapshot = validated.snapshot
    plan = snapshot.plan
    nodes = plan.node_map()
    sets = _membership_filters(plan, nodes, plan.subplans)
    main = _plan_descendants(nodes, plan.root)
    for node in plan.nodes:
        if (node.id in main and isinstance(node, Join) and node.kind == "left_semi" and node.keys
                and node.predicate == Expr("literal", result_type="Bool", nullable=False, value=True)):
            sets.add(_through_projects(nodes, nodes[node.right]).id)
    if not sets:
        return None
    uses = Counter(child for n in plan.nodes for child in plan_node_inputs(n))
    parents = {child: n for n in plan.nodes for child in plan_node_inputs(n)}
    bindings = {c for s in plan.subplans for c in s.consumers}

    def parent(node):
        return parents[node.id] if uses[node.id] == 1 else None

    pending = []
    lookups = {}
    proposed = _full_count_candidates(nodes, guards, uses)
    full, distinct = [], []
    updated = nodes | proposed
    bare = replace(snapshot, plan=replace(plan, subplans=()))
    for checked, value in guards:
        counted = counted_scalar(updated, checked, value, validated.schemas)
        use = _guard_probe(checked, value, nodes, validated.schemas, parent, sets)
        if counted is None or use is None:
            return None
        probe, join = use
        group, sole = counted
        if not closed_probe_input(group.input, nodes, bindings):
            return None
        inner = input_subtree(bare, nodes, group.input, (sole.input,))
        maximum = input_cardinality_bound(inner, group.input, row_bound, validated.schemas)
        if (maximum is None or maximum >= 1 << 64
                or not lookup_survives_probe(inner, probe, (), validated.schemas, row_bound)):
            return None
        pending.append((probe.table, inner))
        (distinct if group.id in proposed else full).append(inner)
        if join is not None:
            lookups[join.id] = inner
        updated[checked.id] = replace(checked, columns=tuple(
            replace(c, require_at_most_one=None) if c == value else c for c in updated[checked.id].columns))
    # A full check of the same bag forces failure whenever it has two
    # or more rows. Otherwise COUNT and COUNT DISTINCT on a required
    # field agree. Distinct counts cannot serve as premises.
    for lookup in distinct:
        if not any(_same_lookup(lookup, other, row_bound, validated.schemas) for other in full):
            return None
    success = replace(snapshot, plan=replace(plan, nodes=tuple(updated.values())))
    success = _strict_membership_keys(success, lookups, row_bound, validated.schemas)
    return (success, pending) if success is not None else None


def logical_membership_observation(before, after, row_bound, originals):
    """Match scalar failure domains, then prove all successful logical outcomes."""
    sides = before, after
    guards = [guarded_columns(side.snapshot.plan) for side in sides]
    if not any(guards) or any(s.stage_graph is not None or not has_only_blocking_limits(s) for s in originals):
        return None
    results = []
    for side, checks in zip(sides, guards):
        extracted = (_checked_membership_inputs(side, checks, row_bound) if checks
                     else membership_scalar_inputs(side, row_bound))
        if extracted is None:
            return None
        if not checks and any(not closed_probe_input(source.plan.root, source.plan.node_map(), {})
                              for _, source in extracted[1]):
            return None
        results.append(extracted)
    (left, pending), (right, targets) = results
    if len(pending) != len(targets):
        return None
    for table, target in targets:
        match = next((i for i, (name, source) in enumerate(pending) if name == table and
                      proven_observation(source, target, before_evaluation=True, row_bound=row_bound,
                                         schemas=(before.schemas, after.schemas), preserve_scan_order=False) == "bag"), None)
        if match is None:
            return None
        pending.pop(match)
    try:
        schemas = ValidatedPlan(left).schemas, ValidatedPlan(right).schemas
    except SnapshotError:
        return None
    return proven_observation(left, right, before_evaluation=True, row_bound=row_bound, schemas=schemas)
