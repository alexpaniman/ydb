"""Prove demand for a global scalar and compare successful filter visits.

A global COUNT/MIN emits one row even for an empty lookup. Its checked
field is shared by every row of the product. A single observed copy or
required comparison against a present operand forces the check. The
demand proof requires deterministic, total inputs. The separate visit
proof preserves the probe stream even if a later SUM can overflow.
"""

from collections import Counter
from dataclasses import dataclass, replace
from functools import cache

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, AggregateTrait, Column, EmptySource, Expr, Filter, Join, Limit, Project, ScalarSubplan, Scan,
    Snapshot, SnapshotError, Sort, UnionAll, _plan_descendants, _total_probe_expression,
)
from .logical_congruence import input_cardinality_bound, proven_observation
from .logical_scalar import GuardReduction, _plain_projection, comparison_input, read_conditions
from .outcomes import GuardKind, ScalarGuard
from .scalar_coverage import lookup_forces_probe
from .scalar_decision import ReadConditions
from .scalar_inputs import (
    bounded_page, closed_lookup, counted_scalar, deduplicates, guarded_columns, has_only_blocking_limits,
)
from .subquery_rules import copy_column, copy_origins, counted_minimum, fresh_names, subquery_form
from .types import is_exact_group_type


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


@dataclass(frozen=True)
class GlobalUse:
    probe: Snapshot
    lookup: Snapshot
    guard: str | None
    conditions: ReadConditions
    returned: bool
    skip: int = 0


@dataclass(frozen=True)
class _Demand:
    probe: str
    conditions: ReadConditions = ()
    returned: bool = False


def _comparison(predicate, name, dtype, probe, probe_columns):
    # A global lookup is nullable even for a required payload.
    conditions = read_conditions(predicate, Column(name, dtype, True), probe_columns)
    return _Demand(probe, conditions) if conditions is not None else None


def _checked_use(nodes, schemas, site, visible, checked, column):
    """Trace the only check to a product, including a fused inner join."""
    predicate = None
    if isinstance(site, Filter):
        join, predicate = comparison_input(nodes, site)
        if not isinstance(join, Join) or join.kind != "cross" or join.keys or join.predicate != _TRUE:
            return None
    elif isinstance(site, Join) and site.kind == "cross" and not site.keys and site.predicate == _TRUE:
        join = site
    elif isinstance(site, Join) and site.kind == "inner":
        join = site
        predicate = join.predicate
        if join.keys:
            if len(join.keys) != 1 or not join.keys[0].sql_equality or predicate != _TRUE:
                return None
            key, = join.keys
            predicate = Expr("eq", (Expr("column", column=key.left), Expr("column", column=key.right)))
    else:
        return None
    for scalar, probe in ((join.right, join.left), (join.left, join.right)):
        side = nodes[scalar]
        test = predicate
        if test is None and isinstance(side, Filter):
            # A comparison with a literal can move under the product.
            # The scalar side then has no access to the probe columns.
            side, test = comparison_input(nodes, side)
        source, aliases = copy_origins(side, nodes, schemas)
        if source != checked.id:
            continue
        for name, origin in aliases.items():
            if origin != column.output:
                continue
            if test is None and name in visible:
                return _Demand(probe, returned=True)
            if test is not None:
                dtype = schemas[checked.id][column.output].type
                use = _comparison(test, name, dtype, probe, schemas[probe] if predicate is not None else {})
                if use is not None:
                    return use
    return None


def _sorted_offset(snapshot: Snapshot) -> int | None:
    """One positive literal page over a sort which can reach the first requested row."""
    nodes = snapshot.plan.node_map()
    site = nodes[snapshot.plan.root]
    while _plain_projection(site):
        site = nodes[site.input]
    if not isinstance(site, Limit) or site.phase != "undefined" or site.ensure_at_most_one:
        return None
    source = nodes[site.input]
    while _plain_projection(source):
        source = nodes[source.input]
    if (not isinstance(source, Sort) or source.phase != "undefined" or not source.order
            or not bounded_page(site, source.limit)):
        return None
    if any((isinstance(n, Limit) and n is not site)
           or (isinstance(n, Sort) and n is not source and n.limit is not None)
           for n in nodes.values()):
        return None
    return site.offset.value


def global_use(snapshot: Snapshot, schemas) -> GlobalUse | None:
    """Recognize one scalar call or its checked COUNT/MIN expansion."""
    if snapshot.semantic_mode or snapshot.stage_graph:
        return None
    skip = 0 if has_only_blocking_limits(snapshot) else _sorted_offset(snapshot)
    if skip is None:
        return None
    plan = snapshot.plan
    nodes = plan.node_map()
    site = nodes[plan.root]
    # A positive TopSort consumes all candidates and returns at least
    # one row on nonempty input. Unlike a keyed lookup, every returned
    # copy here reads the very same scalar. With an offset, we also
    # need the exact number of copies entering the page.
    visible = set(plan.output)
    consumers = {key for sub in plan.subplans for key in sub.consumers}
    while site.id not in consumers:
        if _plain_projection(site):
            visible = {c.expression.column for c in site.columns
                       if c.output in visible and c.expression.kind == "column"}
        elif deduplicates(site):
            if skip:
                return None
            # Removing duplicates preserves nonemptiness. A visible
            # scalar key is still read even if only one group survives.
            if site.distinct_all:
                visible = {t.input for t in site.aggregates if t.output in visible}
        elif not isinstance(site, (Sort, Limit)):
            break
        site = nodes[site.input]
    guards = guarded_columns(plan)
    if len(guards) == 1 and not plan.subplans:
        checked, column = guards[0]
        if checked.logical_window or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                                         for c in checked.columns):
            return None
        counted = counted_scalar(nodes, checked, column, schemas)
        if counted is None:
            return None
        use = _checked_use(nodes, schemas, site, visible, checked, column)
        group, sole = counted
        lookup, output, guard = group.input, sole.input, checked.id
    elif not guards and len(plan.subplans) == 1:
        sub, = plan.subplans
        if not isinstance(sub, ScalarSubplan) or sub.dependencies or sub.consumers != (site.id,):
            return None
        if isinstance(site, Filter):
            use = _comparison(site.predicate, sub.binding, sub.output.type, site.input, schemas[site.input])
        elif _plain_projection(site) and any(c.output in visible and c.expression == Expr("column", column=sub.binding)
                                             for c in site.columns):
            use = _Demand(site.input, returned=True)
        else:
            return None
        lookup, output, guard = sub.root, sub.output.column, None
    else:
        return None
    if use is None:
        return None
    outer = closed_lookup(snapshot, nodes, use.probe, allow_branches=True)
    inner = closed_lookup(snapshot, nodes, lookup, output, allow_branches=True)
    if outer is None or inner is None:
        return None
    # A comparison below the full sort must run even for an empty page.
    return GlobalUse(outer, inner, guard, use.conditions, use.returned, skip if use.returned else 0)


def offset_use(original: Snapshot) -> GlobalUse | None:
    """Recover the original demand when a shared terminal has been stripped."""
    from .analysis import ValidatedPlan

    if _sorted_offset(original) is None:
        return None
    return global_use(original, ValidatedPlan(original).schemas)


def _covers_checked_probes(a, b, bound, schemas):
    """Every mandatory read on the checked side must invoke the original scalar."""
    def equal(x, y):
        return proven_observation(x, y, before_evaluation=True, row_bound=bound,
                                  schemas=schemas, preserve_scan_order=False) == "bag"

    if equal(a.probe, b.probe):
        return True
    if a.returned or b.returned or (a.guard is None) == (b.guard is None):
        return False
    # A conjunct such as x IS NOT NULL can move below the checked
    # comparison. A surviving probe still occurs at the raw call. When
    # no probe survives, the unused producer exclusion stays in force.
    checked = a if a.guard is not None else b
    nodes = checked.probe.plan.node_map()
    gate = nodes[checked.probe.plan.root]
    if not isinstance(gate, Filter):
        return False
    wider = closed_lookup(checked.probe, nodes, gate.input, allow_branches=True)
    if wider is None:
        return False
    return equal(wider, b.probe) if checked is a else equal(a.probe, wider)


def _closed_minimum(before, nodes, sub, bound):
    """Require one deterministic result and enough room for a COUNT of its input."""
    group = nodes[sub.root]
    if (not isinstance(group, Aggregate) or group.keys or group.distinct_all
            or group.phase != "undefined" or len(group.aggregates) != 1):
        return None
    minimum, = group.aggregates
    if (minimum.function != "min" or minimum.output != sub.output.column
            or minimum.unwrap or minimum.distinct or minimum.state is not None
            or not is_exact_group_type(minimum.output_type)):
        return None
    lookup = closed_lookup(before.snapshot, nodes, group.input, minimum.input)
    if lookup is None:
        return None
    maximum = input_cardinality_bound(lookup, group.input, bound, before.schemas)
    if maximum is None or maximum >= 1 << 64:
        return None
    return group.input, replace(minimum, output=sub.binding)


def matching_scalar_visits(before: ValidatedPlan, after: ValidatedPlan, bound) -> bool:
    """Attach closed global minima at their filter, preserving each probe in order.

    The caller has already accounted for cardinality errors. This proves
    only the normalized plans, including any order-sensitive reductions.
    """
    from .ordered_joins import matching_filtered_products

    snapshot = before.snapshot
    plan = snapshot.plan
    if not plan.subplans or after.snapshot.plan.subplans:
        return False
    consumers = plan.subplans[0].consumers
    if len(consumers) != 1 or any(not isinstance(s, ScalarSubplan) or s.dependencies or s.consumers != consumers
                                  for s in plan.subplans):
        return False
    nodes = plan.node_map()
    site = nodes[consumers[0]]
    if not isinstance(site, Filter) or not _total_probe_expression(site.predicate):
        return False

    fresh = fresh_names(before)
    probe = site.input
    for sub in plan.subplans:
        lookup = _closed_minimum(before, nodes, sub, bound)
        if lookup is None:
            return False
        source, minimum = lookup
        # A keyless group emits one row even on empty input. Each cross
        # product appends its value without dropping or repeating a probe.
        marked, scalar, _ = counted_minimum(fresh, source, (), minimum)
        attached = Join(fresh("attach"), probe, scalar.id, "cross", (), _TRUE)
        nodes.update((n.id, n) for n in (marked, scalar, attached))
        probe = attached.id

    # Virtual fields expire at the filter. Retain the original visible
    # row and compare the entire graph, including every accumulator use.
    filtered = replace(site, id=fresh("filter"), input=probe)
    nodes[filtered.id] = filtered
    copies = tuple(copy_column(k, k) for k in before.schemas[site.input])
    nodes[site.id] = Project(site.id, filtered.id, copies, True)
    try:
        form = ValidatedPlan(subquery_form(snapshot, nodes, _plan_descendants(nodes, plan.root), ()))
    except SnapshotError:
        return False
    return matching_filtered_products(before, form, after)


def _proved_guards(left, right, bound, originals, *, require_probe) -> dict[tuple[str, str], GlobalUse]:
    """Prove equality at the requested bound, subject to the returned guard sites."""
    if not any(guarded_columns(s.plan) for s in originals):
        return {}

    def use(plan, original):
        if not has_only_blocking_limits(original):
            return offset_use(original)
        return global_use(plan.snapshot, plan.schemas)

    a = use(left, originals[0])
    if a is None:
        return {}
    b = use(right, originals[1])
    if b is None:
        return {}
    checked = {(side, comp.guard): comp for side, comp in (("before", a), ("after", b)) if comp.guard is not None}
    if not checked:
        return {}
    try:
        for comp, plan in ((a, left), (b, right)):
            if comp.guard is None:
                continue
            maximum = input_cardinality_bound(comp.lookup, comp.lookup.plan.root, bound, plan.schemas)
            if maximum is None or maximum >= 1 << 64:
                return {}
            if require_probe and (comp.skip or comp.conditions
                                  or not lookup_forces_probe(comp.lookup, comp.probe, plan.schemas, bound)):
                return {}
        schemas = (left.schemas, right.schemas)
        if not _covers_checked_probes(a, b, bound, schemas):
            return {}
        if proven_observation(a.lookup, b.lookup, before_evaluation=True, row_bound=bound,
                              schemas=schemas, preserve_scan_order=False) != "bag":
            return {}
        # On admitted inputs a failing lookup forces both errors. On
        # success compare the full bags with all original filters intact.
        return checked if guarded_logical_bags(left, right, bound, checked.keys(), allow_branches=True) else {}
    except SnapshotError:
        return {}


def global_scalar_equivalent(left, right, bound, originals, *, exclusions=()):
    """Without a static demand proof the caller must retain every unused-count exclusion."""
    checked = _proved_guards(left, right, bound, originals, require_probe=not exclusions)
    if not exclusions:
        return bool(checked)
    return len(exclusions) == len(checked) and {e.scalar_guard for e in exclusions} == _unprobed(checked)


def _unprobed(checked):
    return frozenset(ScalarGuard(side, node, GuardKind.UNPROBED) for side, node in checked)


def row_support(fragment: Snapshot, root: str) -> Counter[str] | None:
    """Bound the base rows needed to preserve one occurrence in a closed lookup.

    Every accepted node is monotone under deletion. Keep a derivation of
    the occurrence and it survives in any subset containing that derivation.
    """
    tables = fragment.table_map()
    nodes = fragment.plan.node_map()

    @cache
    def support(key):
        node = nodes[key]
        if isinstance(node, EmptySource):
            return Counter()
        if isinstance(node, Scan) and node.pushed_limit is None:
            table = tables[node.table]
            return Counter({table.derived_from or table.name: 1})
        if isinstance(node, (Project, Filter)) or deduplicates(node):
            # One representative suffices for a key-only group.
            return support(node.input)
        if isinstance(node, Join) and node.kind in {"inner", "cross"}:
            # Both ports contribute even when they read a shared node.
            a, b = support(node.left), support(node.right)
            return a + b if a is not None and b is not None else None
        if isinstance(node, UnionAll):
            # One result occurrence belongs to just one arm.
            maximum = Counter()
            for arm in node.inputs:
                rows = support(arm.node)
                if rows is None:
                    return None
                maximum |= rows
            return maximum
        return None

    return support(root)


def unprobed_bound(lookup: Snapshot, source: str, probe: Snapshot, consumer: str) -> int | None:
    """Keep two derivations per failing lookup. Probe rows need no witnesses."""
    rows = row_support(lookup, source)
    if rows is None or row_support(probe, consumer) is None:
        return None
    return 2 * max(rows.values(), default=1)


def unread_bound(use: GlobalUse) -> int | None:
    return unprobed_bound(use.lookup, use.lookup.plan.root, use.probe, use.probe.plan.root)


def guard_reduction(left, right, bound, originals) -> GuardReduction | None:
    """Reduce only the unused-count exclusions.

    Keep the derivations of any two lookup occurrences, even if the
    values coincide. Deleting all other rows cannot create a new probe
    or change a condition on a surviving row. A probe too small to reach
    the page stays too small. Keys, dependencies and upper bounds survive.

    The match, successful bags and Uint64 headroom use the original bound.
    The evaluator must still emit each matched guard and SMT must rule
    out every unconsumed failure before this becomes a proof.
    """
    checked = _proved_guards(left, right, bound, originals, require_probe=False)
    if not checked:
        return None
    maximum = 0
    for use in checked.values():
        limit = unread_bound(use)
        if limit is None:
            return None
        maximum = max(maximum, limit)
    return GuardReduction(maximum, _unprobed(checked))


def _singleton_extrema(validated, side, row_bound, checked):
    """Canonicalize MAX only at a global producer whose entire count is guarded."""
    snapshot = validated.snapshot
    plan = snapshot.plan
    if snapshot.stage_graph is not None or plan.subplans:
        return validated
    nodes = plan.node_map()
    changes = {}
    parents = None
    for project, column in guarded_columns(plan):
        if (side, project.id) not in checked:
            continue
        counted = counted_scalar(nodes, project, column, validated.schemas, carrier="max")
        if counted is None:
            continue
        group, value = counted
        # The producer excludes every COUNT > 1, including NULL payloads.
        # This implies at most one input only when COUNT cannot wrap.
        maximum = input_cardinality_bound(snapshot, group.input, row_bound, validated.schemas)
        if maximum is None or maximum >= 1 << 64:
            continue
        if parents is None:
            parents = analyze_validated(validated).parents
        if parents[group.id] != {project.id}:
            continue
        traits = tuple(replace(t, function="min") if t == value else t for t in group.aggregates)
        changes[group.id] = replace(group, aggregates=traits)
    if not changes:
        return validated
    updated = replace(plan, nodes=tuple(changes.get(n.id, n) for n in plan.nodes))
    return ValidatedPlan(replace(snapshot, plan=updated))


def producer_guarded_bags(before, after, row_bound, guards):
    """A read or page hypothesis alone cannot bound the producer's input."""
    if not guards or not all(g.logical_producer for g in guards):
        return False
    checked = {(g.side, g.node) for g in guards}
    if len(checked) != len(guards):
        return False
    try:
        left = _singleton_extrema(before, "before", row_bound, checked)
        right = _singleton_extrema(after, "after", row_bound, checked)
    except (AnalysisError, SnapshotError):
        return False
    return guarded_logical_bags(left, right, row_bound, checked)


def guarded_logical_bags(before, after, row_bound, checked=frozenset(), *, allow_branches=False):
    """Use statically bounded lookups or count exclusions retained by the row evaluator."""
    lookups = []
    removable = set()
    for side, validated in (("before", before), ("after", after)):
        snapshot = validated.snapshot
        if snapshot.stage_graph is not None:
            return False
        nodes = snapshot.plan.node_map()
        for n in snapshot.plan.nodes:
            if not isinstance(n, Project):
                continue
            for c in n.columns:
                if c.require_at_most_one is None:
                    continue
                site = side, n.id, c.output
                if (side, n.id) in checked:
                    removable.add(site)
                counted = counted_scalar(nodes, n, c, validated.schemas)
                if counted is None:
                    continue
                group, sole = counted
                lookup = closed_lookup(snapshot, nodes, group.input, sole.input, allow_branches=allow_branches)
                if lookup is None:
                    continue
                maximum = input_cardinality_bound(lookup, group.input, row_bound, validated.schemas)
                # A closed lookup with at most one row can never fail its
                # count check, even if the consumer never demands the scalar.
                # This says nothing about other checks in the same project.
                if maximum is not None and maximum <= 1:
                    removable.add(site)
                if site in removable and maximum is not None and maximum < 1 << 64:
                    lookups.append((lookup, sole.output_type, validated.schemas))

    if not removable:
        return False

    def normalize(side, validated):
        snapshot = validated.snapshot
        original = snapshot.plan.node_map()
        nodes = dict(original)
        for node in snapshot.plan.nodes:
            if isinstance(node, Project):
                columns = tuple(replace(c, require_at_most_one=None) if (side, node.id, c.output) in removable else c
                                for c in node.columns)
                nodes[node.id] = replace(node, columns=columns)
        descriptors = []
        for sub in snapshot.plan.subplans:
            if isinstance(sub, ScalarSubplan) and not sub.dependencies:
                # The independent COUNT covers NULL rows and the entire
                # closed lookup. Its global group exists even on empty input.
                # On this domain MIN is NULL or the scalar's only value.
                value = sub.output.column
                source = closed_lookup(snapshot, original, sub.root, value, allow_branches=allow_branches)
                if source is not None and any(
                    sub.output.type == kind and proven_observation(
                        source, target, before_evaluation=True, row_bound=row_bound,
                        schemas=(validated.schemas, schemas), preserve_scan_order=False) == "bag"
                    for target, kind, schemas in lookups
                ):
                    name = "$lookup_min." + sub.binding
                    if name in nodes:
                        return None
                    trait = AggregateTrait(value, "min", value, sub.output.type, True, False, False)
                    nodes[name] = Aggregate(name, sub.root, (), (trait,), "undefined", False)
                    sub = replace(sub, root=name, output=replace(sub.output, nullable=True))
            descriptors.append(sub)
        return ValidatedPlan(replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes.values()),
                                                            subplans=tuple(descriptors))))

    try:
        lhs, rhs = normalize("before", before), normalize("after", after)
    except SnapshotError:
        return False
    if lhs is None or rhs is None:
        return False
    # Inlining can move one use of a shared table in front of other
    # occurrences of that table. The bag proof can re-pair them, but
    # still checks every normalized lookup and the complete consumer.
    if proven_observation(lhs.snapshot, rhs.snapshot, before_evaluation=True, row_bound=row_bound,
                          schemas=(lhs.schemas, rhs.schemas), preserve_scan_order=False) is not None:
        return True
    from .subquery_congruence import correlated_bag_observation
    if rhs.snapshot.plan.subplans and not lhs.snapshot.plan.subplans:
        lhs, rhs = rhs, lhs
    return (matching_scalar_visits(lhs, rhs, row_bound)
            or correlated_bag_observation(lhs, rhs, row_bound) is not None)
