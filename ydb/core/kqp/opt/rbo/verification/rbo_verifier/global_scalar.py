"""Prove when a returned field or comparison must read a global scalar.

A global COUNT/MIN emits one row even for an empty lookup. Its checked
field is shared by every row of the product. A single observed copy or
required comparison against a present operand forces the check. Both
inputs must be deterministic and total.
"""

from collections import Counter
from dataclasses import dataclass
from functools import cache

from .ir import (
    Aggregate, EmptySource, Expr, Filter, Join, Limit, PlanNode, Project, ScalarSubplan, Scan,
    Snapshot, SnapshotError, Sort, UnionAll, _conjuncts, _total_probe_expression, expression_columns,
)
from .logical_congruence import input_cardinality_bound, proven_observation
from .logical_scalar import GuardReduction, _plain_projection, bounded_page, comparison_input, filter_read
from .physical_congruence import (
    _closed_lookup, _counted_scalar, _has_only_blocking_limits, _lookup_survives_probe, guarded_logical_bags,
)
from .subquery_rules import copy_origins


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


@dataclass(frozen=True)
class GlobalUse:
    probe: Snapshot
    lookup: Snapshot
    guard: str | None
    conditions: tuple[Expr, ...]
    returned: bool
    skip: int = 0


@dataclass(frozen=True)
class _Demand:
    probe: str
    conditions: tuple[Expr, ...] = ()
    returned: bool = False


def _comparison(predicate, value, probe, probe_columns):
    """Find a single required comparison and sufficient conditions for reading it."""
    read = None
    conditions = []
    for term in _conjuncts(predicate):
        fields = expression_columns(term)
        if value in fields:
            if read is not None:
                return None
            # A global lookup is nullable even for a required payload.
            read = filter_read(term, value, probe_columns, nullable_value=True)
            if read is None:
                return None
        elif fields <= probe_columns.keys() and _total_probe_expression(term):
            # A false or NULL conjunct could filter this row without
            # reading the scalar, irrespective of evaluation order.
            conditions.append(term)
        else:
            return None
    if read is None:
        return None
    if read.nullable_operand is not None:
        present = Expr("exists", (Expr("column", column=read.nullable_operand),))
        if present not in conditions:
            conditions.append(present)
    return _Demand(probe, tuple(conditions))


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
            if len(join.keys) != 1 or join.keys[0].equal_nulls or predicate != _TRUE:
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
                use = _comparison(test, name, probe, schemas[probe] if predicate is not None else {})
                if use is not None:
                    return use
    return None


def _deduplicates(node: PlanNode) -> bool:
    """A validated key-only group emits each present key exactly once.

    DistinctAll traits only rename keys. A keyless aggregate can create
    a row on empty input, and a reduction can change when a row is deleted.
    """
    return (isinstance(node, Aggregate) and node.phase == "undefined" and bool(node.keys)
            and (node.distinct_all or not node.aggregates))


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
    skip = 0 if _has_only_blocking_limits(snapshot) else _sorted_offset(snapshot)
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
        elif _deduplicates(site):
            if skip:
                return None
            # Removing duplicates preserves nonemptiness. A visible
            # scalar key is still read even if only one group survives.
            if site.distinct_all:
                visible = {t.input for t in site.aggregates if t.output in visible}
        elif not isinstance(site, (Sort, Limit)):
            break
        site = nodes[site.input]
    guards = [(n, c) for n in plan.nodes if isinstance(n, Project)
              for c in n.columns if c.require_at_most_one is not None]
    if len(guards) == 1 and not plan.subplans:
        checked, column = guards[0]
        if checked.logical_window or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                                         for c in checked.columns):
            return None
        counted = _counted_scalar(nodes, checked, column, schemas)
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
            use = _comparison(site.predicate, sub.binding, site.input, schemas[site.input])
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
    outer = _closed_lookup(snapshot, nodes, use.probe, allow_branches=True)
    inner = _closed_lookup(snapshot, nodes, lookup, output, allow_branches=True)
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


def _must_probe(comparison: GlobalUse, schemas, bound) -> bool:
    """Does a multirow lookup imply a probe even without an exclusion?"""
    nodes = comparison.probe.plan.node_map()
    probe = nodes[comparison.probe.plan.root]
    while isinstance(probe, Project):
        probe = nodes[probe.input]
    # EmptySource denotes the single empty tuple, e.g. SELECT 1.
    return isinstance(probe, EmptySource) or (
        isinstance(probe, Scan) and _lookup_survives_probe(comparison.lookup, probe, (), schemas, bound))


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
    wider = _closed_lookup(checked.probe, nodes, gate.input, allow_branches=True)
    if wider is None:
        return False
    return equal(wider, b.probe) if checked is a else equal(a.probe, wider)


def _proved_guards(left, right, bound, originals, *, require_probe) -> dict[tuple[str, str], GlobalUse]:
    """Prove equality at the requested bound, subject to the returned guard sites."""
    if not any(isinstance(n, Project) and any(c.require_at_most_one is not None for c in n.columns)
               for s in originals for n in s.plan.nodes):
        return {}

    def use(plan, original):
        if not _has_only_blocking_limits(original):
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
                                  or not _must_probe(comp, plan.schemas, bound)):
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
    return bool(checked) and (not exclusions or checked.keys() == {
        (e.scalar_guard_side, e.matched_guard_node) for e in exclusions
    })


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
        if isinstance(node, (Project, Filter)) or _deduplicates(node):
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
    return GuardReduction(maximum, frozenset(checked))
