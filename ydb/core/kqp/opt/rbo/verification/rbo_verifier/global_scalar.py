"""Prove when a returned field or comparison must read a global scalar.

A global COUNT/MIN emits one row even for an empty lookup. Its checked
field is shared by every row of the product. A single observed copy or
comparison against a present operand forces the check. Both inputs must
be deterministic and total.
"""

from collections import Counter
from dataclasses import dataclass
from functools import cache

from .ir import (
    Aggregate, EmptySource, Expr, Filter, Join, Limit, PlanNode, Project, ScalarSubplan, Scan, Snapshot, SnapshotError, Sort, UnionAll,
)
from .logical_congruence import input_cardinality_bound, proven_observation
from .logical_scalar import _plain_projection, comparison_input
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
    nullable_operand: str | None
    returned: bool


@dataclass(frozen=True)
class _Demand:
    probe: str
    nullable_operand: str | None = None
    returned: bool = False


def _comparison(predicate, value, probe, probe_columns):
    """Inequality is often captured as NOT of an ordinary equality."""
    if predicate.kind == "not":
        predicate, = predicate.args
    if predicate.null_safe or predicate.kind not in {"eq", "lt", "lte", "gt", "gte"}:
        return None
    x, y = predicate.args
    if x.kind == "column" and x.column == value:
        x, y = y, x
    if y.kind != "column" or y.column != value:
        return None
    if x.kind == "literal" and x.value is not None:
        return _Demand(probe)
    if x.kind == "column" and x.column in probe_columns:
        return _Demand(probe, x.column if probe_columns[x.column].nullable else None)
    return None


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


def global_use(snapshot: Snapshot, schemas) -> GlobalUse | None:
    """Recognize one scalar call or its checked COUNT/MIN expansion."""
    if snapshot.semantic_mode or snapshot.stage_graph or not _has_only_blocking_limits(snapshot):
        return None
    plan = snapshot.plan
    nodes = plan.node_map()
    site = nodes[plan.root]
    # A positive TopSort consumes all candidates and returns at least
    # one row on nonempty input. Unlike a keyed lookup, every returned
    # copy here reads the very same scalar. Never cross an offset.
    visible = set(plan.output)
    consumers = {key for sub in plan.subplans for key in sub.consumers}
    while site.id not in consumers:
        if _plain_projection(site):
            visible = {c.expression.column for c in site.columns
                       if c.output in visible and c.expression.kind == "column"}
        elif _deduplicates(site):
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
    return GlobalUse(outer, inner, guard, use.nullable_operand, use.returned)


def _must_probe(comparison: GlobalUse, schemas, bound) -> bool:
    """Does a multirow lookup imply a probe even without an exclusion?"""
    nodes = comparison.probe.plan.node_map()
    probe = nodes[comparison.probe.plan.root]
    while isinstance(probe, Project):
        probe = nodes[probe.input]
    # EmptySource denotes the single empty tuple, e.g. SELECT 1.
    return isinstance(probe, EmptySource) or (
        isinstance(probe, Scan) and _lookup_survives_probe(comparison.lookup, probe, (), schemas, bound))


def _proved_guards(left, right, bound, originals, *, require_probe) -> dict[tuple[str, str], GlobalUse]:
    """Prove equality at the requested bound, subject to the returned guard sites."""
    if not any(isinstance(n, Project) and any(c.require_at_most_one is not None for c in n.columns)
               for s in originals for n in s.plan.nodes):
        return {}
    if not all(_has_only_blocking_limits(s) for s in originals):
        return {}
    a = global_use(left.snapshot, left.schemas)
    if a is None:
        return {}
    b = global_use(right.snapshot, right.schemas)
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
            if require_probe and (comp.nullable_operand is not None or not _must_probe(comp, plan.schemas, bound)):
                return {}
        # A raw call checks every probe. In the admitted domain, a
        # failing checked count with no required read is excluded.
        # Compare probe multiplicities and the actual lookup values.
        for x, y in ((a.probe, b.probe), (a.lookup, b.lookup)):
            if proven_observation(x, y, before_evaluation=True, row_bound=bound,
                                  schemas=(left.schemas, right.schemas), preserve_scan_order=False) != "bag":
                return {}
        # On success with any probes the lookup is empty or singleton.
        # Without probes the comparison returns no rows on either side.
        return checked if guarded_logical_bags(left, right, bound, checked.keys(), allow_branches=True) else {}
    except SnapshotError:
        return {}


def global_scalar_equivalent(left, right, bound, originals, *, exclusions=()):
    """Without a static demand proof the caller must retain every unused-count exclusion."""
    checked = _proved_guards(left, right, bound, originals, require_probe=not exclusions)
    return bool(checked) and (not exclusions or checked.keys() == {
        (e.scalar_guard_side, e.matched_guard_node) for e in exclusions
    })


def _row_support(fragment: Snapshot) -> Counter[str] | None:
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

    return support(fragment.plan.root)


def unread_bound(use: GlobalUse) -> int | None:
    """Keep two derivations per failing lookup. Probe rows need no witnesses."""
    rows = _row_support(use.lookup)
    if rows is None or _row_support(use.probe) is None:
        return None
    return 2 * max(rows.values(), default=1)


def guard_reduction(left, right, bound, originals) -> tuple[frozenset[tuple[str, str]], int] | None:
    """Reduce only the unused-count exclusions.

    Keep the derivations of any two lookup occurrences, even if the
    values coincide. Deleting all other rows cannot create a new probe
    or non-NULL operand. Keys, dependencies and upper bounds survive.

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
    return frozenset(checked), maximum
