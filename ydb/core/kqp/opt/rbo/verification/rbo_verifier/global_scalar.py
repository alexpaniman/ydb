"""When a direct comparison has to read a global scalar.

A global COUNT/MIN emits one row even for an empty lookup. With a
non-null probe and just one comparison, each probe row requires the
checked value. Both inputs must be deterministic and total so that one
possible count or probe cannot stand in for all executions.
"""

from dataclasses import dataclass

from .ir import EmptySource, Expr, Filter, Join, Limit, Project, ScalarSubplan, Scan, Snapshot, SnapshotError, Sort
from .logical_congruence import input_cardinality_bound, proven_observation
from .logical_scalar import _plain_projection, comparison_input, comparison_probe
from .physical_congruence import (
    _closed_lookup, _counted_scalar, _has_only_blocking_limits, _lookup_survives_probe, guarded_logical_bags,
)
from .subquery_rules import copy_origins


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


@dataclass(frozen=True)
class Comparison:
    probe: Snapshot
    lookup: Snapshot
    guard: str | None


def _checked_use(nodes, schemas, site, checked, column) -> tuple[str, str] | None:
    """Find the probe opposite the checked field, following only copies."""
    if isinstance(site, Filter):
        join = comparison_input(nodes, site)
        if not isinstance(join, Join) or join.kind != "cross" or join.keys or join.predicate != _TRUE:
            return None
        predicate = site.predicate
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
    if predicate.null_safe:
        return None
    for scalar, probe in ((join.right, join.left), (join.left, join.right)):
        source, aliases = copy_origins(nodes[scalar], nodes, schemas)
        if source != checked.id:
            continue
        for name, origin in aliases.items():
            if origin != column.output:
                continue
            field = comparison_probe(predicate, name, schemas[probe])
            if field is not None and not field.nullable:
                return probe, field.name
    return None


def direct_comparison(snapshot: Snapshot, schemas) -> Comparison | None:
    """Recognize one scalar call or its checked COUNT/MIN expansion."""
    if snapshot.semantic_mode or snapshot.stage_graph or not _has_only_blocking_limits(snapshot):
        return None
    plan = snapshot.plan
    nodes = plan.node_map()
    site = nodes[plan.root]
    # Explicit row evaluation retains terminal operators. A full sort or
    # positive TopSort must finish its input, so every candidate reaches
    # the comparison. The blocking check above rejects a streaming or
    # zero Take, which could skip a comparison.
    while _plain_projection(site) or isinstance(site, (Sort, Limit)):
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
        use = _checked_use(nodes, schemas, site, checked, column)
        if use is None:
            return None
        probe, field = use
        group, sole = counted
        lookup, output, guard = group.input, sole.input, checked.id
    elif not guards and len(plan.subplans) == 1 and isinstance(site, Filter):
        sub, = plan.subplans
        if (not isinstance(sub, ScalarSubplan) or sub.dependencies or sub.consumers != (site.id,)
                or site.predicate.null_safe):
            return None
        probe = site.input
        required = comparison_probe(site.predicate, sub.binding, schemas[probe])
        if required is None or required.nullable:
            return None
        field = required.name
        lookup, output, guard = sub.root, sub.output.column, None
    else:
        return None
    outer = _closed_lookup(snapshot, nodes, probe, field)
    inner = _closed_lookup(snapshot, nodes, lookup, output)
    if outer is None or inner is None:
        return None
    return Comparison(outer, inner, guard)


def _must_probe(comparison: Comparison, schemas, bound) -> bool:
    """Does a multirow lookup imply a probe even without an exclusion?"""
    nodes = comparison.probe.plan.node_map()
    probe = nodes[comparison.probe.plan.root]
    while isinstance(probe, Project):
        probe = nodes[probe.input]
    # EmptySource denotes the single empty tuple, e.g. SELECT 1.
    return isinstance(probe, EmptySource) or (
        isinstance(probe, Scan) and _lookup_survives_probe(comparison.lookup, probe, (), schemas, bound))


def global_scalar_equivalent(left, right, bound, originals, *, exclusions=()):
    """Match both error domains before comparing successful bags.

    With no exclusions every failing checked lookup must have a probe.
    Otherwise a matched guard excludes precisely the case of an unused
    failing count. The caller must retain those exclusions in the query.
    """
    if not any(isinstance(n, Project) and any(c.require_at_most_one is not None for c in n.columns)
               for s in originals for n in s.plan.nodes):
        return False
    if not all(_has_only_blocking_limits(s) for s in originals):
        return False
    a = direct_comparison(left.snapshot, left.schemas)
    if a is None:
        return False
    b = direct_comparison(right.snapshot, right.schemas)
    if b is None:
        return False
    checked = {(side, comp.guard) for side, comp in (("before", a), ("after", b)) if comp.guard is not None}
    if not checked:
        return False
    if exclusions and {(e.scalar_guard_side, e.matched_guard_node) for e in exclusions} != checked:
        return False
    try:
        for comp, plan in ((a, left), (b, right)):
            if comp.guard is None:
                continue
            maximum = input_cardinality_bound(comp.lookup, comp.lookup.plan.root, bound, plan.schemas)
            if maximum is None or maximum >= 1 << 64:
                return False
            if not exclusions and not _must_probe(comp, plan.schemas, bound):
                return False
        # A raw call fails on exactly a nonempty probe and a multirow
        # lookup. Each admitted checked call now has that same rule.
        for x, y in ((a.probe, b.probe), (a.lookup, b.lookup)):
            if proven_observation(x, y, before_evaluation=True, row_bound=bound,
                                  schemas=(left.schemas, right.schemas), preserve_scan_order=False) != "bag":
                return False
        # On success with any probes the lookup is empty or singleton.
        # Without probes the comparison returns no rows on either side.
        return guarded_logical_bags(left, right, bound, checked)
    except SnapshotError:
        return False
