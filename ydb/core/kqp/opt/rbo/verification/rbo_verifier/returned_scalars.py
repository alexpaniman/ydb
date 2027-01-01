"""Reassemble multiple returned scalars from single-lookup proofs.

Compare the ordinary result fields together with each scalar. This is
sufficient only when those fields determine the scalar on the original
plan. Each attachment must preserve every probe exactly once, and no
lookup may consume a sibling's value or error.
"""

from dataclasses import dataclass, replace

from . import smt
from .analysis import ValidatedPlan
from .global_scalar import global_scalar_equivalent, guard_reduction as global_guard_reduction
from .ir import (
    Expr, Filter, Join, Limit, Project, ScalarSubplan, Scan, SnapshotError, Sort, _closed_probe_input, _plan_descendants,
    plan_node_inputs,
)
from .keyed_scalar import guard_reduction as keyed_guard_reduction, keyed_scalar_equivalent
from .keys import scan_unique_key
from .logical_scalar import GuardReduction, _plain_projection, matched_failure
from .outcomes import GuardKind, ScalarGuard
from .family_comparison import successful_family_reachable
from .scalar_inputs import counted_scalar, guarded_columns
from .subquery_rules import copy_column, copy_origins, is_key_only_group
from .types import REFLEXIVE_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _calls(side):
    """Match scalar outputs at a single consumer and establish their determinants."""
    snapshot = side.snapshot
    plan = snapshot.plan
    nodes = plan.node_map()
    subs = {s.binding: s for s in plan.subplans if isinstance(s, ScalarSubplan)}
    if len(subs) < 2 or len(subs) != len(plan.subplans) or guarded_columns(plan):
        return None
    origins = {k: k for k in plan.output}
    node = nodes[plan.root]
    while _plain_projection(node):
        copies = {c.output: c.expression.column for c in node.columns if c.expression.kind == "column"}
        if not set(origins.values()) <= copies.keys():
            return None
        origins = {k: copies[v] for k, v in origins.items()}
        if all(s.consumers == (node.id,) for s in subs.values()):
            break
        node = nodes[node.input]
    else:
        return None
    # Require every call to be visible, even an exact duplicate.
    if not subs.keys() <= set(origins.values()) or not _closed_probe_input(node.input, nodes, {}):
        return None
    ordinary = set(origins.values()) - subs.keys()
    if any(side.schemas[node.input][v].type not in REFLEXIVE_TYPES for v in ordinary):
        return None
    dependencies = {k for s in subs.values() for k in s.dependencies}
    if not dependencies <= ordinary:
        probe = nodes[node.input]
        while isinstance(probe, Filter):
            probe = nodes[probe.input]
        if not isinstance(probe, Scan):
            return None
        key = scan_unique_key(probe, snapshot.table_map()[probe.table])
        if not key or not key <= ordinary:
            return None
    return {k: subs[v] for k, v in origins.items() if v in subs}


@dataclass(frozen=True)
class _Attachment:
    join: str
    guard: str
    count: str


def _attached(nodes, schemas, join):
    """The right side contributes exactly one row, counting left join padding."""
    source, aliases = copy_origins(nodes[join.right], nodes, schemas)
    checked = nodes[source]
    if (join.predicate != _TRUE or not isinstance(checked, Project) or checked.logical_window
            or any(c.expression.kind != "column" or c.error_on_null or c.require_total for c in checked.columns)):
        return None
    guards = [c for c in checked.columns if c.require_at_most_one is not None]
    if len(guards) != 1:
        return None
    column, = guards
    counted = counted_scalar(nodes, checked, column, schemas, allow_group_keys=True)
    if counted is None:
        return None
    group, _ = counted
    # Only unguarded copies of group keys and counts can identify
    # a group and report its cardinality, regardless of renamed fields.
    copies = {c.output: c.expression.column for c in checked.columns if c.require_at_most_one is None}
    count = next((name for name, origin in aliases.items() if copies.get(origin) == column.require_at_most_one), None)
    if count is None:
        return None
    if group.keys:
        if join.kind != "left" or not set(group.keys) <= {copies.get(aliases[k.right]) for k in join.keys}:
            return None
        for key in join.keys:
            dtype = schemas[join.left][key.left].type
            if dtype not in REFLEXIVE_TYPES or dtype != schemas[join.right][key.right].type:
                return None
    elif join.kind != "cross" or join.keys:
        return None
    return _Attachment(join.id, checked.id, count), {k for k, v in aliases.items() if v == column.output}


def _joins(side):
    """Follow visible copies through a chain of checked attachments."""
    plan = side.snapshot.plan
    nodes, schemas = plan.node_map(), side.schemas
    if plan.subplans:
        return None
    names = {k: k for k in plan.output}
    current = nodes[plan.root]
    checked = set()
    attachments = {}
    while True:
        root, aliases = copy_origins(current, nodes, schemas)
        names = {k: aliases[v] for k, v in names.items()}
        current = nodes[root]
        if not isinstance(current, Join):
            break
        result = _attached(nodes, schemas, current)
        if result is None:
            return None
        site, values = result
        used = {k for k, name in names.items() if name in schemas[current.right]}
        if site.guard in checked or not used or any(names[k] not in values for k in used):
            return None
        checked.add(site.guard)
        for k in used:
            attachments[k] = site
            del names[k]
        current = nodes[current.left]
    if not _closed_probe_input(root, nodes, {}) or len(checked) != len(guarded_columns(plan)):
        return None
    return attachments


def returned_guards(side):
    """Map each check to the join where its count meets the probe.

    All later attachments preserve this row. Do not assign demand from
    the visible output if another lookup also reads the checked producer.
    """
    joins = _joins(side)
    if not joins:
        return {}
    sites = {site.guard: site for site in joins.values()}
    nodes = side.snapshot.plan.node_map()
    pending = [nodes[key].input for key in sites]
    seen = set()
    while pending:
        key = pending.pop()
        if key in sites:
            return {}
        if key not in seen:
            seen.add(key)
            pending.extend(plan_node_inputs(nodes[key]))
    return sites


def _isolate(side, output, subplans=(), bypass=()):
    """Omit siblings and their transparent copies. Reject every other use."""
    plan = side.snapshot.plan
    nodes = plan.node_map()
    removed = {}
    for key in bypass:
        join = nodes[key]
        removed[key] = side.schemas[join.right]
        columns = tuple(copy_column(k, k) for k in side.schemas[join.left])
        nodes[key] = Project(key, join.left, columns, False)
    keep = _plan_descendants(nodes, plan.root)
    for sub in subplans:
        keep |= _plan_descendants(nodes, sub.root)
    hidden = {}
    for sub in plan.subplans:
        if sub not in subplans:
            for consumer in sub.consumers:
                hidden.setdefault(consumer, set()).add(sub.binding)
    dropped = {}
    # Validated schemas are in producer order. Track missing columns
    # separately on every port, including the DISTINCT domain of a lookup.
    for key in side.schemas:
        if key not in keep:
            continue
        node = nodes[key]
        missing = set().union(*(dropped[k] for k in plan_node_inputs(node)))
        missing.update(hidden.get(key, ()))
        lost = set()
        if missing:
            if _plain_projection(node):
                lost = {c.output for c in node.columns if c.expression.kind == "column" and c.expression.column in missing}
                nodes[key] = replace(node, columns=tuple(c for c in node.columns if c.output not in lost))
            elif isinstance(node, Join) and node.kind in ("left", "cross") and node.predicate == _TRUE:
                if any(k.left in missing or k.right in missing for k in node.keys):
                    return None
                lost = missing
            elif not is_key_only_group(node) or missing.intersection(node.keys):
                return None
        if key in removed:
            lost.update(removed[key])
        dropped[key] = lost
    reduced = replace(plan, output=output, nodes=tuple(n for k, n in nodes.items() if k in keep), subplans=subplans)
    return ValidatedPlan(replace(side.snapshot, plan=reduced, unordered_result=True))


def _components(left, right, originals):
    """Keep repeated aliases together and check every original call and producer."""
    if not left.snapshot.plan.subplans:
        left, right = right, left
    if (len(left.snapshot.plan.subplans) < 2 or right.snapshot.plan.subplans
            or any(v.snapshot.semantic_mode or v.snapshot.stage_graph for v in (left, right))
            or left.snapshot.tables != right.snapshot.tables or left.output_schema != right.output_schema):
        return None
    # A common terminal page can be absent from these two input bags.
    # It could hide every copy of a failing group.
    if any(isinstance(n, Limit) or isinstance(n, Sort) and n.limit is not None
           for s in originals for n in s.plan.nodes):
        return None
    calls = _calls(left)
    if not calls:
        return None
    joins = _joins(right)
    if not joins or calls.keys() != joins.keys():
        return None
    components = []
    try:
        sites = {s.join for s in joins.values()}
        for sub, site in dict.fromkeys((s, joins[k]) for k, s in calls.items()):
            output = tuple(k for k in left.snapshot.plan.output if k not in calls or calls[k] == sub and joins[k] == site)
            a = _isolate(left, output, (sub,))
            b = _isolate(right, output, bypass=sites - {site.join})
            if a is None or b is None:
                return None
            components.append((sub, site, a, b))
        return components
    except SnapshotError:
        return None


def compare_returned(left, right, originals, compare):
    """Require the same contract for every scalar and its ordinary probe fields."""
    components = _components(left, right, originals)
    return bool(components) and all(compare(sub, a, b) for sub, _, a, b in components)


def returned_scalars(left, right, bound, originals):
    """Each error is observable. On success the probe tuple ties all values together."""
    def compare(sub, a, b):
        prove = keyed_scalar_equivalent if sub.dependencies else global_scalar_equivalent
        return prove(a, b, bound, (a.snapshot, b.snapshot))

    return compare_returned(left, right, originals, compare)


def returned_endpoint(before, after, folded, bound):
    """Reuse the logical bag proof only after establishing physical demand."""
    from .physical_scalar import returned_join_guards

    if not before.snapshot.unordered_result or len(before.snapshot.plan.subplans) < 2:
        return False
    demanded = returned_join_guards(after.snapshot, after.snapshot.plan.node_map())
    if not demanded or any(n.id not in demanded for n, _ in guarded_columns(folded.plan)):
        return False
    # Routing and demand were checked on the actual joins. In the folded
    # bag only, orient a Cartesian product with the scalar on the right.
    # _attached still has to prove that it contributes exactly one row.
    nodes = tuple(replace(n, left=n.right, right=n.left)
                  if isinstance(n, Join) and n.kind == "cross" and n.left in demanded else n
                  for n in folded.plan.nodes)
    try:
        candidate = ValidatedPlan(replace(folded, plan=replace(folded.plan, nodes=nodes)))
    except SnapshotError:
        return False
    return returned_scalars(before, candidate, bound, (before.snapshot, after.snapshot))


def guard_reduction(left, right, bound, originals):
    """Reduce unconsumed checks over a common probe.

    An exclusion requires some producer failure and no matched failure.
    Keep two derivations from that producer. Require a deletion proof
    for every component, so no other lookup gains a failing match.
    One failing group suffices, hence the maximum of the support bounds.
    """
    side = "after" if left.snapshot.plan.subplans else "before"
    matched = set()
    width = 0
    for sub, site, a, b in _components(left, right, originals) or ():
        matched.add(ScalarGuard(side, site.guard, GuardKind.UNPROBED))
        reduce_guard = keyed_guard_reduction if sub.dependencies else global_guard_reduction
        reduction = reduce_guard(a, b, bound, (a.snapshot, b.snapshot))
        if reduction is None or reduction.sites != {ScalarGuard("after", site.guard, GuardKind.UNPROBED)}:
            return None
        width = max(width, reduction.rows)
    return GuardReduction(width, frozenset(matched)) if width and len(matched) >= 2 else None


def required_failures(evaluator, side, guards):
    """Test actual joined rows, independently of any equivalence proof.

    Every match feeds a visible result and later attachments cannot
    discard it. An unprobed group is still a possible producer error.
    """
    sites = returned_guards(evaluator)
    if not sites or sites.keys() != guards.keys():
        return None
    failures = []
    for key, site in sites.items():
        safe = successful_family_reachable(
            evaluator.node(site.join), evaluator.scalar.script, f"{side}:returned_scalar:{site.join}",
            lambda rows: smt.not_(matched_failure(rows, site.count, evaluator.scalar)))
        failures.append(smt.and_(guards[key].predicate, smt.not_(safe)))
    return smt.or_(*failures)
