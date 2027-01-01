"""Reduce an EXISTS filter or a DISTINCT-domain lookup to a direct semijoin.

For an outer occurrence x the Boolean answer is an OR over the inner
occurrences. In a decorrelated plan its own parameter class is present
in the copied domain, and the final link can reach only that class.
Replace that representative by x in the *entire* matching predicate,
including NULL tests. This requires invariance under the group's choice
of representative. A final comparison of both validated bags still has
to prove every predicate, binding, projected field and polarity.
"""

from dataclasses import dataclass, replace

from .analysis import ValidatedPlan
from .evidence import ObservationMatch, step
from .ir import (
    Aggregate, ExistsSubplan, Expr, Filter, Join, Limit, Project, Scan, SnapshotError, Sort, _total_probe_expression,
)
from .projection_congruence import projection_match
from .scan_matching import rename_predicate
from .subquery_rules import bag_consumer
from .types import FLOAT_TYPES, is_exact_group_type


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def row_source(nodes, root, *, consumer=None):
    """Peel only total row-local operations, including the single Boolean use."""
    node = nodes[root]
    while isinstance(node, (Project, Filter)) and bag_consumer(node):
        if node.id == consumer:
            consumer = None
        node = nodes[node.input]
    return node if consumer is None else None


def total_scan(node):
    return (isinstance(node, Scan) and node.can_summarize_as_bag
            and (node.predicate is None or _total_probe_expression(node.predicate)))


def _peer_invariant(term, keys):
    """A floating group may pick either zero sign or any NaN payload.

    Only a direct equality or presence test is insensitive to these
    choices. No casts, arithmetic, formatting or output of a representative.
    """
    pending = [(term, None)]
    while pending:
        expr, parent = pending.pop()
        if expr.kind == "column" and expr.column in keys and parent not in {"eq", "exists"}:
            return False
        pending.extend((a, expr.kind) for a in expr.args)
    return True


@dataclass(frozen=True)
class DomainLookup:
    pairs: Join
    domain: Aggregate
    fields: dict[str, str]


def domain_lookup(probe, nodes, schemas) -> DomainLookup | None:
    """Recognize X SEMI/ANTI JOIN (DISTINCT X.k JOIN Y) on every k.

    Each x supplies its own tuple to the unfiltered domain. No other
    tuple can reattach, so the existence bit is still an OR over y alone.
    """
    if not isinstance(probe, Join) or probe.kind not in {"left_semi", "left_anti"}:
        return None
    scan, pairs = nodes[probe.left], nodes[probe.right]
    if (not total_scan(scan) or not isinstance(pairs, Join) or pairs.kind not in {"inner", "cross"}
            or not _total_probe_expression(pairs.predicate)):
        return None
    domain = nodes[pairs.left]
    if (not isinstance(domain, Aggregate) or domain.phase != "undefined" or not domain.keys
            or domain.distinct_all or domain.aggregates):
        return None
    copy = nodes[domain.input]
    if (not total_scan(copy) or copy.predicate is not None or copy.table != scan.table
            or copy.storage != scan.storage):
        return None

    if probe.keys and probe.predicate == _TRUE and all(k.equal_nulls for k in probe.keys):
        links = [(k.left, k.right) for k in probe.keys]
    elif (not probe.keys and probe.predicate.kind == "eq" and probe.predicate.null_safe
          and all(a.kind == "column" for a in probe.predicate.args)):
        a, b = probe.predicate.args
        links = [(a.column, b.column)]
    else:
        return None
    sources = {c.output: c.source for c in scan.columns}
    copies = {c.output: c.source for c in copy.columns}
    if (set(domain.keys) != {k for _, k in links}
            or any(sources.get(field) != copies[key] for field, key in links)):
        return None
    floating = set()
    for key in domain.keys:
        dtype = schemas[domain.id][key].type
        if dtype in FLOAT_TYPES:
            floating.add(key)
        elif not is_exact_group_type(dtype):
            return None
    if floating and (pairs.keys or not _peer_invariant(pairs.predicate, floating)):
        return None
    # Each domain field is a copy of the corresponding probe field.
    # A repeated link must denote the very same stored column.
    return DomainLookup(pairs, domain, {key: field for field, key in links})


def _consumer(nodes, root, *, stop=None):
    """Find the test beneath a unary suffix that preserves bag equivalence.

    The scan chains entering the test are unordered. A sort can introduce
    a sequence only above the test. The complete suffix must still match.
    """
    node = nodes[root]
    while node.id != stop:
        if isinstance(node, (Project, Filter, Aggregate)) and bag_consumer(node):
            node = nodes[node.input]
        elif isinstance(node, (Limit, Sort)) and node.phase == "undefined":
            if isinstance(node, Limit) and node.ensure_at_most_one:
                return None
            node = nodes[node.input]
        else:
            break
    return node if stop is None or node.id == stop else None


def _filter_join(validated):
    """Only EXISTS itself and NOT EXISTS as a complete filter are two-valued here."""
    plan = validated.snapshot.plan
    nodes = plan.node_map()
    if len(plan.subplans) != 1:
        return None
    call, = plan.subplans
    if (not isinstance(call, ExistsSubplan) or call.bound_body or len(call.consumers) != 1
            or call.predicate is None or not _total_probe_expression(call.predicate)):
        return None
    site = _consumer(nodes, plan.root, stop=call.consumers[0])
    if (not isinstance(site, Filter)
            or not total_scan(row_source(nodes, site.input))
            or not total_scan(row_source(nodes, call.root))):
        return None
    binding = Expr("column", column=call.binding)
    if site.predicate not in (binding, Expr("not", (binding,))):
        return None
    kind = "left_semi" if site.predicate == binding else "left_anti"
    return Join(site.id, site.input, call.root, kind, (), call.predicate)


def _direct_join(validated):
    plan = validated.snapshot.plan
    nodes = plan.node_map()
    if plan.subplans:
        match = _filter_join(validated)
        return (match, set(), "filter") if match is not None else None
    probe = _consumer(nodes, plan.root)
    if (not isinstance(probe, Join) or probe.kind not in {"left_semi", "left_anti"}
            or not _total_probe_expression(probe.predicate)
            or not total_scan(row_source(nodes, probe.left))):
        return None
    lookup = domain_lookup(probe, nodes, validated.schemas)
    if lookup is None:
        if not total_scan(row_source(nodes, probe.right)):
            return None
        return probe, set(), "direct"
    pairs = lookup.pairs
    right = validated.schemas[pairs.right]
    if not total_scan(row_source(nodes, pairs.right)) or not lookup.fields.keys().isdisjoint(right):
        return None
    aliases = lookup.fields | {field: field for field in right}
    predicate = rename_predicate(pairs.predicate, aliases)
    keys = tuple(replace(k, left=aliases[k.left]) for k in pairs.keys)
    direct = replace(probe, right=pairs.right, keys=keys, predicate=predicate)
    return direct, {pairs.id, lookup.domain.id, lookup.domain.input}, "domain"


def _normalized(validated):
    snapshot = validated.snapshot
    if snapshot.stage_graph is not None or snapshot.has_scan_error:
        return None
    result = _direct_join(validated)
    if result is None:
        return None
    join, removed, form = result
    left, right = validated.schemas[join.left], validated.schemas[join.right]
    if not left.keys().isdisjoint(right):
        return None
    # SQL keys and Boolean equality call the same scalar kernel. A packed
    # Decimal key can instead match NaN, so it must keep its own identity.
    if join.keys and join.predicate == _TRUE and not any(k.equal_nan for k in join.keys):
        tests = tuple(Expr("eq", (Expr("column", column=k.left), Expr("column", column=k.right)),
                           null_safe=k.equal_nulls) for k in join.keys)
        join = replace(join, keys=(), predicate=tests[0] if len(tests) == 1 else Expr("and", tests))
    if join.predicate.kind == "eq" and all(a.kind == "column" for a in join.predicate.args):
        a, b = join.predicate.args
        if a.column in right and b.column in left:
            join = replace(join, predicate=replace(join.predicate, args=(b, a)))
    nodes = tuple(join if n.id == join.id else n for n in snapshot.plan.nodes if n.id not in removed)
    plan = replace(snapshot.plan, nodes=nodes, subplans=())
    try:
        # This also checks that no deleted binding or domain field escapes.
        return ValidatedPlan(replace(snapshot, plan=plan)), form
    except SnapshotError:
        return None


def existence_match(before, after) -> ObservationMatch | None:
    left = _normalized(before)
    if left is None:
        return None
    right = _normalized(after)
    if right is None or left[1] == right[1] == "direct":
        return None
    comparison = projection_match(left[0], right[0], require_layout_change=False)
    if comparison is None:
        comparison = projection_match(left[0], right[0], require_layout_change=False, expand_top_sort=True)
    if comparison is None:
        return None
    check = step("existence_join", (comparison.check,), before=left[1], after=right[1])
    return ObservationMatch(comparison.observation, check)
