"""Recognize two ways of computing one Boolean answer per probe.

Keyed lookups read at most one right occurrence, so their weights
are affine in the right row indicators. The global form depends only
on two existential bits on a nonempty right table. That form needs
a matching two-bit or single ranked probe on the other side (see join_lifting).
Both checks restrict support only. SMT still compares the original
plans with every key, predicate, flag and consumer intact.
"""

from .bounds import table_rows
from .effects import row_local, row_source, total_probe_expression, total_scan
from .existence_join import copied_domain, peer_invariant
from .ir import Aggregate, Filter, Join, Project, _conjuncts, expression_columns
from .types import FLOAT_TYPES, INTEGER_TYPES


def _counts(group):
    return (isinstance(group, Aggregate) and group.phase == "undefined" and not group.distinct_all
            and all(a.function == "count" and not a.distinct and not a.unwrap and a.state is None
                    for a in group.aggregates))


def _lookup_source(nodes, node, key):
    """Trace one grouping field unchanged to a scan.

    Every group contains that field. At a fixed required unique key
    this path can only drop the row or compute another single row.
    """
    while True:
        if isinstance(node, Project) and row_local(node):
            term = next(c.expression for c in node.columns if c.output == key)
            if term.kind != "column":
                return None
            key = term.column
        elif isinstance(node, Filter) and row_local(node):
            pass
        elif _counts(node) and key in node.keys:
            pass
        else:
            break
        node = nodes[node.input]
    if total_scan(node):
        return node, next(c.source for c in node.columns if c.output == key)
    return None


def keyed_attachments(validated, node):
    """One or more LEFT joins reading the same row of Y for a fixed x."""
    nodes = validated.snapshot.plan.node_map()
    catalog = validated.snapshot.table_map()
    binding = right = None
    while isinstance(node, Join) and node.kind == "left":
        if not total_probe_expression(node.predicate):
            return None
        for key in node.keys:
            pair = _lookup_source(nodes, nodes[node.right], key.right)
            if not pair:
                continue
            scan, source = pair
            table = catalog[scan.table]
            column = table.column_map()[source]
            if (column.nullable or column.type not in INTEGER_TYPES
                    or not any(k.columns == (source,) for k in table.unique_keys)):
                continue
            # Integer equality fixes the stored value even across widths.
            # All attachments must read the same probe column directly.
            candidate = key.left, scan.table, source
            if binding is None or binding == candidate:
                binding, right = candidate, scan
                break
        else:
            return None
        node = nodes[node.left]
    if (binding is not None and total_scan(node)
            and binding[0] in validated.schemas[node.id]
            and validated.schemas[node.id][binding[0]].type in INTEGER_TYPES):
        return node, right
    return None


def _marker(nodes, schemas, probe):
    """A left join can attach at most one hit, from x's own class.

    The class need not match itself, for example on a NULL key. The
    equality used to reattach it and the matching predicate must both
    be independent of the representative. Only constants may escape.
    """
    if not isinstance(probe, Join) or probe.kind != "left" or not total_probe_expression(probe.predicate):
        return None
    scan, marker = nodes[probe.left], nodes[probe.right]
    if not total_scan(scan) or not isinstance(marker, Project) or not row_local(marker):
        return None
    hits = nodes[marker.input]
    if not _counts(hits) or hits.aggregates or len(hits.keys) != 1:
        return None
    key, = hits.keys
    columns = {c.output: c.expression for c in marker.columns}
    if (key not in columns or columns[key].kind != "column" or columns[key].column != key
            or any(expression_columns(term) for k, term in columns.items() if k != key)):
        return None

    links = [(k.left, key) for k in probe.keys if k.right == key]
    for term in _conjuncts(probe.predicate):
        if term.kind == "eq" and all(a.kind == "column" for a in term.args):
            a, b = (x.column for x in term.args)
            if key in (a, b):
                links.append((b if a == key else a, key))
    pairs = nodes[hits.input]
    if not links or copied_domain(scan, pairs, links, nodes, schemas) is None:
        return None
    if schemas[hits.id][key].type in FLOAT_TYPES and not peer_invariant(probe.predicate, {key}):
        return None
    items = row_source(nodes, pairs.right)
    if not total_scan(items):
        return None
    return scan, items, set(schemas[probe.id]) - {key}


def _flags(validated, stats, items, bound):
    """Return column names determined by nonemptiness and a single NULL bit."""
    nodes = validated.snapshot.plan.node_map()
    if not isinstance(stats, Project) or not row_local(stats):
        return None
    sizes = nodes[stats.input]
    if not _counts(sizes) or sizes.keys:
        return None
    counted = nodes[sizes.input]
    scan = nodes[counted.input] if isinstance(counted, Project) and row_local(counted) else counted
    if (not total_scan(scan) or scan.table != items.table or scan.predicate is not None
            or table_rows(bound, validated.snapshot.table_map()[scan.table]) >= 1 << 64):
        return None

    counts = {a.output: a.input for a in sizes.aggregates}
    total = {k for k, v in counts.items() if not validated.schemas[counted.id][v].nullable}
    stable = set()
    tested = set()
    for c in stats.columns:
        if c.expression.kind != "gt":
            continue
        a, b = c.expression.args
        if a.kind != "column" or a.column not in total:
            continue
        if b.kind == "column" and b.column in counts:
            tested.add(counts[b.column])
        elif b.kind != "literal" or b.value != 0:
            continue
        stable.add(c.output)
    return stable if len(tested) <= 1 else None


def _private_outputs(plan, cross, stable):
    """Copies of the raw counts and representatives may be dead."""
    nodes = plan.node_map()
    suffix = []
    node = nodes[plan.root]
    while node != cross:
        if not row_local(node):
            return False
        suffix.append(node)
        node = nodes[node.input]
    for node in reversed(suffix):
        if isinstance(node, Filter):
            if not expression_columns(node.predicate) <= stable:
                return False
        else:
            stable = {c.output for c in node.columns if expression_columns(c.expression) <= stable}
    return set(plan.output) <= stable


def global_flags(validated, bound):
    """Recognize X with a hit bit and global flags over the same table Y."""
    snapshot = validated.snapshot
    if bound is None or snapshot.plan.subplans or snapshot.stage_graph is not None or snapshot.has_scan_error:
        return None
    nodes = snapshot.plan.node_map()
    cross = row_source(nodes, snapshot.plan.root)
    if (not isinstance(cross, Join) or cross.kind != "cross" or cross.keys
            or cross.predicate.kind != "literal" or cross.predicate.value is not True):
        return None
    attached = _marker(nodes, validated.schemas, nodes[cross.left])
    if not attached:
        return None
    scan, items, stable = attached
    flags = _flags(validated, nodes[cross.right], items, bound)
    if flags is None or not _private_outputs(snapshot.plan, cross, stable | flags):
        return None
    return scan, items
