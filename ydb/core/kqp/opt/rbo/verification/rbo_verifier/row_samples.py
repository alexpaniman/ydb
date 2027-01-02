"""Small subdomains for finding witnesses on the original pair of plans.

Counting past a page boundary and capping the sample size are heuristics.
Only a concrete difference on the unmodified plans can be lifted.
"""

from __future__ import annotations

from collections import Counter

from .bounds import RowBound, at_most_rows, cap_table_rows, default_rows, table_rows
from .group_cardinality import sorted_group
from .ir import (
    Aggregate, Filter, Join, Limit, Project, Scan, Snapshot, Sort, UnionAll, _conjuncts, expression_columns,
    plan_node_inputs,
)
from .scan_matching import rename_predicate
from .terminal_order import through_slice


MAX_PAGE_SAMPLE = 16
_MAX_ALTERNATIVES = 16


def _union_reads(snapshot: Snapshot) -> Counter[str] | None:
    """Suggest rows for one combination of UNION ALL inputs.

    Two joined unions may read every table twice, yet one candidate
    result can use different arms on the two sides. Prefer a combination
    covering many distinct tables. A left join can use an empty right
    side. These counts only guide search, even under grouping and filters.
    """
    nodes = snapshot.plan.nodes
    if snapshot.plan.subplans or not any(isinstance(n, UnionAll) for n in nodes):
        return None
    tables = snapshot.table_map()
    reads: dict[str, tuple[Counter[str], ...]] = {}
    for node in nodes:
        inputs = plan_node_inputs(node)
        if any(source not in reads for source in inputs):
            return None
        if isinstance(node, Scan):
            reads[node.id] = (Counter({tables[node.table].derived_from or node.table: 1}),)
        elif isinstance(node, (Project, Filter, Sort, Limit, Aggregate)):
            reads[node.id] = reads[node.input]
        elif isinstance(node, UnionAll):
            if sum(len(reads[source]) for source in inputs) > _MAX_ALTERNATIVES:
                return None
            reads[node.id] = tuple(option for source in inputs for option in reads[source])
        elif isinstance(node, Join) and node.kind == "left":
            reads[node.id] = reads[node.left]
        elif isinstance(node, Join) and node.kind in ("cross", "inner"):
            left, right = reads[node.left], reads[node.right]
            if len(left) * len(right) > _MAX_ALTERNATIVES:
                return None
            reads[node.id] = tuple(a + b for a in left for b in right)
        else:
            return None
    return max(reads[snapshot.plan.root], key=len, default=None)


def _count_threshold(group: Aggregate, where: Filter) -> int | None:
    """First count that can pass a direct lower bound or equality test."""
    counts = {a.output for a in group.aggregates if a.function == "count" and not a.distinct}
    minimum = 0
    for expr in _conjuncts(where.predicate):
        if expr.kind not in ("eq", "gt", "gte", "lt", "lte"):
            continue
        x, y = expr.args
        if expr.kind in ("lt", "lte") or expr.kind == "eq" and x.kind == "literal":
            x, y = y, x
        if x.kind == "column" and x.column in counts and y.kind == "literal" and type(y.value) is int:
            minimum = max(minimum, y.value + int(expr.kind in ("gt", "lt")))
    return minimum if 3 <= minimum <= MAX_PAGE_SAMPLE else None


def _count_sample(snapshot: Snapshot, bound: RowBound) -> RowBound | None:
    """Try many matching rows on one input and one row in the other tables.

    A scan that omits a key column can return repeated tuples even when
    every storage key is distinct. Prefer it to a scan exposing a full
    unique key. Give an average feeding the group a second value so one
    row can exceed its own group mean. The full plans and original
    integrity constraints decide whether duplicates actually occur.
    """
    nodes = snapshot.plan.node_map()
    tables = snapshot.table_map()
    for node in snapshot.plan.nodes:
        if not isinstance(node, Filter) or not isinstance(group := nodes[node.input], Aggregate):
            continue
        count = _count_threshold(group, node)
        if count is None:
            continue
        pending = [group.input]
        seen = set()
        candidates = []
        means = set()
        while pending:
            source = pending.pop()
            if source in seen:
                continue
            seen.add(source)
            op = nodes[source]
            if isinstance(op, Scan):
                table = tables[op.table]
                base = tables[table.derived_from] if table.derived_from else table
                if table_rows(bound, base) >= count:
                    fields = {c.source for c in op.columns}
                    unique = any(set(key.columns) <= fields for key in base.unique_keys)
                    candidates.append((unique, base.name))
            elif isinstance(op, (Join, Project, Filter, Sort, Limit)):
                pending.extend(plan_node_inputs(op))
            elif isinstance(op, Aggregate) and any(t.function == "avg" for t in op.aggregates):
                source = nodes[op.input]
                while isinstance(source, (Filter, Project)):
                    source = nodes[source.input]
                if isinstance(source, Scan):
                    means.add(tables[source.table].derived_from or source.table)
        if candidates:
            _, target = min(candidates)
            limits = {t.name: count if t.name == target else 1 for t in snapshot.tables if not t.derived_from}
            if others := means - {target}:
                limits[min(others)] = 2
            return cap_table_rows(at_most_rows(bound, count), limits)
    return None


def _shared_lookups(snapshot: Snapshot) -> set[str]:
    """Try reusing a single lookup row across aliases of a keyed table.

    Two different facts can share the same dimension value. Keep two
    slots for a scan with a hidden key, and for a dimension that can
    distinguish the groups averaged together. Prefer varying a dimension
    whose grouping columns all disappear in the second reduction.
    """
    nodes = snapshot.plan.node_map()
    if snapshot.plan.subplans or any(isinstance(n, UnionAll) for n in nodes.values()):
        return set()
    varying, fixed = set(), set()
    extrema = False
    for node in nodes.values():
        if not isinstance(node, Aggregate) or not node.aggregates:
            continue
        if not node.keys and all(a.function in ("min", "max") for a in node.aggregates):
            extrema = True
        source = nodes[node.input]
        if isinstance(source, Aggregate) and any(a.function == "avg" for a in node.aggregates):
            fixed.update(node.keys)
            varying.update(set(source.keys) - set(node.keys))
    if not varying and not extrema:
        return set()

    tables = snapshot.table_map()
    lookups, multiple, conditions = set(), set(), {}
    for node in nodes.values():
        scan = nodes[node.input] if isinstance(node, Filter) else node
        if not isinstance(scan, Scan):
            continue
        table = tables[tables[scan.table].derived_from or scan.table]
        # A pair of lookups with different restrictions can need two
        # rows even when both scans project the entire primary key.
        if node.predicate is not None:
            aliases = {c.output: c.source for c in scan.columns + scan.predicate_columns}
            if not expression_columns(node.predicate) <= aliases.keys():
                multiple.add(table.name)
            else:
                test = rename_predicate(node.predicate, aliases)
                if conditions.setdefault(table.name, test) != test:
                    multiple.add(table.name)
        if node is not scan:
            continue
        fields = {c.source for c in scan.columns}
        output = {c.output for c in scan.columns}
        if (not any(set(k.columns) <= fields for k in table.unique_keys)
                or not varying.isdisjoint(output) and fixed.isdisjoint(output)):
            multiple.add(table.name)
        else:
            lookups.add(table.name)
    return lookups - multiple if multiple else set()


def join_sample(snapshots: tuple[Snapshot, Snapshot], bound: RowBound) -> RowBound | None:
    """Try a group threshold, repeated reads or a joined UNION alternative.

    Two filters on the same table can require distinct rows. Count the
    reads in each plan separately, taking the larger count per table.
    All the original predicates and row occurrences are evaluated.
    """
    if default_rows(bound) < 2 or any(not isinstance(s, Snapshot) or s.stage_graph is not None for s in snapshots):
        return None
    if default_rows(bound) >= 3:
        for snapshot in snapshots:
            sample = _count_sample(snapshot, bound)
            if sample is not None and any(table_rows(sample, t) < table_rows(bound, t) for t in snapshot.tables):
                return sample
    reads = Counter()
    has_product = False
    for snapshot in snapshots:
        nodes = snapshot.plan.nodes
        tables = snapshot.table_map()
        scans = Counter(tables[n.table].derived_from or n.table for n in nodes if isinstance(n, Scan))
        reads |= scans
        if sum(scans.values()) >= 3 and any(isinstance(n, Join) for n in nodes):
            has_product = True
    if not has_product or len(reads) < 2:
        return None
    limits = {name: 1 for name, count in reads.items() if count == 1}
    if not limits:
        a, b = map(_union_reads, snapshots)
        if a and b:
            limits = {name: max(a[name], b[name]) for name in reads}
    if len(reads.keys() - limits.keys()) >= 2:
        # Try sharing lookups when several tables have repeated reads.
        a, b = map(_shared_lookups, snapshots)
        limits.update({name: 1 for name in a & b})
    sample = cap_table_rows(at_most_rows(bound, 2), limits)
    if any(table_rows(sample, t) < table_rows(bound, t) for s in snapshots for t in s.tables):
        return sample
    return None


def _page_interval(snapshot):
    """Estimate the prefix needed to reach a page on one unbranched scan.

    Ignoring filters is safe only as a search hint. The explicit comparison
    still evaluates every operator including all filters and ordering keys.
    """
    if snapshot.plan.subplans:
        return None
    nodes = snapshot.plan.node_map()
    node = nodes[snapshot.plan.root]
    start, stop = 0, None
    while isinstance(node, (Project, Filter, Sort, Limit, Scan)):
        if isinstance(node, Limit):
            if node.count.kind != "literal" or node.offset is not None and node.offset.kind != "literal":
                return None
            start, stop = through_slice(start, stop, node.count.value, node.offset.value if node.offset else 0)
        elif isinstance(node, (Sort, Scan)):
            count = node.limit if isinstance(node, Sort) else node.pushed_limit
            if count is not None:
                if count.kind != "literal":
                    return None
                start, stop = through_slice(start, stop, count.value)
            if isinstance(node, Scan):
                return start, stop
        node = nodes[node.input]
    return None


def _distinct_mean(snapshot):
    """A retained DISTINCT or a deduplication feeding a separate AVG."""
    nodes = snapshot.plan.node_map()
    for group in nodes.values():
        if not isinstance(group, Aggregate):
            continue
        means = [t for t in group.aggregates if t.function == "avg"]
        if not means:
            continue
        if any(t.distinct for t in means):
            return True
        source = nodes[group.input]
        while isinstance(source, (Filter, Project)):
            source = nodes[source.input]
        if isinstance(source, Aggregate) and not source.aggregates:
            return True
    return False


def terminal_sort(snapshot):
    """Find a final comparator for sampling, even under a projection or a page."""
    nodes = snapshot.plan.node_map()
    node = nodes[snapshot.plan.root]
    while isinstance(node, (Project, Filter, Limit)):
        node = nodes[node.input]
    return node if isinstance(node, Sort) else None


def _count_order(snapshot):
    """A final Uint64 SUM can be merging counts. Try three rows even then."""
    node = terminal_sort(snapshot)
    if node is not None and (source := sorted_group(snapshot.plan.node_map(), node)):
        group, fields = source
        counts = {t.output for t in group.aggregates if t.function == "count"
                  or group.phase == "final" and t.function == "sum" and t.output_type == "Uint64"}
        return tuple((i, k.ascending) for i, k in enumerate(node.order) if fields[i] in counts)
    return ()


def _sample_rows(snapshots) -> int:
    """Reach the first distinguishing bag size or page boundary."""
    # One value twice still has the same mean. Add a third value
    # to distinguish a changed deduplication key or a missing DISTINCT.
    if any(_distinct_mean(s) for s in snapshots):
        return 3
    # Two groups can have counts 1 and 2. Sorting two singleton groups
    # by COUNT(*) in either direction would leave them tied.
    if _count_order(snapshots[0]) != _count_order(snapshots[1]):
        return 3
    left, right = map(_page_interval, snapshots)
    if left is None or right is None:
        return 2
    skip = min(left[0], right[0])
    if left[0] == right[0] and left[1] != right[1]:
        skip = min(end for end in (left[1], right[1]) if end is not None)
    return max(2, skip + 1) if skip < MAX_PAGE_SAMPLE else 2


def witness_sample(
    snapshots: tuple[Snapshot, Snapshot], bound: RowBound, *, sweep=(),
) -> RowBound | None:
    """Preserve all domain restrictions, including tighter per-table limits."""
    size = _sample_rows(snapshots)
    if size in sweep or size >= default_rows(bound):
        return None
    if not any(table_rows(bound, t) > size for s in snapshots for t in s.tables):
        return None
    return at_most_rows(bound, size)
