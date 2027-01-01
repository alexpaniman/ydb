"""Small subdomains for finding witnesses on the original pair of plans.

Counting past a page boundary and capping the sample size are heuristics.
Only a concrete difference on the unmodified plans can be lifted.
"""

from __future__ import annotations

from collections import Counter

from .bounds import RowBound, at_most_rows, cap_tables_at_one, default_rows, table_rows
from .ir import Aggregate, Filter, Join, Limit, Project, Scan, Snapshot, Sort
from .terminal_order import through_slice


MAX_PAGE_SAMPLE = 16


def join_sample(snapshots: tuple[Snapshot, Snapshot], bound: RowBound) -> RowBound | None:
    """Try one row per table and two for tables read under several aliases.

    Two filters on the same table can require distinct rows. Count the
    reads in each plan separately, taking the larger count per table.
    All the original predicates and row occurrences are evaluated.
    """
    if default_rows(bound) < 2 or any(s.stage_graph is not None for s in snapshots):
        return None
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
    once = frozenset(table for table, count in reads.items() if count == 1)
    sample = cap_tables_at_one(at_most_rows(bound, 2), once)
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


def _sample_rows(snapshots) -> int:
    """Reach the first distinguishing bag size or page boundary."""
    # One value twice still has the same mean. Add a third value
    # to distinguish a changed deduplication key or a missing DISTINCT.
    if any(_distinct_mean(s) for s in snapshots):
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
