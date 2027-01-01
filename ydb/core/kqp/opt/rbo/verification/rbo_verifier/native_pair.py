"""Read native plan pairs and retry their original bytes under another decoding.

The observation, comparison and every fallback must refer to the same
archives. A second decoding can expose rows or a window program. A new
digest invalidates the comparison.
"""

from __future__ import annotations

from .bounds import at_most_rows, table_rows
from .ir import (
    Aggregate, Filter, Join, Limit, NativeContextBoundary, NativeWindowProgram, Project, ResultObservation,
    Scan, Snapshot, SnapshotError, Sort,
)
from .terminal_order import through_slice
from .verify import VerificationError, WindowBoundError, build_transformation_pair_problem
from .witness_search import MAX_PAGE_SAMPLE


def _pinned_window(path, native_loader, expected_digest):
    program, digest = native_loader(path, window_program=True)
    if digest != expected_digest:
        raise SnapshotError("native plan bytes changed while reading window pipeline")
    return program


def load_native_pair(before, after, observation, native_loader, observation_loader=None):
    """Keep the original byte identity even if a proof needs a second decoding."""
    snapshots = {}
    digests = {}
    for role, path in (("before", before), ("after", after), ("observation", observation)):
        if path is None:
            continue
        if path not in snapshots:
            loader = observation_loader if role == "observation" and observation_loader else native_loader
            snapshots[path] = loader(path)
        digest = snapshots[path][1]
        if not isinstance(digest, str) or not digest:
            raise SnapshotError(f"missing native archive hash for {role}")
        digests[role] = digest
    # A whole-partition window can become a join that the ordinary decoder
    # already understands. Obtain the same proof representation on both sides
    # and pin any second reading to the bytes from the first.
    if isinstance(snapshots[before][0], NativeWindowProgram) != isinstance(snapshots[after][0], NativeWindowProgram):
        other = after if isinstance(snapshots[before][0], NativeWindowProgram) else before
        if not isinstance(snapshots[other][0], NativeContextBoundary):
            digest = snapshots[other][1]
            program = _pinned_window(other, native_loader, digest)
            if program is not None:
                snapshots[other] = program, digest
    definition = None
    if observation is not None:
        definition = snapshots[before if digests["before"] == digests["observation"] else observation][0]
    return snapshots[before][0], snapshots[after][0], definition, digests


def partition_expansion(inputs):
    """A cheap dispatch check. The native reader validates both complete pipelines."""
    def window(plan):
        return any(isinstance(n, Project) and n.logical_window for n in plan.nodes)

    def lookup(plan):
        return any(isinstance(n, Aggregate) for n in plan.nodes) and any(isinstance(n, Join) for n in plan.nodes)

    a, b = inputs
    if not isinstance(a, Snapshot) or not isinstance(b, Snapshot):
        return False
    return (window(a.plan) and lookup(b.plan)) or (window(b.plan) and lookup(a.plan))


def replay_windows(options, native_loader, digests, observation, bound, solver_ms):
    """Require a checked terminal observation and two digest-pinned native programs."""
    if getattr(options, "assume_total_udfs", None) is not None:
        return None
    # load_native_pair reuses an ordinary Snapshot for an identical anchor.
    # Its ordered interface can come from the same bytes in the window reader.
    anchor = next((role for role in ("before", "after") if digests[role] == digests.get("observation")), None)
    if not isinstance(observation, ResultObservation) and not (isinstance(observation, Snapshot) and anchor):
        return None
    left = _pinned_window(options.before, native_loader, digests["before"])
    if left is None:
        return None
    right = _pinned_window(options.after, native_loader, digests["after"])
    if right is None:
        return None
    if isinstance(observation, Snapshot):
        observation = (left if anchor == "before" else right).observation
    return build_transformation_pair_problem(left, right, bound, solver_ms, observation_snapshot=observation)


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


def _sample_rows(snapshots):
    """Reach a differing page boundary, or the first row of a common page."""
    left, right = map(_page_interval, snapshots)
    if left is None or right is None:
        return 2
    skip = min(left[0], right[0])
    if left[0] == right[0] and left[1] != right[1]:
        skip = min(end for end in (left[1], right[1]) if end is not None)
    return max(2, skip + 1) if skip < MAX_PAGE_SAMPLE else 2


def explicit_pair(inputs, options, native_loader, digests, observation, bound, solver_ms, failure):
    """Keep the original comparison. Only a witness can escape a reduced domain."""
    snapshots = []
    for role, snapshot in zip(("before", "after"), inputs, strict=True):
        if isinstance(snapshot, NativeWindowProgram):
            # A replay token has no row semantics. Reopen the exact bytes
            # used for this side, never a reconstructed window expression.
            try:
                snapshot, digest = native_loader(getattr(options, role), explicit_rows=True)
            except SnapshotError:
                raise failure from None
            if digest != digests[role]:
                raise SnapshotError("native plan bytes changed while reading window rows")
        if not isinstance(snapshot, Snapshot) or snapshot.stage_graph is not None:
            raise failure
        snapshots.append(snapshot)
    sample = bound
    size = _sample_rows(snapshots)
    if options.rows > size and any(table_rows(bound, t) > size for s in snapshots for t in s.tables):
        # A sweep can check this same pair separately and lift witnesses
        # after comparing the input digests and limits. A chain may check
        # different intermediate pairs at each bound.
        if not options.via and size in (options.row_bounds or ()):
            raise failure
        # Keep all value and per-table restrictions. TableRowBounds clips
        # explicit table caps when the default is reduced.
        sample = at_most_rows(bound, size)
    try:
        problem = build_transformation_pair_problem(
            *snapshots, sample, solver_ms, observation_snapshot=observation, explicit_rows=True)
    except VerificationError:
        raise failure from None
    return problem


def replay_scalar_products(options, native_loader, digests, inputs, observation, bound, solver_ms):
    """Retry a row allocation failure after global windows have become joins."""
    for snapshot in inputs:
        if not (any(isinstance(n, Join) and n.kind == "cross" for n in snapshot.plan.nodes)
                and any(isinstance(n, Aggregate) and not n.keys for n in snapshot.plan.nodes)):
            return None
    try:
        return replay_windows(options, native_loader, digests, observation, bound, solver_ms)
    except WindowBoundError:
        raise
    except VerificationError:
        return None  # Keep the original row diagnostic when the proof does not apply.
