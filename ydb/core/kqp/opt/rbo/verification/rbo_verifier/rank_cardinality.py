"""An inner self-join can demand more ranks than a partition can have.

Each equal ORDER BY tuple has one RANK (or DENSE_RANK). Gaps in RANK
are immaterial. We count distinct required ranks, never their distance.
The caller separately checks totality, including all window capacities.
"""

from dataclasses import dataclass

from .bounds import table_rows
from .effects import row_local, total_probe_expression, total_scan
from .evidence import Step, step
from .group_cardinality import trace_group_input
from .group_stability import order_independent_groups
from .ir import Aggregate, Expr, Filter, Join, Project, Scan, _plan_descendants
from .types import INTEGER_TYPES


_MODULUS = 1 << 64


def _peer_limit(plan, nodes, window, call, bound):
    """The entire order tuple must come from a single unpadded scan row."""
    keys = {item.column for item in call.order_by}
    if not keys:
        return 1
    source = window.input
    while True:
        node, fields = trace_group_input(nodes, source, keys)
        if len(fields) != len(keys):
            return None
        if isinstance(node, Scan):
            table = plan.snapshot.table_map()[node.table]
            if table.derived_from is None:
                return table_rows(bound, table)
            return None
        if not isinstance(node, Join) or node.kind not in {"inner", "cross"}:
            return None
        # Two aliases of the same table can contribute different rows.
        ports = [p for p in (node.left, node.right) if fields <= plan.schemas[p].keys()]
        if len(ports) != 1:
            return None
        source, = ports
        keys = fields


def _repeatable(plan, nodes, source, bound):
    """Each reference must see the same input bag, regardless of iteration order."""
    stable = order_independent_groups(plan, bound, 4 * len(nodes))
    for key in _plan_descendants(nodes, source):
        node = nodes[key]
        if total_scan(node) or row_local(node):
            continue
        if isinstance(node, Join) and node.kind in {"inner", "cross"} and total_probe_expression(node.predicate):
            continue
        if isinstance(node, Aggregate) and node.phase == "undefined" and stable(key):
            continue
        return False
    return True


def _offset(expr, ranks):
    """A rank plus a constant, in the Uint64 ring."""
    if expr.kind == "column":
        return ranks.get(expr.column)
    if expr.kind not in {"add", "sub"} or expr.result_type != "Uint64":
        return None
    rank, amount = expr.args
    if rank.kind != "column" or rank.column not in ranks:
        return None
    if amount.kind == "wrap_integral" and amount.result_type == "Uint64":
        amount, = amount.args
    if amount.kind != "literal" or amount.result_type not in INTEGER_TYPES or type(amount.value) is not int:
        return None
    change = amount.value if expr.kind == "add" else -amount.value
    return (ranks[rank.column] + change) % _MODULUS


@dataclass(frozen=True)
class _Branch:
    window: Project
    call: Expr
    partition: dict[str, str]
    ranks: dict[str, int]


def _branch(nodes, source):
    """Follow aliases and literal rank offsets up from the window."""
    node = nodes[source]
    path = []
    while isinstance(node, Filter) or isinstance(node, Project) and not node.logical_window:
        if isinstance(node, Project):
            path.append(node)
        node = nodes[node.input]
    if not isinstance(node, Project) or not node.logical_window:
        return None
    calls = [c for c in node.columns if c.expression.kind in {"window_rank", "window_dense_rank"}]
    if len(calls) != 1 or calls[0].expression.result_type != "Uint64":
        return None
    call = calls[0].expression
    ranks = {calls[0].output: 0}
    partition = {field: field for field in call.partition_by}
    for projection in (node, *reversed(path)):
        if projection is not node:
            ranks = {c.output: k for c in projection.columns if (k := _offset(c.expression, ranks)) is not None}
        partition = {c.output: partition[c.expression.column] for c in projection.columns
                     if c.expression.kind == "column" and c.expression.column in partition}
    return _Branch(node, call, partition, ranks)


def _directions(join):
    yield join.left, join.right, tuple((k.left, k.right) for k in join.keys)
    yield join.right, join.left, tuple((k.right, k.left) for k in join.keys)


def _required_offsets(center, peer, keys):
    """A rank equation applies within a partition only if all its keys agree."""
    if peer is None or center.window.id != peer.window.id:
        return set()
    matched = {center.partition[a] for a, b in keys
               if a in center.partition and center.partition[a] == peer.partition.get(b)}
    if matched != set(center.call.partition_by):
        return set()
    return {(center.ranks[a] - peer.ranks[b]) % _MODULUS for a, b in keys
            if a in center.ranks and b in peer.ranks}


def missing_rank_peer(plan, nodes, join, bound) -> Step | None:
    """Check a join of three branches, with the center on either port."""
    if join.kind != "inner" or plan.snapshot.plan.subplans:
        return None
    for pair, last, outer_keys in _directions(join):
        inner = nodes[pair]
        if not isinstance(inner, Join) or inner.kind != "inner":
            continue
        for first, second, inner_keys in _directions(inner):
            center = _branch(nodes, first)
            if center is None:
                continue
            offsets = {0} | _required_offsets(center, _branch(nodes, second), inner_keys)
            offsets.update(_required_offsets(center, _branch(nodes, last), outer_keys))
            if len(offsets) < 2:
                continue
            limit = _peer_limit(plan, nodes, center.window, center.call, bound)
            if limit is not None and len(offsets) > limit and _repeatable(plan, nodes, center.window.input, bound):
                return step("insufficient_rank_peers", join=join.id, window=center.window.id,
                            function=center.call.kind, partition=tuple(center.call.partition_by),
                            order=tuple(k.column for k in center.call.order_by),
                            required_ranks=len(offsets), maximum_peer_groups=limit)
    return None
