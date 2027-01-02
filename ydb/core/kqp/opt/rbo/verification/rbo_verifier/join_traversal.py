"""Trace changes to logical join iteration before erasing column aliases.

A scan key copied under two aliases propagates under only one of them.
Trace the actual choice, including the preference for looking up the
right key. With compaction disabled only direct scans can be looked up.
"""

from enum import Enum, auto

from . import keys
from .analysis import AnalyzedPlan
from .cross_schedule import delayed_product, direct_unique_rhs_scan
from .ir import Aggregate, EmptySource, Filter, Join, OuterBind, Project, Scan, UnionAll


class VisitChange(Enum):
    SWAPPED_PRODUCT = auto()
    RIGHT_FIRST_WHEN_COMPACT = auto()
    INTERLEAVED = auto()
    INTERLEAVED_WHEN_COMPACT = auto()


# None is a known absence of a propagated key. This sentinel means that
# the key depends on a runtime decision or an operator outside this proof.
_UNKNOWN = object()


def _join(context, node, left, right, changes, matched):
    if node.kind not in {"inner", "left", "right"}:
        if node.kind in {"full", "exclusion"}:
            return None
        if _UNKNOWN in (left, right):
            return _UNKNOWN
        return keys.join_key(node.kind, left, right)

    if _UNKNOWN in (left, right):
        changes[node.id] = None
        return _UNKNOWN

    side = keys.lookup_side(node, left, right, context.schemas[node.left].values(),
                            context.schemas[node.right].values(), context=context,
                            matched_left=matched.get(node.left), matched_right=matched.get(node.right))
    direct = direct_unique_rhs_scan(context, node) is not None
    if side == node.kind:  # The preserved side is the lookup table.
        if not direct:
            # One match slot per opposite row, then the preserved
            # misses in their original order. No unconditional key.
            if side == "left":
                changes[node.id] = VisitChange.RIGHT_FIRST_WHEN_COMPACT
            probe = right if side == "left" else left
            if probe:
                matched[node.id] = keys.MatchedKey(node.id, probe)
            return None
        side = None
    if node.kind == "inner":
        # Looking up the right key visits matches in reference order.
        if side == "left":
            changes[node.id] = VisitChange.RIGHT_FIRST_WHEN_COMPACT
    elif direct or side:
        # The reference outer join emits all matches before any misses.
        # A compact lookup interleaves them in the preserved input order.
        changes[node.id] = VisitChange.INTERLEAVED if direct else VisitChange.INTERLEAVED_WHEN_COMPACT

    if side == "left":
        return right
    if side == "right" or direct:
        return left
    return keys.join_key(node.kind, left, right)


def _filtered(context, node, key, changes):
    product = delayed_product(context, node)
    if product is None:
        return key
    if product.swap:
        changes[product.spine[0].id] = VisitChange.SWAPPED_PRODUCT
        return None
    if key is None:
        return None
    # Factoring drops the prefix key. Without a promoted lookup it can
    # depend on whether pruning eliminated any statically absent rows.
    _, schedule = product.schedule(context)
    return None if any(fields for _, fields in schedule) else _UNKNOWN


def traversal_changes(context) -> dict[str, VisitChange | None]:
    """Map join IDs to deviations from reference order, or None if undecided.

    This is for logical execution without injected rows or stage edges.
    Validation establishes child schemas before their consumers.
    """
    tables = context.snapshot.table_map()
    propagated = {}
    matched = {}
    changes = {}
    for name in context.schemas:
        node = context.nodes[name]
        if isinstance(node, Scan):
            key = keys.scan_unique_key(node, tables[node.table])
        elif isinstance(node, Project):
            source = propagated[node.input]
            key = _UNKNOWN if source is _UNKNOWN else keys.projected_key(source, node)
        elif isinstance(node, Aggregate):
            key = keys.aggregate_unique_key(node)
        elif isinstance(node, (UnionAll, EmptySource)):
            key = None
        elif isinstance(node, OuterBind):
            key = propagated[node.input]
        elif isinstance(node, Filter):
            key = _filtered(context, node, propagated[node.input], changes)
        elif isinstance(node, Join):
            key = _join(context, node, propagated[node.left], propagated[node.right], changes, matched)
        else:
            key = _UNKNOWN
        propagated[name] = key
    return changes


def same_matched_visits(outer: AnalyzedPlan, inner: AnalyzedPlan, link: Join) -> bool:
    """Compare traversal after discarding all unmatched rows of one join.

    The graphs differ only in the kind of this join. A unique lookup
    interleaves misses with matches in probe order. Removing those misses
    leaves a LEFT JOIN in left-first order. A compact RIGHT JOIN with
    interleaved misses visits the right input first. Check every other
    site too, since the changed join can propagate a different key.
    """
    visits = traversal_changes(outer)
    if None in visits.values():
        return False
    if visits.get(link.id) in (VisitChange.INTERLEAVED, VisitChange.INTERLEAVED_WHEN_COMPACT):
        if link.kind == "left":
            del visits[link.id]
        elif link.kind == "right" and visits[link.id] == VisitChange.INTERLEAVED_WHEN_COMPACT:
            visits[link.id] = VisitChange.RIGHT_FIRST_WHEN_COMPACT
        else:
            return False
    return visits == traversal_changes(inner)
