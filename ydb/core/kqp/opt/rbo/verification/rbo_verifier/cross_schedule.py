"""Plan delayed cross products without looking at solver rows.

Only a swap of the first two factors can change the order of the surviving
tuples. Further promotions require a unique match for the prefix already
visited. The evaluator checks row provenance before using each lookup.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Mapping

from .ir import Column, Expr, Filter, Join, JoinKey, Scan
from .keys import direct_equalities
from .types import BOOL

if TYPE_CHECKING:
    from .analysis import AnalyzedPlan


def _unconditional(node):
    p = node.predicate
    return p.kind == "literal" and p.result_type == BOOL and p.nullable is False and p.value is True


def direct_unique_rhs_scan(
    context: AnalyzedPlan, node: Join, left_schema: Mapping[str, Column] | None = None,
) -> Scan | None:
    """Check catalog eligibility only. The actual rows must still come from this scan."""
    right = context.nodes[node.right]
    if (node.kind not in {"inner", "left"} or not isinstance(right, Scan)
            or right.predicate is not None or right.pushed_limit is not None or not _unconditional(node)):
        return None

    # Catalog uniqueness is stated on source values. Comparison coercions
    # could collapse distinct keys. A promoted lookup may see a new prefix.
    if left_schema is None:
        left_schema = context.schemas[node.left]
    right_schema = context.schemas[node.right]
    compared = {k.right for k in node.keys if left_schema[k.left].type == right_schema[k.right].type}
    sources = {c.source for c in right.columns if c.output in compared}
    table = context.snapshot.table_map()[right.table]
    columns = table.column_map()
    if any(all(name in sources and not columns[name].nullable for name in key.columns)
           for key in table.unique_keys):
        return right
    return None


def _lookup_keys(context, node, equalities, available):
    right = context.schemas[node.right]
    keys = []
    for a, b in equalities:
        if b in available and a in right:
            a, b = b, a
        if a in available and b in right and available[a].type == right[b].type:
            key = JoinKey(a, b)
            if key not in keys:
                keys.append(key)
    if not keys:
        return ()
    promoted = replace(node, kind="inner", keys=tuple(keys))
    return promoted.keys if direct_unique_rhs_scan(context, promoted, available) is not None else ()


@dataclass(frozen=True, slots=True)
class Product:
    """A private spine, in original port order, with an optional first lookup in reverse."""

    spine: tuple[Join, ...]
    conjuncts: tuple[Expr, ...]
    equalities: tuple[tuple[str, str], ...]
    swap: tuple[Join, tuple[JoinKey, ...]] | None

    @property
    def factors(self):
        return (self.spine[0].left, *(j.right for j in self.spine))

    def schedule(self, context: AnalyzedPlan):
        """Move a later factor only once its complete key is already fixed."""
        pending = list(self.spine)
        steps = []
        seed = self.spine[0].left
        available = dict(context.schemas[seed])
        if self.swap:
            seed = pending.pop(0).right
            steps.append(self.swap)
            available.update(context.schemas[seed])
        while pending:
            selected, keys = 0, ()
            for i, candidate in enumerate(pending):
                matches = _lookup_keys(context, candidate, self.equalities, available)
                if matches:
                    selected, keys = i, matches
                    break
            factor = pending.pop(selected)
            steps.append((factor, keys))
            available.update(context.schemas[factor.right])
        return seed, tuple(steps)


def delayed_product(context: AnalyzedPlan, node: Filter) -> Product | None:
    """Find the exact first pair and key tests before any alias or predicate rewriting."""
    if context.snapshot.stage_graph is not None or node.id in context.subplans_by_consumer:
        return None
    spine = []
    parent = node.id
    item = context.nodes[node.input]
    while isinstance(item, Join) and item.kind == "cross" and not item.keys and _unconditional(item):
        if context.parents[item.id] != {parent}:
            return None
        spine.append(item)
        parent = item.id
        item = context.nodes[item.left]
    if not spine:
        return None
    spine.reverse()
    if context.snapshot.plan.subplans:
        touched = {item.id} | {k for j in spine for k in (j.id, j.right)}
        if any(s.root in touched for s in context.snapshot.plan.subplans):
            return None

    # Nested ANDs are residual tests. Only direct top-level equalities
    # participate in the lookup decision, with the original right side first.
    p = node.predicate
    terms = p.args if p.kind == "and" else (p,)
    equalities = tuple(direct_equalities(terms))
    first = spine[0]
    swap = None
    if isinstance(item, Scan) and not _lookup_keys(context, first, equalities, context.schemas[first.left]):
        reverse = replace(first, left=first.right, right=first.left)
        keys = _lookup_keys(context, reverse, equalities, context.schemas[first.right])
        if keys:
            swap = reverse, keys
    return Product(tuple(spine), terms, equalities, swap)
