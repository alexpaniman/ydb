"""Evaluate the supports of global extrema over inner joins.

The reduction sees only a set of argument tuples. A tuple is present iff
some assignment to the remaining *row slots* satisfies every input guard
and join key. Eliminate those finite indices by Boolean distributivity.
No join equality or dependency is inferred and no scan bound changes.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from itertools import product
from math import prod

from . import construction, join, smt
from .analysis import AnalyzedPlan
from .ir import Aggregate, Expr, Filter, Join, JoinKey, PlanNode, Project, Scan
from .rows import Relation, RelationFamily, Row, combine_families
from .types import is_exact_group_type


# Limit planning as well as assignments on a single projected table.
_MAX_PORTS = 64
_MIN_PRODUCT = 256
_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


@dataclass(frozen=True, slots=True)
class _Factor:
    ports: tuple[int, ...]
    tests: dict[tuple[int, ...], smt.Term]

    def at(self, slots: dict[int, int]) -> smt.Term:
        return self.tests[tuple(slots[i] for i in self.ports)]


def _assignments(ports: tuple[int, ...], counts: tuple[int, ...]):
    return product(*(range(counts[i]) for i in ports))


def _project(
    factors: list[_Factor], ports: tuple[int, ...], counts: tuple[int, ...],
) -> dict[tuple[int, ...], smt.Term] | None:
    """Return one guard per retained slot tuple. A large clique uses ordinary evaluation.

    For fixed neighbors, all factors that omit the eliminated axis are
    constant across its slots. Keep them outside the OR. The new factor
    joins the other axes that shared a test with the eliminated one.
    """
    budget = construction.MAX_RELATION_ROW_PAIRS
    remaining = set(range(len(counts))) - set(ports)
    while remaining:
        def scope(i):
            return {p for f in factors if i in f.ports for p in f.ports}

        # The order affects construction cost only. Eliminate cheap axes first.
        axis = min(remaining, key=lambda i: (prod(counts[p] for p in scope(i)), i))
        remaining.remove(axis)
        neighbors = tuple(sorted(scope(axis) - {axis}))
        terms = [f for f in factors if axis in f.ports]
        factors = [f for f in factors if axis not in f.ports]
        table = {}
        budget -= prod(counts[p] for p in neighbors) * counts[axis] * len(terms)
        if budget < 0:
            return None
        for indices in _assignments(neighbors, counts):
            slots = dict(zip(neighbors, indices))
            cases = []
            for slot in range(counts[axis]):
                slots[axis] = slot
                cases.append(smt.and_(*(f.at(slots) for f in terms)))
            table[indices] = join.any_match(tuple(cases))
        factors.append(_Factor(neighbors, table))

    if prod(counts[p] for p in ports) * len(factors) > budget:
        return None
    table = {}
    for indices in _assignments(ports, counts):
        slots = dict(zip(ports, indices))
        table[indices] = smt.and_(*(f.at(slots) for f in factors))
    return table


def _leaves(root: str, nodes: Mapping[str, PlanNode]) -> tuple[list[str], list[JoinKey]] | None:
    pending, leaves, keys, joins = [root], [], [], set()
    while pending:
        node = nodes[pending.pop()]
        if isinstance(node, Join):
            if (node.kind not in {"inner", "cross"} or node.predicate != _TRUE
                    or node.id in joins or len(joins) >= _MAX_PORTS - 1):
                return None
            joins.add(node.id)
            keys.extend(node.keys)
            pending.extend((node.right, node.left))
        else:
            leaves.append(node.id)
            while isinstance(node, (Project, Filter)):
                if isinstance(node, Project) and node.logical_window:
                    return None
                node = nodes[node.input]
            if not isinstance(node, Scan) or not node.can_summarize_as_bag:
                return None
    return leaves, keys


def extrema_input(
    node: Aggregate,
    context: AnalyzedPlan,
    evaluate: Callable[[str], RelationFamily],
    matches: Callable[[JoinKey, Row, Row], smt.Term],
) -> RelationFamily | None:
    """Private reduction input. Only exact extrema can consume this projection."""
    if (node.keys or node.phase != "undefined" or not node.aggregates or node.distinct_all
            or any(t.function not in ("min", "max") or t.distinct or t.unwrap
                   or not is_exact_group_type(t.output_type) for t in node.aggregates)
            or not isinstance(context.nodes[node.input], Join)):
        return None
    inputs = _leaves(node.input, context.nodes)
    if inputs is None:
        return None
    leaves, keys = inputs
    families = tuple(evaluate(n) for n in leaves)
    if any(len(f.outcomes) != 1 for f in families):
        return None
    sources = tuple(f.outcomes[0].relation for f in families)
    counts = tuple(len(r.rows) for r in sources)
    if prod(counts) < _MIN_PRODUCT:
        return None
    origins = {c.name: i for i, source in enumerate(sources) for c in source.columns}
    if len(origins) != sum(len(source.columns) for source in sources):
        return None
    arguments = tuple(dict.fromkeys(t.input for t in node.aggregates))
    ports = tuple(sorted({origins[k] for k in arguments}))
    if prod(counts[i] for i in ports) > construction.MAX_RELATION_ROWS:
        return None

    # Each leaf occurrence has a separate slot even for two reads of
    # one table. Their payloads still come from the same symbolic database.
    pairs = sum(counts[origins[k.left]] * counts[origins[k.right]] for k in keys)
    if pairs > construction.MAX_RELATION_ROW_PAIRS:
        return None
    factors = [_Factor((i,), {(j,): row.present for j, row in enumerate(source.rows)})
               for i, source in enumerate(sources)]
    for key in keys:
        left, right = origins[key.left], origins[key.right]
        tests = {(i, j): matches(key, a, b) for i, a in enumerate(sources[left].rows)
                 for j, b in enumerate(sources[right].rows)}
        factors.append(_Factor((left, right), tests))
    support = _project(factors, ports, counts)
    if support is None:
        return None

    columns = tuple(context.schemas[node.input][k] for k in arguments)

    def project(inputs):
        rows = []
        for indices, present in support.items():
            selected = {i: inputs[i].rows[j] for i, j in zip(ports, indices)}
            rows.append(Row(present, {k: selected[origins[k]].values[k] for k in arguments}))
        return Relation(columns, tuple(rows))

    # Keep every original input's error flag, enabledness and shared decisions.
    return combine_families(families, project)
