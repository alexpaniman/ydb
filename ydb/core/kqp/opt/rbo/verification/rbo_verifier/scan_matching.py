"""Match independent row variables across reordered self-joins.

Alias names and hashes only propose bijections. The caller must compare
the complete signatures with the proposed labels. The fallback below
rebuilds the signatures with exact interning and returns their common value.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from collections import Counter, defaultdict
from dataclasses import replace

from .effects import total_probe_expression
from .model import Expr, Filter, Scan

if TYPE_CHECKING:
    from .logical_terms import ResultSignature


def rename_predicate(expr: Expr, aliases: dict[str, str]) -> Expr:
    """Rebind only column leaves of an already checked predicate."""
    if expr.kind == "column":
        return replace(expr, column=aliases[expr.column])
    return replace(expr, args=tuple(rename_predicate(a, aliases) for a in expr.args)) if expr.args else expr


def filtered_scan(node, nodes):
    """Collect total filters from consumer to scan. Callers must check the read itself."""
    filters = []
    while isinstance(node, Filter):
        if not total_probe_expression(node.predicate):
            return None, ()
        filters.append(node)
        node = nodes[node.input]
    return (node, tuple(filters)) if isinstance(node, Scan) else (None, ())


def scan_labels_for_aliases(before, after):
    """Propose self-join labels from surviving aliases, including copies of a shared subtree."""
    def scans(snapshot):
        groups = defaultdict(list)
        for node in snapshot.plan.nodes:
            if isinstance(node, Scan):
                groups[node.table].append(node)
        return groups

    left, right = scans(before), scans(after)
    labels = {}, {}
    for table, scans_left in left.items():
        scans_right = right[table]
        width = len(scans_left)
        if not 2 <= width <= len(scans_right) <= 64 or len(scans_right) % width:
            continue
        columns = [set(n.columns + n.predicate_columns) for n in scans_left]
        matches = [[i for i, fields in enumerate(columns) if fields.intersection(n.columns + n.predicate_columns)]
                   for n in scans_right[:width]]
        # A scan feeding COUNT(*) can have no surviving columns. When
        # the other aliases already fix all but one pairing, complete the
        # permutation by elimination. The full signatures still have to
        # agree, including predicates on that last scan.
        if matches.count([]) == 1:
            unused = set(range(width)) - {m[0] for m in matches if len(m) == 1}
            if len(unused) == 1:
                matches[matches.index([])] = list(unused)
        if all(len(m) == 1 for m in matches) and len({m[0] for m in matches}) == width:
            labels[0].update((n.id, i) for i, n in enumerate(scans_left))
            # The optimizer may inline further copies with entirely fresh IUs.
            # Try the first copy's permutation again. Every visit gets its own
            # occurrence number, and the complete signature must still match.
            labels[1].update((n.id, matches[i % width][0]) for i, n in enumerate(scans_right))
    return labels


def match_scan_occurrences(signature_pair) -> ResultSignature | None:
    """Propose a bijection for reordered self-joins, then check both exact signatures."""
    class Symbol(int):
        pass

    keys, indices = [], {}
    # A discarded marker can leave one plan with extra scans. Permute the
    # union of the occurrence names, including the unused ones. Each plan
    # still assigns a different variable to every visit to the same table.
    scans = defaultdict(list)

    def record(key):
        if key not in indices:
            indices[key] = Symbol(len(keys))
            keys.append(key)
            if key[0] == "scan":
                scans[key[1]].append(indices[key])
        return indices[key]

    observations = []
    for result in signature_pair(record, record):
        # Literal limits cannot identify a scan. The final exact comparison
        # still checks them together with every other part of the signature.
        observations.append(
            [("factor", f) for f in result.factors]
            + [("predicate", p) for p in result.predicates]
            + [("scalar error", e) for e in result.scalar_errors]
            + [(("column", i), c) for i, c in enumerate(result.output)]
            + [(("order", i), k[0]) for i, k in enumerate(result.order or ())]
        )
    repeated = [group for group in scans.values() if len(group) > 1]
    # One pass over the interned DAG per distinguished occurrence. Decline
    # expensive searches before building the matrix of candidate pairings.
    if not repeated or len(keys) * sum(map(len, repeated)) > 250_000:
        return None

    # Each bit identifies a scan. Record dependencies in topological order
    # so coloring one occurrence only revisits expressions that depend on it.
    bits = {symbol: 1 << i for i, symbol in enumerate(s for group in repeated for s in group)}
    dependencies = [0] * len(keys)

    def colors(marked=None, neutral=None):
        values = [None] * len(keys) if neutral is None else neutral.copy()

        def substitute(part):
            if isinstance(part, Symbol):
                if neutral is None:
                    dependencies[i] |= dependencies[part]
                return values[part]
            if isinstance(part, tuple):
                return tuple(map(substitute, part))
            if isinstance(part, frozenset):
                return frozenset(map(substitute, part))
            return part

        bit = bits.get(marked, 0)
        for i, key in enumerate(keys):
            if neutral is not None and not dependencies[i] & bit:
                continue
            if key[0] == "scan":
                dependencies[i] = bits.get(i, 0)
                item = ("scan", key[1], i == marked, key[3])
            else:
                item = substitute(key)
                if key[0] == "call" and key[1].kind == "eq":
                    item = (*item[:2], tuple(sorted(item[2])))
                elif key[0] == "not distinct":
                    item = (item[0], *sorted(item[1:]))
            values[i] = hash(item)
        return values

    neutral = colors()
    rename = {}
    for group in repeated:
        profiles = [{}, {}]
        for symbol in group:
            marked = colors(symbol, neutral)
            for side, terms in enumerate(observations):
                profiles[side][symbol] = Counter((role, marked[t]) for role, t in terms if neutral[t] != marked[t])

        def score(left, right):
            common = left & right
            # Output positions and sort keys give stable identities even when
            # the optimizer chooses a different spanning tree of equalities.
            positions = sum(n for (role, _), n in common.items() if isinstance(role, tuple))
            return positions, sum(common.values())

        scores = ((score(l, r), a == b, a, b) for a, l in profiles[0].items() for b, r in profiles[1].items())
        used = set()
        for _, _, a, b in sorted(scores, reverse=True):
            if a not in used and b not in rename:
                rename[b] = a
                used.add(a)
    if all(a == b for a, b in rename.items()):
        return None

    # Hashes only choose a permutation. It cannot identify two independent
    # scan occurrences, and only structural equality can discharge the proof.
    exact = {}

    def intern(key):
        return exact.setdefault(key, len(exact))

    def renamed(key):
        if key[0] == "scan" and indices[key] in rename:
            key = keys[rename[indices[key]]]
        return intern(key)

    left, right = signature_pair(intern, renamed)
    return left if left == right else None
