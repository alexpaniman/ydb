"""Reference bag-join kernel, independent of plans and compact encodings.

Inputs are presence guards and SQL-TRUE pair conditions (keys AND residual).
An emission names the input occurrences whose payloads it retains. Missing
sides are NULL-extended only when present in the validated output schema.
This kernel neither allocates choices nor interprets provenance certificates.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from types import MappingProxyType

from . import smt


class Retain(Enum):
    """When to emit a single occurrence independently of matching pairs."""

    MATCHED = "matched"
    UNMATCHED = "unmatched"


class Payload(Enum):
    """What a side contributes to a result, independent of input nullability."""

    PRESENT = "original columns"
    NULL_EXTENDED = "nullable columns"
    ABSENT = "no columns"


@dataclass(frozen=True, slots=True)
class Shape:
    """Matching pairs and the rule for additional rows from each side."""

    pairs: bool
    left: Retain | None = None
    right: Retain | None = None

    def __post_init__(self):
        sides = (self.left, self.right)
        if type(self.pairs) is not bool or any(s is not None and not isinstance(s, Retain) for s in sides):
            raise ValueError("invalid join emission rule")
        if not self.pairs and sides == (None, None):
            raise ValueError("a join must have an emission rule")
        if Retain.MATCHED in sides and (self.pairs or None not in sides):
            raise ValueError("a semi join can emit only its matched side")

    @property
    def payloads(self) -> tuple[Payload, Payload]:
        """An unmatched outer row introduces NULLs on the opposite side."""
        def payload(side: Retain | None, opposite: Retain | None) -> Payload:
            if not self.pairs and side is None:
                return Payload.ABSENT
            return Payload.NULL_EXTENDED if opposite is not None else Payload.PRESENT

        return payload(self.left, self.right), payload(self.right, self.left)

    def candidate_count(self, left: int, right: int) -> int:
        """Allocated slots, including mutually exclusive guards."""
        return (
            int(self.pairs) * left * right
            + int(self.left is not None) * left
            + int(self.right is not None) * right
        )

    def max_rows(self, left: int | None, right: int | None) -> int | None:
        """Tight bound on live rows without key facts. None means unknown."""
        def alone(rule: Retain | None, count: int | None, other: int | None) -> int | None:
            if rule is None or (rule is Retain.MATCHED and other == 0):
                return 0
            return count

        left_alone = alone(self.left, left, right)
        right_alone = alone(self.right, right, left)
        if left_alone is None or right_alone is None:
            return None
        if not self.pairs:
            return left_alone + right_alone
        if left is None or right is None:
            return None
        # With x, y >= 1 matched occurrences there are at most x*y pairs.
        # Increasing x or y by one adds at least one potential pair and
        # loses at most one padded row. Also allow no matches at all.
        return max(left * right, left_alone + right_alone)


SHAPES = MappingProxyType({
    "cross": Shape(True),
    "inner": Shape(True),
    "left": Shape(True, Retain.UNMATCHED),
    "right": Shape(True, right=Retain.UNMATCHED),
    "full": Shape(True, Retain.UNMATCHED, Retain.UNMATCHED),
    "left_semi": Shape(False, Retain.MATCHED),
    "right_semi": Shape(False, right=Retain.MATCHED),
    "left_anti": Shape(False, Retain.UNMATCHED),
    "right_anti": Shape(False, right=Retain.UNMATCHED),
    "exclusion": Shape(False, Retain.UNMATCHED, Retain.UNMATCHED),
})


def shape(kind: str) -> Shape:
    try:
        return SHAPES[kind]
    except KeyError as error:
        raise ValueError(f"unknown join kind {kind!r}") from error


@dataclass(frozen=True, slots=True)
class Emission:
    present: smt.Term
    left: int | None
    right: int | None


def match_presence(left: smt.Term, right: smt.Term, condition: smt.Term) -> smt.Term:
    """Conjoin a pair's guards, giving equalities of SMT symbols a common form.

    A connected set of equalities is equivalent to equating each member
    to its least symbol. This lets two long reductions share identical row
    tests even if they used different spanning trees. Only descend through
    AND. A null-safe disjunction, a conversion and a negated test are opaque.
    """
    guard = smt.and_(left, right, condition)
    if guard.operation != "and" or condition == smt.TRUE:
        return guard

    parent = {}
    rest = []
    seen = set()

    def root(symbol):
        while symbol in parent:
            symbol = parent[symbol]
        return symbol

    pending = [guard]
    while pending:
        term = pending.pop()
        if id(term) in seen:
            continue
        seen.add(id(term))
        if len(seen) + len(pending) > 96:
            return guard
        if term.operation == "and":
            pending.extend(reversed(term.arguments))
        elif term.operation == "=" and all(arg.operation == "symbol" for arg in term.arguments):
            a, b = map(root, term.arguments)
            if a != b:
                if a.atom > b.atom:
                    a, b = b, a
                parent[b] = a
        else:
            rest.append(term)

    if len(parent) < 2:
        return guard
    members = sorted(parent, key=lambda x: x.atom)
    return smt.and_(*rest, *(smt.eq(root(x), x) for x in members))


def any_match(selectors: tuple[smt.Term, ...]) -> smt.Term:
    """Keep conjuncts common to every possible match visible to the next join.

    Factor only identical terms. If a disjunct lacks a conjunct, it
    cannot leave the disjunction. Fall back to OR on wide guards.
    """
    if (len(selectors) < 2 or any(t.operation != "and" for t in selectors)
            or sum(len(t.arguments) for t in selectors) > 256):
        return smt.or_(*selectors)
    first, *others = selectors
    common = set(first.arguments).intersection(*(t.arguments for t in others))
    if not common:
        return smt.or_(*selectors)
    shared = (c for c in first.arguments if c in common)
    alternatives = (smt.and_(*(c for c in t.arguments if c not in common)) for t in selectors)
    return smt.and_(*shared, smt.or_(*alternatives))


def reference_rows(
    layout: Shape,
    left: tuple[smt.Term, ...],
    right: tuple[smt.Term, ...],
    conditions: tuple[tuple[smt.Term, ...], ...],
) -> tuple[Emission, ...]:
    """Emit matching pairs, then left-only rows, then right-only rows.

    M(i,j) = present(Li) AND present(Rj) AND SQL_TRUE(condition(i,j)).
    Semi retains a row iff some M holds; anti/outer iff no M holds.
    Candidate slots, including false-guarded slots, retain bag multiplicity.
    """

    if len(conditions) != len(left) or any(len(row) != len(right) for row in conditions):
        raise ValueError("join conditions do not align with input rows")
    matches = tuple(
        tuple(match_presence(lp, rp, conditions[i][j]) for j, rp in enumerate(right))
        for i, lp in enumerate(left)
    )
    rows = (
        [Emission(matches[i][j], i, j)
         for i in range(len(left)) for j in range(len(right))]
        if layout.pairs else []
    )
    for is_left, mode, presence in ((True, layout.left, left), (False, layout.right, right)):
        if mode is None:
            continue
        for index, present in enumerate(presence):
            side_matches = matches[index] if is_left else tuple(row[index] for row in matches)
            matched = smt.or_(*side_matches)
            retained = matched if mode is Retain.MATCHED else smt.not_(matched)
            rows.append(
                Emission(
                    smt.and_(present, retained),
                    index if is_left else None,
                    None if is_left else index,
                )
            )
    return tuple(rows)
