"""An independently repeatable keyed reduction defines a set of selected keys.

For an existing group row, its HAVING test succeeds exactly when its key
is in that set. A join can impose this condition twice, even if a second
grouping intervenes. Keep the tests explicit until equal arguments are
established within a single conjunctive scope.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Mapping

from .predicate_facts import PredicateFacts


@dataclass(frozen=True, slots=True)
class _Membership:
    selection: int
    key: tuple[int, ...]

    def rename(self, fields: Mapping[int, int]) -> _Membership:
        return _Membership(self.selection, tuple(fields.get(v, v) for v in self.key))


class SelectedGroups:
    """Local metadata for one signature. Only term identities are shared."""

    def __init__(self, intern: Callable, conditions: PredicateFacts):
        self._intern = intern
        self._conditions = conditions
        self._tests: dict[int, _Membership] = {}

    def _record(self, test: _Membership) -> int:
        term = self._intern(("member of selected groups", test))
        self._tests[term] = test
        return term

    def membership(self, selected, columns, keys) -> int:
        # The closed set describes the complete filtered producer. Its
        # key-column order also fixes the arguments of every later call.
        selection = self._intern(("selected group keys", selected.bag(), tuple(selected.columns[k] for k in keys)))
        return self._record(_Membership(selection, tuple(columns[k] for k in keys)))

    def normalize(self, predicates: frozenset[int]) -> frozenset[int]:
        tests = predicates & self._tests.keys()
        if not tests:
            return predicates
        leaders = self._conditions.representatives(predicates)
        # Keep the equalities. They make this substitution valid even
        # for nullable keys on precisely these surviving rows.
        return (predicates - tests) | frozenset(self._record(self._tests[t].rename(leaders)) for t in tests)

    def separate(self, domain, keys):
        """A predicate depending on all or part of the grouping key is constant per group."""
        factors, predicates = domain
        tests = predicates & self._tests.keys()
        if not tests or not keys:
            return domain, ()
        leaders = self._conditions.representatives(predicates)
        available = {leaders.get(k, k): k for k in sorted(keys)}
        moved = {}
        for term in tests:
            test = self._tests[term].rename(leaders)
            if all(v in available for v in test.key):
                moved[term] = test.rename(available)
        return (factors, predicates.difference(moved)), tuple(moved.values())

    def project(self, tests, aliases: Mapping[int, int]) -> frozenset[int]:
        # Every argument must now belong to the result of the grouping.
        return frozenset(self._record(_Membership(t.selection, tuple(aliases[v] for v in t.key))) for t in tests)
