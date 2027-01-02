"""Literal byte predicates for the abstract string order.

A suggestion only registers another concrete atom. The independent
predicate evaluator always computes the truth value from the actual
pair of byte strings. Every other function value remains free.
"""

from heapq import nsmallest
from itertools import combinations, islice

from . import regexp, smt
from .types import is_ascii_needle


_BYTES = {"StartsWith": bytes.startswith, "EndsWith": bytes.endswith, "StringContains": bytes.__contains__}
_FOLDED = {"StartsWithIgnoreCase": bytes.startswith, "EndsWithIgnoreCase": bytes.endswith,
           "StringContainsIgnoreCase": bytes.__contains__, "EqualsIgnoreCase": bytes.__eq__}
_LIKE = ("Like", "ILike")
_MAX_CALLS = 16
_MAX_CHARS = 1024
_MAX_SAMPLES = 32


def sample_atoms(script, *, arguments=()):
    """Prefer actual predicate arguments over shorter, unrelated literals."""
    return nsmallest(_MAX_SAMPLES, script.literal_atoms(),
                     key=lambda pair: (pair[1] not in arguments, len(pair[0])))


def _pattern(name, needle):
    if name in regexp.OPERATIONS:
        return regexp.parse(needle)
    if name in _LIKE:
        return regexp.parse_like(needle.lower() if name == "ILike" else needle)
    return None


def _matches(name, text, needle, pattern):
    data = text.encode("utf-8")
    if name in _BYTES:
        return _BYTES[name](data, needle.encode("utf-8"))
    if name in _FOLDED:
        if is_ascii_needle(needle):
            return _FOLDED[name](data.lower(), needle.encode("ascii").lower())
        return None
    if pattern is None:
        return None
    if name in _LIKE:
        # The checked translation of LIKE only covers this alphabet.
        if not text.isascii() or not text.isprintable():
            return None
        return pattern.matches(data.lower() if name == "ILike" else data, full=True)
    return pattern.matches(data, full=name == "Re2.Match")


def _examples(calls):
    """Combine needles on the same operand, including across predicate kinds."""
    yield ""
    pieces = {}
    anchors = {name for name, _ in calls if name in _BYTES or name in _FOLDED}
    for name, needle in calls:
        pattern = _pattern(name, needle)
        sample = pattern.example() if pattern is not None else needle
        if not sample:
            continue
        pieces[sample] = None
        if name in regexp.OPERATIONS:
            yield sample + "\n"
            yield "\n" + sample
        elif name == "ILike":
            yield sample.swapcase()
        elif name in anchors and len(anchors) > 1:
            marker = next(c for c in "xyz" if c not in (sample[0] + sample[-1]).lower())
            yield marker + sample
            yield sample + marker
        elif name in anchors and name != "EqualsIgnoreCase":
            # MIN and MAX need two distinct matching inputs even with a
            # single needle. Keep the constrained end of the string intact.
            yield "x" + sample if name.startswith("EndsWith") else sample + "x"
        yield sample
    if len(pieces) > 2:
        yield "".join(pieces)
    for left, right in combinations(pieces, 2):
        yield left + right
        yield right + left


class Predicates:
    def __init__(self):
        self._calls = {}
        self._groups = {}
        self._dynamic = {}

    @property
    def sources(self) -> frozenset[smt.Term]:
        """Candidates for concrete replay. These are never domain restrictions."""
        return frozenset(self._groups)

    def record(self, name, source, needle):
        """Only expression occurrences matter, irrespective of how many rows use them."""
        if name not in _BYTES and name not in _FOLDED and name not in _LIKE and name not in regexp.OPERATIONS:
            return
        if not isinstance(needle, str):
            if name in _BYTES:
                self._dynamic[name] = None
            return
        key = (name, needle)
        if len(needle) > _MAX_CHARS or len(self._calls) >= _MAX_CALLS and key not in self._calls:
            return
        self._calls[key] = None
        if len(self._groups) < _MAX_CALLS or source in self._groups:
            self._groups.setdefault(source, {})[key] = None

    def constrain(self, script, functions):
        if not self._calls and not self._dynamic:
            return
        # The grouping is a search heuristic. No function is constrained
        # by a variable, its observed value, or the act of generating a sample.
        examples = {}
        for calls in self._groups.values():
            for sample in _examples(calls):
                if len(sample) <= _MAX_CHARS and len(examples) < _MAX_SAMPLES:
                    examples[sample] = script.string_atom(sample)
        atoms = {s: t for s, t in sample_atoms(script, arguments=self._groups) if len(s) <= _MAX_CHARS}
        pairs = self._calls.copy()
        for name in self._dynamic:
            for needle in islice(atoms, _MAX_CALLS):
                pairs[name, needle] = None

        remaining = 1_000_000
        for name, needle in pairs:
            fn = functions[name]
            pattern = _pattern(name, needle)
            right = script.string_atom(needle)
            for text, left in atoms.items():
                if pattern is not None:
                    remaining -= (1 + len(text.encode("utf-8"))) * (1 + len(pattern.atoms))
                    if remaining < 0:
                        break
                if (result := _matches(name, text, needle, pattern)) is not None:
                    script.assert_global(smt.eq(fn(left, right), smt.bool_value(result)))
