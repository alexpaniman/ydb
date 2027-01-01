"""Finite exact quotient of YDB's byte-lexicographic string order.

YDB orders both ``String`` and ``Utf8`` values by unsigned bytes, without
normalization or collation.  The verifier only observes strings through
equality and order.  Given the fixed literal values and an upper bound ``M``
on nonliteral terms, this module builds a finite set of ordered concrete
representatives that preserves every such observation.

There are ``M`` representatives in every infinite open interval between
literals.  A byte-lexicographic interval is finite only below ``NUL**k`` or
between ``a`` and ``a + NUL**k``; those intervals contain only the intervening
prefixes, so they contribute ``min(M, interval size)`` representatives.

For any assignment to at most ``M`` nonliteral terms, sort the distinct values
inside each literal interval and map them to that interval's representatives.
This fixes literals and preserves all equalities and comparisons.  Conversely,
every rank denotes its listed concrete value.  Thus the quotient is exact for
the verifier's string operations, not merely an over-approximation.

Literals enter as Python strings and are encoded strictly as UTF-8.  Appending
NUL bytes to a complete UTF-8 value remains valid UTF-8, so witnesses from this
universe are directly replayable even though arbitrary YDB ``String`` source
values may contain non-UTF-8 bytes.

The caller must include every simultaneously observable nonliteral string term
in ``M``. Keep only one prefix and starting rank per run of consecutive
NUL extensions. Bound literals and nonliteral terms separately, and check
the total encoded bytes and longest value of the *entire* expansion before
use. Witness inspection and replay share the per-value byte budget.
"""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass, field


_NUL = b"\x00"
# Limit each set of roots and any dense export, independently of the
# number of virtual ranks between literals.
MAX_REPRESENTATIVES = 65_536
MAX_REPRESENTATIVE_BYTES = 64 * 1024 * 1024
MAX_STRING_BYTES = 1_000_000


@dataclass(frozen=True, slots=True, init=False, eq=False)
class StringOrderUniverse(Mapping[int, str]):
    """Immutable zero-based ranks with O(log(literals)) point lookups."""

    _prefixes: tuple[bytes, ...] = field(repr=False)
    _starts: tuple[int, ...] = field(repr=False)
    _size: int

    def __init__(
        self,
        literals: Iterable[str],
        max_nonliteral_terms: int,
    ) -> None:
        if type(max_nonliteral_terms) is not int or max_nonliteral_terms < 0:
            raise ValueError("max_nonliteral_terms must be a nonnegative integer")
        if isinstance(literals, (str, bytes)):
            raise ValueError("literals must be an iterable of strings")

        try:
            literal_set: set[bytes] = set()
            literal_bytes = 0
            for value in literals:
                encoded = _encode(value)
                if encoded not in literal_set:
                    literal_set.add(encoded)
                    literal_bytes += len(encoded)
                    _check_rank_count(len(literal_set))
                    _check_bytes(literal_bytes, len(encoded))
        except TypeError as error:
            raise ValueError("literals must be an iterable of strings") from error

        _check_rank_count(max_nonliteral_terms)
        prefixes = []
        starts = []
        size = encoded_bytes = 0
        for prefix, count in _runs(tuple(sorted(literal_set)), max_nonliteral_terms):
            # The run is prefix, prefix + NUL, ..., prefix + NUL**(count-1).
            encoded_bytes += count * len(prefix) + count * (count - 1) // 2
            _check_bytes(encoded_bytes, len(prefix) + count - 1)
            starts.append(size)
            prefixes.append(prefix)
            size += count
        object.__setattr__(self, "_prefixes", tuple(prefixes))
        object.__setattr__(self, "_starts", tuple(starts))
        object.__setattr__(self, "_size", size)

    def __len__(self) -> int:
        return self._size

    def __iter__(self) -> Iterator[int]:
        return iter(range(self._size))

    def __getitem__(self, rank: int) -> str:
        if type(rank) is not int or not 0 <= rank < self._size:
            raise KeyError(rank)
        run = bisect_right(self._starts, rank) - 1
        return self._prefixes[run].decode("utf-8") + "\0" * (rank - self._starts[run])

    def rank(self, value: str) -> int:
        """Invert the NUL run immediately preceding or starting at value."""
        encoded = _encode(value)
        run = bisect_right(self._prefixes, encoded) - 1
        if run >= 0:
            prefix = self._prefixes[run]
            offset = len(encoded) - len(prefix)
            rank = self._starts[run] + offset
            end = self._starts[run + 1] if run + 1 < len(self._starts) else self._size
            if (0 <= offset and rank < end and encoded.startswith(prefix)
                    and not encoded[len(prefix):].strip(_NUL)):
                return rank
        raise ValueError("string is not represented by this universe")

    def representative(self, rank: int) -> str:
        try:
            return self[rank]
        except KeyError as error:
            raise ValueError("string rank is outside the representative universe") from error

    @property
    def representatives(self) -> tuple[str, ...]:
        """Dense inspection view, subject to the original allocation budget."""
        _check_rank_count(len(self))
        return tuple(self.values())

    @property
    def encoded_representatives(self) -> tuple[bytes, ...]:
        return tuple(value.encode("utf-8") for value in self.representatives)


def _encode(value: str) -> bytes:
    if type(value) is not str:
        raise ValueError("string literal must be a Python string")
    try:
        return value.encode("utf-8")
    except UnicodeEncodeError as error:
        raise ValueError("string literal is not valid Unicode/UTF-8") from error


def _runs(literals: tuple[bytes, ...], limit: int) -> Iterator[tuple[bytes, int]]:
    if not literals:
        if limit:
            yield b"", limit
        return
    below, first_length = _below_shape(literals[0], limit)
    if below:
        yield _NUL * first_length, below
    for lower, upper in zip(literals, literals[1:]):
        yield lower, 1 + _between_count(lower, upper, limit)
    yield literals[-1], 1 + limit


def _check_rank_count(count: int) -> None:
    if count > MAX_REPRESENTATIVES:
        raise ValueError(
            "string representative universe requires "
            f"{count} ranks; limit is {MAX_REPRESENTATIVES}"
        )


def _check_bytes(encoded_bytes: int, longest_value: int) -> None:
    if encoded_bytes > MAX_REPRESENTATIVE_BYTES:
        raise ValueError(
            "string representative universe requires "
            f"{encoded_bytes} encoded bytes; limit is {MAX_REPRESENTATIVE_BYTES}"
        )
    if longest_value > MAX_STRING_BYTES:
        raise ValueError(
            "string representative universe requires a value of "
            f"{longest_value} encoded bytes; limit is {MAX_STRING_BYTES}"
        )


def _below_shape(upper: bytes, limit: int) -> tuple[int, int]:
    leading_nuls = len(upper) - len(upper.lstrip(_NUL))
    if leading_nuls == len(upper):
        return min(limit, len(upper)), 0
    return limit, leading_nuls + 1


def _between_count(lower: bytes, upper: bytes, limit: int) -> int:
    suffix = upper[len(lower) :] if upper.startswith(lower) else b""
    if suffix and not suffix.strip(_NUL):
        return min(limit, len(suffix) - 1)
    return limit
