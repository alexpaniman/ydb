"""Concrete comparisons of MODULO_N and ColumnShardHashV1 for witness replay.

Use two active shards assigned to distinct reader tasks. The storage and
exchange functions are local to the same scan, with their task numbering
left free *independently*. No equation here is used to prove a rewrite.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from itertools import chain, islice, product
from typing import Iterable

from . import smt
from .types import integer_bounds, integer_width


@dataclass(frozen=True, slots=True)
class Routes:
    slots: tuple[str, ...]
    storage: smt.Function
    exchange: smt.Function


_MASK = (1 << 64) - 1
_P1, _P2, _P3 = 11400714785074694791, 14029467366897019727, 1609587929392839161
_P4, _P5 = 9650029242287828579, 2870177450012600261


def _rotate(x: int, n: int) -> int:
    x &= _MASK
    return ((x << n) & _MASK) | (x >> (64 - n))


def _short_xxh64(data: bytes) -> int:
    """NArrow::NHash::TXX64 with seed zero, below its first 32-byte stripe."""
    if len(data) >= 32:
        raise ValueError("column-shard replay supports keys shorter than 32 bytes")
    h = _P5 + len(data)
    while len(data) >= 8:
        lane = _rotate(int.from_bytes(data[:8], "little") * _P2, 31) * _P1
        h = (_rotate(h ^ lane, 27) * _P1 + _P4) & _MASK
        data = data[8:]
    if len(data) >= 4:
        h = (_rotate(h ^ (int.from_bytes(data[:4], "little") * _P1), 23) * _P2 + _P3) & _MASK
        data = data[4:]
    for byte in data:
        h = _rotate(h ^ (byte * _P5), 11) * _P1 & _MASK
    h ^= h >> 33
    h = h * _P2 & _MASK
    h ^= h >> 29
    h = h * _P3 & _MASK
    return h ^ (h >> 32)


def shards(slots: tuple[str, ...], values: tuple[int, ...]) -> tuple[int, int]:
    """THashShardingModuloN and TColumnShardHashV1 on present integer keys."""
    data = bytearray()
    for slot, raw in zip(slots, values, strict=True):
        width = integer_width(slot)
        if width is None:
            raise ValueError(f"unmodeled column-shard slot {slot!r}")
        data.extend(raw.to_bytes(width // 8, "little", signed=integer_bounds(slot)[0] < 0))
    h = _short_xxh64(bytes(data))
    return h % 2, min(h // (_MASK // 2), 1)


def split_sample(slots: tuple[str, ...]) -> tuple[int, int] | None:
    """Two storage shards feed a single exchange bucket regardless of task IDs."""
    if not _supported(slots):
        return None
    seen = {}
    for value in range(1, 17):
        source, target = shards(slots, (value,) * len(slots))
        if (1 - source, target) in seen:
            return seen[1 - source, target], value
        seen.setdefault((source, target), value)
    return None


def _supported(slots: tuple[str, ...]) -> bool:
    widths = tuple(integer_width(slot) for slot in slots)
    return bool(widths) and all(widths) and sum(widths) < 256


def replay_facts(routes: tuple[Routes, ...], samples: Iterable[tuple[str, bool | int | None]]) -> smt.Term:
    """Relate calls only within each function, up to independent permutations.

    If the fixed input can still agree under *any* of those permutations,
    this check cannot confirm a routing-dependent witness.
    """
    codes = defaultdict(dict)
    for dtype, raw in samples:
        if type(raw) is int and integer_width(dtype) and len(codes[dtype]) < 64:
            lo, hi = integer_bounds(dtype)
            if lo <= raw < hi:
                codes[dtype][raw] = smt.int_value(raw)
    facts = []
    for route in routes:
        slots = route.slots
        if not _supported(slots) or not all(codes[slot] for slot in slots):
            continue
        # Try repeated-value vectors first. Cross products can exhaust
        # the replay budget before changing even the first component.
        candidates = tuple(codes[slot] for slot in slots)
        vectors = chain(zip(*candidates), product(*candidates))
        reference = None
        for vector in islice(vectors, 64):
            args = tuple(term for slot, raw in zip(slots, vector) for term in (smt.FALSE, codes[slot][raw]))
            buckets = shards(slots, vector)
            calls = (route.storage(*args), route.exchange(*args))
            if reference is None:
                reference = buckets, calls
                continue
            for bucket, call, first, anchor in zip(buckets, calls, *reference):
                same = smt.eq(call, anchor)
                facts.append(same if bucket == first else smt.not_(same))
            if len(facts) >= 256:
                return smt.and_(*facts)
    return smt.and_(*facts)
