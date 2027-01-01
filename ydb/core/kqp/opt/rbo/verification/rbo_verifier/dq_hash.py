"""Two-output DQ HashV2 on concrete numeric keys.

Only witness replay supplies these equations. Proofs quantify over the
original symbolic routes, including collisions, for all key tuples.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from enum import Enum, unique
from itertools import islice, product
from typing import Iterable, TypeAlias

from . import column_shard, floating, smt
from .types import FLOAT_TYPES, TEMPORAL_LAYOUTS, shuffle_payload_type


@unique
class RoutingEvidence(Enum):
    SYMBOLIC = "symbolic_tasks"
    INDEPENDENT = "routing_independent"
    HASH_V2 = "dq_hash_v2_two_tasks"
    COLUMN_SHARD = "column_shard_two_tasks"


# Only the shared DQ functions belong here. Storage routes are private
# to one scan and have a separate contract for replay.
Functions: TypeAlias = tuple[tuple[tuple[str, ...], smt.Function], ...]
Payload: TypeAlias = bool | int | None
_NUMERIC = frozenset({"integer", "Decimal", "Bool", *FLOAT_TYPES, *TEMPORAL_LAYOUTS})
_MASK = (1 << 64) - 1


@dataclass(frozen=True, slots=True)
class Routes:
    """Only registered function calls are eligible for ground replay."""
    hash_v2: Functions = ()
    shards: tuple[column_shard.Routes, ...] = ()

    def supports(self, kind: RoutingEvidence) -> bool:
        if kind is RoutingEvidence.HASH_V2:
            return bool(self.hash_v2)
        if kind is RoutingEvidence.COLUMN_SHARD:
            return bool(self.shards)
        return kind in (RoutingEvidence.SYMBOLIC, RoutingEvidence.INDEPENDENT)


def _mix(x: int) -> int:
    """util/digest/numeric.h, IntHashImpl(ui64), with wrapping additions."""
    x = (x + ~(x << 32)) & _MASK
    x ^= x >> 22
    x = (x + ~(x << 13)) & _MASK
    x ^= x >> 8
    x = (x + (x << 3)) & _MASK
    x ^= x >> 15
    x = (x + ~(x << 27)) & _MASK
    return x ^ (x >> 31)


def _value_hash(slot: str, raw: Payload) -> int:
    """NUdf::GetValueHash on the little-endian 64-bit libc++ target."""
    # A missing text key never calls the byte-string hasher.
    if raw is None and slot == "String/Utf8":
        return 0
    if slot not in _NUMERIC:
        raise ValueError(f"unmodeled HashV2 slot {slot!r}")
    if raw is None:
        return 0
    if slot == "Decimal":
        # NDecimal::MakePair splits the stored signed coefficient in
        # memory order. Its scale never enters the hash function.
        return _mix(raw & _MASK) ^ ((raw >> 64) & _MASK)
    if slot in FLOAT_TYPES:
        encoding = floating.Binary32 if slot == "Float" else floating.Binary64
        magnitude = raw & (encoding.sign - 1)
        if magnitude > encoding.infinity:
            return _MASK
        return raw if magnitude else 0
    return raw & _MASK


def task(slots: tuple[str, ...], values: tuple[Payload, ...]) -> bool:
    """THashV2 and TBlockHashV2 combine keys in order and spread once."""
    h = 0
    for slot, raw in zip(slots, values, strict=True):
        h = _mix(h) ^ _value_hash(slot, raw)
    return bool(((h * 11400714819323198485) >> 64) & 1)


def arguments(function: str, slot: str, missing: smt.Term, payload: smt.Term) -> tuple[smt.Term, smt.Term]:
    """Symbolic router and replay must address the same null and key classes."""
    if function == "HashV2" and slot in FLOAT_TYPES:
        payload = floating.hash_key(floating.operand(slot, payload))
    default = smt.FALSE if payload.sort == smt.BOOL else smt.ZERO
    return missing, smt.ite(missing, default, payload)


def replay_facts(functions: Functions, samples: Iterable[tuple[str, Payload]]) -> smt.Term:
    """Instantiate a bounded set of true calls. All other calls stay free.

    Samples determine which inputs to try, never the answers. In
    particular the model's task selection is never read back here.
    """
    codes = defaultdict(dict)
    for dtype, raw in samples:
        slot = shuffle_payload_type("HashV2", dtype)
        if slot in _NUMERIC or (slot == "String/Utf8" and raw is None):
            if len(codes[slot]) < 64 and raw not in codes[slot]:
                value = smt.bool_value(bool(raw)) if slot == "Bool" else smt.int_value(0 if raw is None else raw)
                codes[slot][raw] = arguments("HashV2", slot, smt.bool_value(raw is None), value)
    facts = []
    for slots, function in functions:
        if len(slots) > 8 or not all(codes[slot] for slot in slots):
            continue
        vectors = product(*(codes[slot] for slot in slots))
        for vector in islice(vectors, min(64, 256 - len(facts))):
            args = (term for slot, raw in zip(slots, vector) for term in codes[slot][raw])
            facts.append(smt.eq(function(*args), smt.bool_value(task(slots, vector))))
        if len(facts) == 256:
            break
    return smt.and_(*facts)
