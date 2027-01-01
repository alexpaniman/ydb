"""Independently chosen inputs for each semantic fault.

A Decimal cell is a scaled coefficient. Binary64 cells carry their exact
bits. The shuffle tests use keys that separate on two DQ HashV2 outputs
or two MODULO_N shards. Task order remains symbolic for storage scans.
"""

from rbo_verifier.decimal import NAN


A = {"ab": 1, "ac": 1}
B = {"ba": 1, "bc": 2}
C = {"ca": 1, "cb": 2}
EMPTY_GROUP = {"t": [], "u": [{"k": 1}]}
DUPLICATES = {"a": [A], "b": [B, B]}
ITEMS = {"items": [{"id": 1, "s": None}, {"id": 4, "s": None}]}
INNER = [{"v": 1}, {"v": 2}]
# HashV2 sends 1 and 2 together. 1 and 3 split.
NULL_GROUP = {"a": [], "b": [{"r": 1, "y": 0}, {"r": 3, "y": 0}]}


INPUTS = {
    "missing-hyperedge": {"a": [A], "b": [B], "c": [dict(C, cb=3)]},
    "null-safe-outer-reorder": {"a": [A], "b": [], "c": [dict(C, cb=None)]},
    "wrong-key-pair": {"a": [A], "b": [B], "c": [C]},
    "outer-on-to-where": {"a": [A], "b": []},
    "anti-negated-filter": {"a": [A], "b": [B]},
    "lost-any": DUPLICATES,
    "semi-duplicates": DUPLICATES,
    "anti-associativity": {"a": [A], "b": [B], "c": [C]},
    "full-using-coalesce": {"a": [], "b": [{"r": 20}]},
    "lost-equal-nulls": {"a": [{"l": None}], "b": [{"r": None}]},
    "keyless-left": {"a": [{"k": 1}], "b": []},
    "narrow-null-key": {"a": [{"x": None}], "b": [{"y": -(2**31) - 1}]},
    "lossy-closure": {"a": [{"ak": 2**53}], "b": [{"bk": {"bits": "4340000000000000"}}],
                      "c": [{"ck": 2**53 + 1}]},
    "silent-first": {"outer_rows": [{"id": 1}], "inner_rows": INNER},
    "empty-consumer": {"outer_rows": [], "inner_rows": INNER},
    "masked-scalar-error": {"inner_rows": INNER},
    "opposite-top": ITEMS,
    "shared-limit": ITEMS,
    "distinct-group-expression": {"t": [{"b": 1, "c": 0}, {"b": 2, "c": -1}], "u": [{"k": 1}, {"k": 2}]},
    "distinct-hidden-key": {"t": [{"k": 0, "b": 1, "c": 0}, {"k": 0, "b": 0, "c": 1}]},
    "rollup-grand-total": {"t": [{"b": 1, "c": 3}, {"b": 2, "c": 3}]},
    "empty-sum": EMPTY_GROUP,
    "empty-count": EMPTY_GROUP,
    "full-null-group": NULL_GROUP,
    "exclusion-null-group": NULL_GROUP,
    "reversed-shuffle": {"a": [{"l": 1, "x": 2}], "b": [{"r": 1, "y": 2}]},
    "storage-shuffle": {"a": [{"l": 2, "x": 1}, {"l": 4, "x": 2}],
                        "b": [{"r": 2, "y": 1}, {"r": 4, "y": 2}]},
    "different-scales": {"decimal_left": [{"l": 1}], "decimal_right": [{"r": 10}]},
    "nan-packed": {"decimal_left": [{"l": NAN}], "decimal_right": [{"r": NAN}]},
    "late-key-cast": {"ints": [{"id": 1}], "decimals": [{"k": 100}]},
    "column-limit-width": {"items": [{"id": 0}, {"id": 1}]},
    "map-join-inheritance": {"a": [{"ak": 1, "other": 2}], "b": [{"bk": 1}], "c": [{"ck": 1}]},
    "wrong-inherited-key": {"a": [{"ak": 1, "other": 3}], "b": [{"bk": 1}], "c": [{"ck": 3}]},
    "split-window": {"sales": [{"item": 1, "class": None, "amount": 1}, {"item": 2, "class": None, "amount": 2}]},
    "local-rank": {"scores": [{"id": 1, "score": 1}, {"id": 2, "score": 2}]},
    "exclusive-point": {"t": [{"k": 1}]},
    "nan-range": {"t": [{"k": NAN}]},
    "nan-presence": {"t": [{"k": NAN}]},
    "nan-decorrelation": {"t": [{"k": NAN}], "u": [{"v": NAN}]},
    "unique-prefix": {"a": [{"l": 1}], "b": [{"r": 1, "other": 1}, {"r": 1, "other": 2}]},
    "unique-after-extension": {"a": [], "b": [{"r": 1, "other": 1}, {"r": 2, "other": 2}]},
    "union-by-name": {"b": [{"r": 1, "other": 2}]},
    "leaking-negation": {"a": [{"x": 1}], "b": []},
    "sort-ordinal": {"t": [{"x": 1, "y": 2}, {"x": 2, "y": 1}]},
}
