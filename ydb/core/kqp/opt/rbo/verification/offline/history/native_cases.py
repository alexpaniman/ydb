"""Named native experiments, expected outcomes and independently chosen databases."""

from dataclasses import dataclass
from functools import partial
from typing import Callable

from native_adapter.archive import require
from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.decimal import NAN

from . import native_edits as edits


STAGES = {"logical": "Inline duplicated definitions", "cbo": "Invoke CBO", "final": "Final"}
ALL = tuple(STAGES)
LOGICAL = ("logical", "cbo")
FINAL = ("final",)


@dataclass(frozen=True)
class Experiment:
    name: str
    query: str
    stages: tuple[str, ...]
    change: str
    edit: Callable[[dict], str] | None = None
    expected: str = "DETECTED"
    error_side: str | None = None
    rows: int = 2


# Stages of a single query exercise different adapter paths. Count them
# as independent checks, never as independent optimizer bugs.
EXPERIMENTS = (
    Experiment("pull-up-map", "PullMap-01", ("cbo",), "compute the left value after FULL JOIN padding",
               edits.pull_up_map, rows=1),
    Experiment("lost-residual", "Residual-01", ("cbo",), "drop a residual equality above a reordered LEFT join",
               edits.lose_residual, rows=1),
    Experiment("drop-xz", "Hyperedge-01", ALL, "omit x.c = z.id",
               partial(edits.omit_equality, above_left=False), rows=1),
    Experiment("drop-yz", "Hyperedge-01", ALL, "omit y.c = z.b",
               partial(edits.omit_equality, above_left=True), rows=1),
    Experiment("null-rejecting", "OuterNull-01", ALL, "reduce LEFT to INNER below null-safe equality",
               edits.null_rejecting, rows=1),
    Experiment("wrong-pair", "Pair-01", ALL, "transpose two equality arguments on one side", edits.wrong_pair, rows=1),
    Experiment("opposite-top", "Opposite-01", LOGICAL, "use descending Top in both arms", edits.both_descending),
    Experiment("distinct-group-expression", "Distinct-01", LOGICAL, "skip key-only grouping", edits.bypass_distinct),
    Experiment("existence", "Semi-01", ALL, "reverse existence test", edits.anti_instead_of_semi, rows=1),
    Experiment("full-null-group", "FullGroup-01", FINAL, "remove the grouping exchange", edits.skip_regroup),
    Experiment("reversed-shuffle", "Shuffle-01", FINAL, "reverse one shuffle's keys", edits.reverse_shuffle, rows=1),
    Experiment("lookup-hash", "LookupHash-01", FINAL, "forget the probe's storage hash after a lookup",
               edits.lose_lookup_hash),
    Experiment("lookup-chain", "LookupHash-02", FINAL, "forget the probe's storage hash after two lookups",
               edits.lose_lookup_hash),
    Experiment("late-key-cast", "LateCast-01", FINAL, "move the generated cast after the shuffle", edits.late_cast, rows=1),
    Experiment("late-explicit-cast", "LateCast-02", FINAL, "move the SQL cast after the shuffle", edits.late_cast, rows=1),
    Experiment("different-scales", "Scale-01", FINAL, "shuffle Decimal keys before rescaling", edits.late_cast, rows=1),
    Experiment("left-residual", "LeftFilter-01", ALL, "omit the range predicate on a LEFT join",
               partial(edits.change_join_filter, kind="Left"), rows=1),
    Experiment("semi-residual", "ExistsFilter-01", ALL, "omit the range predicate on a semi join",
               partial(edits.change_join_filter, kind="LeftSemi"), rows=1),
    Experiment("anti-negated-filter", "ExistsFilter-02", ALL, "negate the range predicate inside an anti join",
               partial(edits.change_join_filter, kind="LeftOnly"), rows=1),
    Experiment("grouped-equality", "GroupedKey-01", ALL, "omit equality on the grouped input above LEFT",
               edits.lose_grouped_equality, rows=1),
    Experiment("lossy-closure", "FloatClosure-01", ALL, "infer exact equality through two Double comparisons",
               edits.assume_lossless_conversion, rows=1),
    Experiment("implicit-closure", "FloatClosure-02", ("cbo", "final"),
               "add a transitive integer key across two implicit Double comparisons",
               edits.infer_integer_equality),
    Experiment("full-using-coalesce", "Coalesced-01", ("logical",), "use only the left copy of the merged key",
               edits.lose_coalesced_key, rows=1),

    # The following are comparisons with no injected changes.
    Experiment("empty-consumer", "Scalar-01", FINAL, "scalar over an empty input", error_side="after"),
    Experiment("rollup-grand-total", "Rollup-01", FINAL, "DISTINCT in the total arm"),
    Experiment("nan-packed", "DecimalNan-01", FINAL, "Decimal NaN in a semi join", rows=1),
    Experiment("empty-sum", "EmptySum-01", FINAL, "default on a missing group", rows=1),
    Experiment("column-limit-width", "Width-01", FINAL, "storage limit 2^32 + 1", expected="EQUIVALENT"),
    Experiment("required-right-output", "Required-01", FINAL, "nullability of right key", expected="SCHEMA_MISMATCH"),
    Experiment("zero-low-word", "Width-02", FINAL, "storage limit 2^32", expected="EQUIVALENT"),
    Experiment("two-low-word", "Width-03", FINAL, "storage limit 2^32 + 2", expected="EQUIVALENT"),
    Experiment("storage-shuffle", "Sharding-01", FINAL, "MODULO_N without a second shuffle"),
    Experiment("two-shuffles", "Sharding-02", FINAL, "both shuffles on MODULO_N", expected="EQUIVALENT"),
    Experiment("uniform", "Sharding-03", FINAL, "shuffle elimination on uniform shards", expected="EQUIVALENT"),
    Experiment("optional-scalar-count", "ScalarType-01", FINAL, "optional result of global COUNT", expected="EQUIVALENT"),
    Experiment("unwrap-top", "Unwrap-01", FINAL, "UNWRAP between local and global Top", expected="DOMAIN_EXCLUSION"),
    Experiment("filtered-top", "Unwrap-02", FINAL, "reject NULL before UNWRAP and Top", expected="EQUIVALENT"),
)


_TWO = {"A": [{"id": 1}, {"id": 4}]}
_PAIR = {"A": [{"id": 1, "b": 2, "c": 3}], "B": [{"id": 1, "b": 2, "c": 3}]}
_CAST = {"Nums": [{"k": 1}], "Decs": [{"id": 1, "k": 100}]}
_REJECTED_MATCH = {"A": [{"id": 1, "c": 3}], "B": [{"id": 2, "c": 3}]}
_LOOKUP = {"Uni": [{"a": 2}, {"a": 3}], "LookupRows": [{"a": 2}, {"a": 3}],
           "Matches": [{"a": 2, "b": 2}, {"a": 3, "b": 3}]}
DATABASES = {
    "storage-shuffle": {"Mod": [{"a": 2}, {"a": 4}], "Matches": [{"a": 1, "b": 2}, {"a": 2, "b": 4}]},
    "pull-up-map": {"A": [], "B": [{"id": 4, "b": 23}], "C": []},
    "lost-residual": {"A": [{"id": 1}], "B": [{"id": 11, "b": 1, "c": 5}], "C": [{"id": 1, "b": 6}]},
    "drop-xz": {"A": [{"id": 1, "b": 1, "c": 1}], "B": [{"id": 1, "c": 4}], "C": [{"id": 2, "b": 4}]},
    "drop-yz": {"A": [{"id": 1, "b": 1, "c": 1}], "B": [], "C": [{"id": 1, "b": 2}]},
    "null-rejecting": {"A": [{"id": 1, "b": 5, "c": 9}], "B": [], "C": [{"id": 9, "b": None}]},
    "wrong-pair": _PAIR,
    "opposite-top": _TWO,
    "distinct-group-expression": {"A": [{"id": 1, "b": 1, "c": 0}, {"id": 2, "b": 2, "c": -1}],
                                  "B": [{"id": 1, "b": 1}, {"id": 2, "b": 2}]},
    "existence": {"A": [{"id": 1, "c": 1}], "B": []},
    "full-null-group": {"A": [], "B": [{"id": 1, "c": 1}, {"id": 2, "c": 3}]},
    "reversed-shuffle": _PAIR,
    "lookup-hash": _LOOKUP,
    "lookup-chain": {**_LOOKUP, "MoreRows": [{"a": 2}, {"a": 3}]},
    "late-key-cast": _CAST,
    "late-explicit-cast": _CAST,
    "different-scales": {"D": [{"id": 1, "b": 1}], "E": [{"id": 1, "b": 10}]},
    "empty-consumer": {"A": [], "B": [{"id": 1, "c": 1}, {"id": 2, "c": 2}]},
    "rollup-grand-total": {"A": [{"id": 1, "b": 1, "c": 3}, {"id": 2, "b": 2, "c": 3}]},
    "nan-packed": {"D": [{"id": 1, "b": NAN}]},
    "empty-sum": {"A": [{"id": 1, "b": 1}], "B": []},
    "left-residual": _REJECTED_MATCH,
    "semi-residual": _REJECTED_MATCH,
    "anti-negated-filter": _REJECTED_MATCH,
    "grouped-equality": {"A": [{"id": 1}], "B": [{"id": 2, "b": 1, "c": 9}], "C": [{"id": 5, "b": 1}]},
    "lossy-closure": {"Nums": [{"k": 2**53}], "Decs": [{"id": 2**53 + 1, "k": 0}]},
    "implicit-closure": {"LeftNums": [{"id": 1, "k": 2**53}],
                         "DoubleKeys": [{"pk": 1, "id": 1, "k": {"bits": "4340000000000000"}}],
                         "RightNums": [{"id": 1, "k": 2**53 + 1}]},
    "full-using-coalesce": {"A": [], "B": [{"id": 1, "b": 7}]},
}


def inputs(test, before):
    """Expand fixture names to the catalog identities used for SMT and replay."""
    if test.expected != "DETECTED":
        return test.rows, None
    rows = DATABASES[test.name]
    data, names = {}, {}
    for table in before.tables:
        matches = [key for key in rows if f"/Root/{key};" in table.name]
        require(len(matches) == 1 and matches[0] not in names, "unexpected historical input table")
        short, = matches
        names[short] = table.name
        columns = table.column_map()
        data[table.name] = []
        for record in rows[short]:
            require(record.keys() <= columns.keys() and all(c.nullable or c.name in record for c in table.columns),
                    "historical input fields do not match the captured schema")
            data[table.name].append({name: record.get(name) for name in columns})
    require(names.keys() == rows.keys(), "missing historical table")
    bound = test.rows
    if test.name == "different-scales":
        # A NaN mismatch would not demonstrate loss of an equal finite key.
        bound = TableRowBounds(bound, {}, decimal_abs_sums={(names["D"], "b"): 3, (names["E"], "b"): 30})
    if test.edit == edits.late_cast and "Nums" in names:
        bound = TableRowBounds(bound, {}, integer_ranges={(names["Nums"], "k"): (1, 16)},
                               decimal_abs_sums={(names["Decs"], "k"): 1600})
    return bound, data
