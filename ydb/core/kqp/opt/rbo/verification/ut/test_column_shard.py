"""Keep a storage hash, a DQ range hash and a task index distinct."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import column_shard, ir, smt, snapshot_reader, verify

from .test_join import SOLVER
from .test_physical_congruence import joined


def pair(dtype="Int32", *, count=2, uniform=False):
    logical, staged = joined("inner", ("map", "hash_shuffle"), (None, "ColumnShardHashV1"))
    left, right = logical.tables
    left = replace(left, columns=(ir.Column("k", dtype, False),), primary_key=("k",),
                   unique_keys=(ir.UniqueKey(("k",), False),),
                   uniform_column_shard_keys=("k",) if uniform else (),
                   modulo_column_shards=None if uniform else ir.ModuloShards(("k",), count))
    tables = left, replace(right, columns=left.columns)
    return replace(logical, tables=tables), replace(staged, tables=tables)


def problem(dtype="Int32", *, count=2, uniform=False):
    return verify.build_problem(*pair(dtype, count=count, uniform=uniform), 2, 5000, use_physical_congruence=False)


def matches(*keys):
    return {name: [{"k": k} for k in keys] for name in ("L", "R")}


class ShardCatalogTest(unittest.TestCase):
    def test_short_xxh64_reference_vectors(self):
        # Independent XXH64(data, len, 0), including 8-, 4- and 1-byte tails.
        for n, expected in ((1, 16804241149081757544), (3, 16557408460946040285),
                            (7, 1498682999415010002), (9, 7482827008138251355),
                            (13, 1428059224718910376), (16, 4951407828574235127),
                            (24, 15930533880511250075), (31, 14071165763202158305)):
            self.assertEqual(column_shard._short_xxh64(bytes(range(n))), expected)
        self.assertIsNone(column_shard.split_sample(("Int64",) * 4))
        with self.assertRaises(ValueError):
            column_shard.shards(("Uint64",) * 4, (1, 2, 3, 4))

    def test_storage_and_exchange_hash_the_actual_ordered_widths(self):
        for slot, raw, expected in (("Int8", -111, (0, 1)), ("Int16", -15, (1, 0)), ("Int32", -7, (1, 0)),
                                    ("Int32", 2, (0, 0)), ("Int32", 4, (1, 0)), ("Uint64", 2**64 - 1, (1, 1))):
            self.assertEqual(column_shard.shards((slot,), (raw,)), expected)
        self.assertEqual(column_shard.shards(("Uint16", "Int16"), (2, 0)), (0, 0))
        self.assertNotEqual(column_shard.shards(("Uint16", "Int16"), (0, 2)), (0, 0))

    def test_explicit_layout_is_a_checked_primary_key_fact(self):
        raw = dict(name="L", columns=[dict(name="k", type="Int32", nullable=False)],
                   unique_keys=[dict(columns=["k"], nulls_distinct=False)], primary_key=["k"])
        table = snapshot_reader._parse_table(dict(raw, modulo_column_shards=dict(keys=["k"], count=2)), "table")
        self.assertEqual(table, pair()[0].tables[0])
        for layout in (dict(keys=["k"], count=True), dict(keys=["k"]), dict(count=2),
                       dict(keys=["k"], count=2, overrides=True)):
            with self.assertRaises(ir.SnapshotError):
                snapshot_reader._parse_table(dict(raw, modulo_column_shards=layout), "table")
        for keys, count in (((), 2), (("k", "k"), 2), (("missing",), 2),
                            (("k",), False), (("k",), 0), (("k",), 2**32)):
            with self.assertRaises(ir.SnapshotError):
                ir.validate_catalog((replace(table, modulo_column_shards=ir.ModuloShards(keys, count)),),
                                    binary64_mode=False)
        for change in (dict(uniform_column_shard_keys=("k",)), dict(primary_key=None),
                       dict(columns=(ir.Column("k", "Bool", False),))):
            with self.assertRaises(ir.SnapshotError):
                ir.validate_catalog((replace(table, **change),), binary64_mode=False)

    def test_old_captures_cannot_acquire_a_layout(self):
        _, staged = pair()
        left, right = staged.tables
        with self.assertRaisesRegex(ir.SnapshotError, "requires the catalog"):
            ir.validate_snapshot(replace(staged, tables=(replace(left, modulo_column_shards=None), right)))


@unittest.skipUnless(SOLVER, "requires Z3")
class ShardReplayTest(unittest.TestCase):
    def test_split_is_independent_of_task_numbering_but_needs_two_rows(self):
        for keys, evidence in (((2, 4), "column_shard_two_tasks"), ((4, 2), "column_shard_two_tasks"),
                               ((4,), "symbolic_tasks"), ((2, 3), "symbolic_tasks")):
            with self.subTest(keys=keys):
                result = verify.replay_input(problem(), SOLVER, matches(*keys))
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertEqual(result.witness_routing, evidence)
                self.assertEqual(result.witness, matches(*keys))

    def test_search_builds_split_per_integer_width(self):
        for dtype in ("Int8", "Uint16", "Int32", "Uint64"):
            with self.subTest(dtype=dtype):
                result = verify.solve(verify.build_problem(*pair(dtype), 2, 5000), SOLVER)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertEqual(result.witness_routing, "column_shard_two_tasks")
                self.assertEqual(result.witness, matches(*column_shard.split_sample((dtype,))))

    def test_no_grounding_for_an_unregistered_shard_count(self):
        for count in (1, 3, 4):
            p = problem(count=count)
            self.assertFalse(p.model.routes.shards)
            self.assertEqual(verify.replay_input(p, SOLVER, matches(2, 4)).witness_routing, "symbolic_tasks")

    def test_no_vacuous_confirmation_and_no_assumption_in_proofs(self):
        with patch.object(column_shard, "replay_facts", return_value=smt.FALSE):
            self.assertEqual(verify.solve(problem(), SOLVER).witness_routing, "symbolic_tasks")
        with patch.object(column_shard, "replay_facts", side_effect=AssertionError):
            self.assertEqual(verify.solve(problem(uniform=True), SOLVER).status, "VERIFIED_BOUNDED")
            opts = dict(use_physical_congruence=True, structural_only=True)
            self.assertIsNone(verify.build_problem(*pair(), 10**18, 5000, **opts))
            large = verify.build_problem(*pair(uniform=True), 10**18, 5000, **opts)
            self.assertEqual(verify.solve(large, SOLVER).status, "VERIFIED_BOUNDED")
