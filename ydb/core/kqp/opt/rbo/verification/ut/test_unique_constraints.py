"""Grounded uniqueness laws and strict physical-key metadata, and differential SMT checks."""
import copy
import subprocess
import unittest
from dataclasses import replace
from itertools import combinations, combinations_with_replacement, product

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal, smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.admission import check_catalogs, union_catalog
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.database import Database, _packed_unique_key
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.errors import VerificationError
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import SnapshotError, UniqueKey, parse_snapshot, validate_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder
from ydb.core.kqp.opt.rbo.verification.replay.model import primary_key, ReplayError
if __package__:
    from .test_join import SOLVER
    from .test_point_lookup import document as lookup_document, bind
else:
    from test_join import SOLVER
    from test_point_lookup import document as lookup_document, bind


def document():
    return {
        "format": "ydb-rbo-semantic-snapshot", "version": 1,
        "schema": {"tables": [{"name": "T", "columns": [
            {"name": "pk", "type": "Int32", "nullable": False},
            {"name": "u", "type": "Decimal(10,0)", "nullable": True},
            {"name": "v", "type": "Int32", "nullable": True},
        ], "primary_key": ["pk"], "unique_keys": [
            {"columns": ["pk"], "nulls_distinct": False},
            {"columns": ["u", "v"], "nulls_distinct": True},
        ]}]},
        "plan": {"nodes": [
            {"id": "s", "op": "scan", "table": "T", "columns": [{"source": "pk", "output": "pk"}]},
        ], "root": "s", "output": ["pk"]},
        "stage_graph": None,
    }


def ground(term, bindings):
    if term.operation == "symbol":
        return bindings[term.atom]
    if term.operation in {"bool", "int"}:
        return term.atom
    args = [ground(item, bindings) for item in term.arguments]
    if term.operation == "and":
        return all(args)
    if term.operation == "or":
        return any(args)
    if term.operation == "not":
        return not args[0]
    if term.operation == "=":
        return args[0] == args[1]
    if term.operation == "<":
        return args[0] < args[1]
    if term.operation == "ite":
        return args[1] if args[0] else args[2]
    raise AssertionError("Unexpected term in independent ground check: " + term.operation)


class UniqueConstraintTest(unittest.TestCase):
    def test_witness_and_evaluator_share_immutable_base_cells(self):
        db = Database(parse_snapshot(document()), 2, smt.Script())
        for row, witness in zip(db.relations["T"].rows, db.witness["T"], strict=True):
            self.assertIs(witness.present, row.present)
            self.assertIs(witness.cells, row.values)
            self.assertEqual(set(witness.cells), {"pk", "u", "v"})
            with self.assertRaises(TypeError):
                row.values["pk"] = row.values["v"]
        with self.assertRaises(TypeError):
            db.witness["T"] = ()

    def test_packed_constraint_has_an_explicit_empty_case(self):
        script = smt.Script()
        key = UniqueKey(("pk",), False)
        self.assertEqual(_packed_unique_key(script, key, ()), smt.TRUE)
        for invalid in (0, -1, True):
            with self.assertRaisesRegex(ValueError, "capacity must be positive"):
                _packed_unique_key(script, key, (), invalid)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_not_null_binds_only_present_rows_of_the_named_column(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import bound_json, resolve_table_bounds

        snap = parse_snapshot(document())
        bound = resolve_table_bounds(1, [], snap.tables, not_null_columns=["T.v"])
        self.assertEqual(bound_json(bound), {"row_bound": 1, "not_null_columns": [{"table": "T", "column": "v"}]})
        for invalid in (["T.v", "T.v"], ["T."], [".v"], ["T"], ["T.other"], ["Else.v"]):
            with self.subTest(invalid=invalid), self.assertRaises((ValueError, VerificationError)):
                resolve_table_bounds(1, [], snap.tables, not_null_columns=invalid)
        for present, field, expected in ((True, "v", "unsat"), (True, "u", "sat"), (False, "v", "sat")):
            script = smt.Script()
            row, = Database(snap, bound, script).relations["T"].rows
            script.assert_global(row.present if present else smt.not_(row.present))
            script.assert_global(row.values[field].is_null)
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                    check=True, timeout=5)
            with self.subTest(present=present, field=field):
                self.assertEqual(result.stdout.strip(), expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_decimal_absolute_sum_counts_nonnull_present_rows_without_cancellation(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import bound_json, resolve_table_bounds

        snap = parse_snapshot(document())
        bound = resolve_table_bounds(2, [], snap.tables, decimal_abs_sums=["T.u=7"])
        self.assertEqual(bound_json(bound)["max_decimal_abs_sum"], [{"table": "T", "column": "u", "max_scaled": 7}])
        for invalid in (["T.u=-1"], ["T.u=0.07"], ["T.pk=7"], ["X.u=1"], ["T.u=1", "T.u=2"]):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                resolve_table_bounds(2, [], snap.tables, decimal_abs_sums=invalid)
        for values, expected in (
                (((True, False, -4), (True, False, 3)), "sat"),
                (((True, False, -4), (True, False, 4)), "unsat"),
                (((True, True, decimal.NAN), (False, False, decimal.INF)), "sat"),
                (((True, False, 0), (True, False, decimal.INF)), "unsat"),
                (((True, False, decimal.NAN), (False, False, 0)), "unsat")):
            script = smt.Script()
            db = Database(snap, bound, script)
            for row, (present, null, value) in zip(db.relations["T"].rows, values):
                cell = row.values["u"]
                script.assert_global(row.present if present else smt.not_(row.present))
                script.assert_global(cell.is_null if null else smt.not_(cell.is_null))
                script.assert_global(smt.eq(cell.value, smt.int_value(value)))
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                    check=True, timeout=5)
            with self.subTest(values=values):
                self.assertEqual(result.stdout.strip(), expected)
        wide = resolve_table_bounds(1, [], snap.tables, decimal_abs_sums=[f"T.u={decimal.INF+2}"])
        script = smt.Script()
        row, = Database(snap, wide, script).relations["T"].rows
        cell = row.values["u"]
        script.assert_global(smt.and_(row.present, smt.not_(cell.is_null), smt.eq(cell.value, smt.int_value(-decimal.INF))))
        result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True, check=True, timeout=5)
        self.assertEqual(result.stdout.strip(), "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_functional_dependency_in_the_shared_smt_database(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import bound_json, resolve_table_bounds

        data = document()
        table = data["schema"]["tables"][0]
        table["columns"][1]["type"] = "Int32"
        table["columns"].append({"name": "y", "type": "Uint64", "nullable": True})
        table["unique_keys"] = table["unique_keys"][:1]
        snap = parse_snapshot(data)
        dep = "T:v,u=y"
        bounds = resolve_table_bounds(2, [], snap.tables, dependencies=[dep])
        self.assertEqual(bound_json(bounds)["functional_dependencies"],
                         [{"table": "T", "columns": ["u", "v"], "determines": "y"}])
        for specs in ([dep, "T:u,v=y"], ["T:u,u=y"], ["T:=y"], ["T:u,v=v"], ["X:u=y"], ["T:u=junk"]):
            with self.subTest(specs=specs), self.assertRaises(ValueError):
                resolve_table_bounds(2, [], snap.tables, dependencies=specs)
        # Compare with an independent nullable tuple law. Include the maximum
        # unsigned payload adjacent to the SMT code for a missing value.
        maximum = 2**64 - 1
        for keys, values, present in (
                (((1, 2), (1, 2)), (maximum, maximum), True),
                (((1, 2), (1, 2)), (None, None), True),
                (((1, 2), (1, 2)), (maximum, None), True),
                (((1, 2), (1, 2)), (3, 4), True),
                (((1, 2), (1, 3)), (3, 4), True),
                (((None, 2), (None, 2)), (3, 4), True),
                (((1, 2), (1, 2)), (3, 4), False)):
            script = smt.Script()
            db = Database(snap, bounds, script)
            for slot, row in enumerate(db.relations["T"].rows):
                script.assert_global(row.present if not slot or present else smt.not_(row.present))
                for name, value in zip(("pk", "u", "v", "y"), (slot, *keys[slot], values[slot])):
                    cell = row.values[name]
                    script.assert_global(cell.is_null if value is None else smt.not_(cell.is_null))
                    if value is not None:
                        script.assert_global(smt.eq(cell.value, smt.int_value(value)))
            allowed = not present or keys[0] != keys[1] or None in keys[0] or values[0] == values[1]
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                    stdout=subprocess.PIPE, check=True, timeout=5)
            with self.subTest(keys=keys, values=values, present=present):
                self.assertEqual(result.stdout.strip(), "sat" if allowed else "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_key_row_cap_counts_null_tuples_and_exempts_absent_rows(self):
        from collections import Counter
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import bound_json, resolve_table_bounds

        raw = document()
        table = raw["schema"]["tables"][0]
        table["columns"][1]["type"] = "Utf8"
        table["unique_keys"] = table["unique_keys"][:1]
        snapshot = parse_snapshot(raw)
        for limit in (0, 1, 2, 4):
            bounds = resolve_table_bounds(4, [], snapshot.tables, key_row_bounds=[f"T:v,u={limit}"])
            self.assertEqual(bound_json(bounds)["key_row_bounds"], [{"table": "T", "columns": ["u", "v"], "max": limit}])
            if limit == 0:
                self.assertEqual(len(Database(snapshot, bounds, smt.Script()).witness["T"]), 0)
                continue
            for keys in (((None, 0), (None, 0), (None, 0), None), (("a", None), ("a", None), ("b", None), ("a", 0)),
                         (None, None, None, None), ((None, None), (None, None), None, None)):
                script = smt.Script()
                database = Database(snapshot, bounds, script)
                for slot, (row, key) in enumerate(zip(database.relations["T"].rows, keys, strict=True)):
                    script.assert_global(row.present if key is not None else smt.not_(row.present))
                    script.assert_global(smt.eq(row.values["pk"].value, smt.int_value(slot)))
                    if key is None:
                        continue
                    for name, value in zip(("u", "v"), key):
                        cell = row.values[name]
                        script.assert_global(cell.is_null if value is None else smt.not_(cell.is_null))
                        if value is not None:
                            term = script.string_atom(value) if name == "u" else smt.int_value(value)
                            script.assert_global(smt.eq(cell.value, term))
                expected = max(Counter(k for k in keys if k is not None).values(), default=0) <= limit
                result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True, capture_output=True,
                                        timeout=5, check=True)
                with self.subTest(cap=limit, keys=keys):
                    self.assertEqual(result.stdout.strip(), "sat" if expected else "unsat")

        for args in (["T:u,v=-1"], ["T:u,u=2"], ["T:u,v=2", "T:v,u=3"], ["T:missing=1"], ["T:=1"]):
            with self.assertRaises(ValueError):
                resolve_table_bounds(4, [], snapshot.tables, key_row_bounds=args)

    def test_finite_key_capacity_applies_even_when_the_scan_omits_the_key(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds, table_rows

        for nullable, distinct_nulls, copies, expected in (
                (False, True, None, 6), (True, True, None, 40),
                (True, False, None, 9), (True, True, 2, 18), (True, True, 0, 0)):
            raw = document()
            table = raw["schema"]["tables"][0]
            table["columns"][1].update(type="Int32", nullable=nullable)
            table["columns"][2].update(type="Int32", nullable=False)
            table["unique_keys"][1]["nulls_distinct"] = distinct_nulls
            snap = parse_snapshot(raw)
            bound = resolve_table_bounds(40, [], snap.tables, ["T.u=11..12", "T.v=-1..1"],
                                         key_row_bounds=[] if copies is None else [f"T:u,v={copies}"])
            with self.subTest(nullable=nullable, distinct_nulls=distinct_nulls, copies=copies):
                self.assertEqual(table_rows(bound, snap.tables[0]), expected)
                self.assertEqual(len(Database(snap, bound, smt.Script()).witness["T"]), expected)

    def test_fixed_columns_do_not_turn_nullable_unique_into_a_null_safe_key(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds, rows_with_fixed_columns

        raw = document()
        table = raw["schema"]["tables"][0]
        table["columns"][1]["type"] = "Int32"
        for nulls_distinct in True, False:
            table["unique_keys"][1]["nulls_distinct"] = nulls_distinct
            snap = parse_snapshot(raw)
            source, = snap.tables
            bound = resolve_table_bounds(40, [], snap.tables, ["T.v=1..3"])
            self.assertEqual(rows_with_fixed_columns(bound, source, {"u", "v"}), 40 if nulls_distinct else 1)
            self.assertEqual(rows_with_fixed_columns(bound, source, {"u"}), 40 if nulls_distinct else 4)
            self.assertEqual(rows_with_fixed_columns(bound, source, {"pk"}), 1)
            for cap in (0, 3, 80):
                restricted = resolve_table_bounds(40, [], snap.tables, key_row_bounds=[f"T:u,v={cap}"])
                self.assertEqual(rows_with_fixed_columns(restricted, source, {"u", "v"}),
                                 min(40 if nulls_distinct else 1, cap))

    def test_capacity_follows_only_present_dependencies_from_fixed_fields(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import (
            distinct_group_bound, resolve_table_bounds, rows_with_fixed_columns, table_rows,
        )

        raw = document()
        table = raw["schema"]["tables"][0]
        table["unique_keys"] = table["unique_keys"][:1]
        table["columns"][1].update(type="Int32", nullable=False)
        table["columns"][2]["nullable"] = False
        table["columns"].append({"name": "z", "type": "Int32", "nullable": False})
        for nullable in (None, "u", "v", "z"):
            for col in table["columns"]:
                col["nullable"] = col["name"] == nullable
            source, = parse_snapshot(raw).tables
            # u plus a fixed v determines z, which in turn determines pk.
            # The cycle pk -> u cannot supply its own starting point.
            bounds = resolve_table_bounds(40, [], (source,), ["T.v=4..4"], ["T:u,v=z", "T:z=pk", "T:pk=u"])
            with self.subTest(nullable=nullable):
                self.assertEqual(table_rows(bounds, source), 40)
                self.assertEqual(rows_with_fixed_columns(bounds, source, {"u"}), 40 if nullable else 1)
                self.assertEqual(distinct_group_bound(bounds, source, {"u"}, {"z"}, 40),
                                 40 if nullable in ("u", "v") else 1)
                # Even a nullable dependent has one fixed value per present determinant.
                limited = replace(bounds, integer_ranges={("T", "u"): (0, 0), ("T", "v"): (4, 4)})
                self.assertEqual(table_rows(limited, source), 40 if nullable else 1)

    def test_capacity_covers_every_small_nullable_bag(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import (
            distinct_group_bound, resolve_table_bounds, rows_with_fixed_columns,
        )
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Column, Table

        # Every partition is itself a legal bag. Enumerate these directly
        # so a smaller slot allocation cannot hide a missing input.
        for nullable in product((False, True), repeat=3):
            columns = tuple(Column(c, "Int32", n) for c, n in zip("xyz", nullable))
            domain = tuple(product(*[(0, 1, None) if n else (0, 1) for n in nullable]))
            for distinct_nulls in (False, True):
                source = Table("T", columns, (UniqueKey(("z",), distinct_nulls),))
                limits = resolve_table_bounds(3, [], (source,), ["T.z=0..1"], ["T:x=y", "T:y=z"])
                rows = rows_with_fixed_columns(limits, source, {"x"})
                groups = distinct_group_bound(limits, source, {"x"}, {"z"}, 3)

                def compatible(a, b):
                    if a[0] != b[0]:
                        return False  # Different partitions.
                    if a[2] == b[2] and (a[2] is not None or not distinct_nulls):
                        return False  # UNIQUE z.
                    return all(a[i] is None or a[i] != b[i] or a[i + 1] == b[i + 1] for i in (0, 1))

                for size in (1, 2, 3):
                    for bag in combinations_with_replacement(domain, size):
                        if all(compatible(a, b) for a, b in combinations(bag, 2)):
                            self.assertLessEqual(size, rows, (source, bag))
                            self.assertLessEqual(len({r[2] for r in bag}), groups, (source, bag))

    def test_base_row_caps_apply_to_index_rows_and_witness_slots(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import column_integer_range, resolve_table_bounds

        snapshot = parse_snapshot(lookup_document(index=True))
        bounds = resolve_table_bounds(10**6, ["T=2"], snapshot.tables)
        db = Database(snapshot, bounds, smt.Script())
        self.assertEqual(len(db.relations["I"].rows), 2)
        self.assertEqual(len(db.witness["T"]), 2)
        self.assertNotIn("I", db.witness)
        index = snapshot.table_map()["I"]
        key = "k"
        named = f"T.{key}=0..1"
        restricted = resolve_table_bounds(2, [], snapshot.tables, [named])
        self.assertEqual(column_integer_range(restricted, index, key), (0, 1))
        for specs in ([f"I.{key}=0..1"], [named, named], ["T.unknown=0..1"], ["T.flag=0..1"],
                      [f"T.{key}=2..1"], [f"T.{key}=0..{2**65}"], [f"T.{key}=0.5..1"]):
            with self.subTest(specs=specs), self.assertRaises(ValueError):
                resolve_table_bounds(2, [], snapshot.tables, specs)
        for arguments in (["I=1"], ["absent=0"], ["T=2", "T=1"], ["T=-1"]):
            with self.subTest(arguments=arguments), self.assertRaises(ValueError):
                resolve_table_bounds(4, arguments, snapshot.tables)
        path = "/Root/имя"

        def identity(cluster):
            return f"cluster:1:{cluster};path:{len(path.encode())}:{path};path_id:3:1:2;sys_view:0:;version:1:1;"

        a, b = [replace(snapshot.tables[0], name=identity(c)) for c in ("a", "b")]
        self.assertEqual(resolve_table_bounds(9, [f"{path}=1"], (a, a)).caps, {a.name: 1})
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            resolve_table_bounds(9, [f"{path}=1"], (a, b))
        other = parse_snapshot(lookup_document())
        db = Database(other, resolve_table_bounds(3, ["P=0"], other.tables), smt.Script())
        self.assertEqual([len(db.witness[k]) for k in ("T", "P")], [3, 0])

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_packed_constraint_is_equivalent_to_all_row_pairs(self):
        snap = parse_snapshot(document())
        table = replace(snap.tables[0], unique_keys=(), primary_key=None)
        for nulls_distinct in (False, True):
            script = smt.Script()
            rows = Database(replace(snap, tables=(table,)), 4, script).relations[table.name].rows
            key = UniqueKey(("u", "v"), nulls_distinct)
            conflicts = []
            for left, right in combinations(rows, 2):
                equal = []
                for name in key.columns:
                    a, b = left.values[name], right.values[name]
                    equal.append(Encoder.not_distinct(a, b))
                    if nulls_distinct:
                        equal.extend((smt.not_(a.is_null), smt.not_(b.is_null)))
                conflicts.append(smt.and_(left.present, right.present, *equal))
            pairwise = smt.not_(smt.or_(*conflicts))
            packed = _packed_unique_key(script, key, rows)
            script.assert_global(smt.not_(smt.eq(pairwise, packed)))
            result = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                    stdout=subprocess.PIPE, check=True, timeout=5)
            self.assertEqual(result.stdout.strip(), "unsat")

    def test_original_composite_prefix_null_and_decimal_storage_identity(self):
        snap = parse_snapshot(document())
        script = smt.Script()
        db = Database(snap, 2, script)
        domain = (None, -decimal.INF, -1, 0, decimal.INF, decimal.NAN)
        # 6*6*3*3 = 324 concrete database pairs; compare constraints with an
        # independent ordinary Python tuple law, never SQL NaN comparison.
        for left_u, right_u, left_v, right_v in product(domain, domain, (None, 0, 1), (None, 0, 1)):
            rows = [{"pk": 1, "u": left_u, "v": left_v}, {"pk": 2, "u": right_u, "v": right_v}]
            bindings = bind(db, {"T": rows})
            actual = all(ground(term, bindings) for term in script.assertions)
            expected = (None in (left_u, right_u, left_v, right_v)
                        or (left_u, left_v) != (right_u, right_v))
            self.assertEqual(actual, expected, rows)

    def test_complete_physical_key_constraint_is_still_null_safe(self):
        data = document()
        data["schema"]["tables"][0]["columns"][0]["nullable"] = True
        snap = parse_snapshot(data)
        script = smt.Script()
        db = Database(snap, 2, script)
        rows = [{"pk": None, "u": None, "v": 0}, {"pk": None, "u": None, "v": 1}]
        self.assertFalse(all(ground(term, bind(db, {"T": rows})) for term in script.assertions))

    def test_absent_row_and_null_tuple_do_not_conflict(self):
        snap = parse_snapshot(document())
        script = smt.Script()
        db = Database(snap, 2, script)
        for rows in ([{"pk": 1, "u": decimal.NAN, "v": 0}, None],
                     [{"pk": 1, "u": None, "v": 0}, {"pk": 2, "u": None, "v": 0}]):
            bindings = bind(db, {"T": rows})
            self.assertTrue(all(ground(term, bindings) for term in script.assertions))

    def test_all_unselected_constraints_apply_even_when_hidden(self):
        data = document()
        data["schema"]["tables"][0]["unique_keys"].append({"columns": ["v"], "nulls_distinct": True})
        snap = parse_snapshot(data)
        self.assertEqual(snap.plan.output, ("pk",))
        script = smt.Script()
        db = Database(snap, 2, script)
        rows = [{"pk": 1, "u": 0, "v": 7}, {"pk": 2, "u": 1, "v": 7}]
        bindings = bind(db, {"T": rows})
        self.assertFalse(all(ground(term, bindings) for term in script.assertions))

    def test_wrong_null_policy_or_full_pk_suffix_changes_allowed_states(self):
        rows = [{"pk": 1, "u": None, "v": 0}, {"pk": 2, "u": None, "v": 0}]
        wrong_nulls = document()
        wrong_nulls["schema"]["tables"][0]["unique_keys"][1]["nulls_distinct"] = False
        script = smt.Script()
        db = Database(parse_snapshot(wrong_nulls), 2, script)
        self.assertFalse(all(ground(term, bind(db, {"T": rows})) for term in script.assertions))
        wrong_prefix = document()
        wrong_prefix["schema"]["tables"][0]["unique_keys"][1]["columns"].append("pk")
        script = smt.Script()
        db = Database(parse_snapshot(wrong_prefix), 2, script)
        rows = [{"pk": 1, "u": decimal.NAN, "v": 0}, {"pk": 2, "u": decimal.NAN, "v": 0}]
        self.assertTrue(all(ground(term, bind(db, {"T": rows})) for term in script.assertions))

    def test_primary_key_requires_matching_exact_constraint_and_fields(self):
        for key in ([], ["missing"], ["pk", "pk"], ["u"], None, "pk"):
            data = document()
            data["schema"]["tables"][0]["primary_key"] = key
            with self.assertRaises(SnapshotError):
                parse_snapshot(data)
        data = document()
        data["schema"]["tables"][0]["unique_keys"][0]["nulls_distinct"] = True
        with self.assertRaises(SnapshotError):
            parse_snapshot(data)

    def test_direct_api_cannot_bypass_physical_key_or_constraint_validation(self):
        snap = parse_snapshot(document())
        table = snap.tables[0]
        for replacement in (replace(table, primary_key=("u",)), replace(table, primary_key=()),
                            replace(table, primary_key=([],)),
                            replace(table, unique_keys=(UniqueKey((), True),)),
                            replace(table, unique_keys=(UniqueKey(("pk", "pk"), False),)),
                            replace(table, unique_keys=(UniqueKey(([],), False),)),
                            replace(table, unique_keys=(UniqueKey(("pk",), 1),)),
                            replace(table, unique_keys=(UniqueKey(["pk"], False),)),
                            replace(table, unique_keys=(object(),))):
            with self.assertRaises(SnapshotError):
                validate_snapshot(replace(snap, tables=(replacement,)))

    def test_lookup_uses_explicit_physical_key_with_additional_constraint(self):
        data = lookup_document(index=True, staged=True)
        data["schema"]["tables"][0]["unique_keys"].insert(0, {"columns": ["value"], "nulls_distinct": True})
        snap = parse_snapshot(data)
        self.assertEqual(snap.tables[0].primary_key, ("k",))
        script = smt.Script()
        db = Database(snap, 2, script)
        self.assertEqual(set(db.witness), {"T"})
        self.assertIs(db.relations["I"].rows[0].values["k"], db.relations["T"].rows[0].values["k"])
        wrong = copy.deepcopy(data)
        wrong["plan"]["nodes"][-1]["keys"][0]["source"] = "value"
        with self.assertRaises(SnapshotError):
            parse_snapshot(wrong)
        legacy = copy.deepcopy(data)
        del legacy["schema"]["tables"][0]["primary_key"]
        with self.assertRaises(SnapshotError):
            parse_snapshot(legacy)

    def test_legacy_scan_keeps_supplied_constraint_semantics_but_no_inferred_pk(self):
        data = document()
        del data["schema"]["tables"][0]["primary_key"]
        snap = parse_snapshot(data)
        self.assertIsNone(snap.tables[0].primary_key)
        with self.assertRaisesRegex(ReplayError, "explicit captured physical primary key"):
            primary_key(snap.tables[0])

    def test_new_secondary_constraints_replay_is_explicitly_unsupported(self):
        table = parse_snapshot(document()).tables[0]
        with self.assertRaisesRegex(ReplayError, "UNSUPPORTED_UNIQUE_CONSTRAINT_REPLAY"):
            primary_key(table)
        self.assertEqual(primary_key(replace(table, unique_keys=(UniqueKey(("pk",), False),))), ("pk",))

    def test_bundle_and_pair_check_physical_identity_as_well_as_constraints(self):
        snap = parse_snapshot(document())
        legacy = replace(snap, tables=(replace(snap.tables[0], primary_key=None),))
        with self.assertRaises(VerificationError):
            check_catalogs(snap, legacy)
        with self.assertRaises(VerificationError):
            union_catalog(((snap, snap), (legacy, legacy)))


if __name__ == '__main__':
    unittest.main()
