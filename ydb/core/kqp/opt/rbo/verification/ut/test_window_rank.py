import copy
import os
import itertools
import unittest
from dataclasses import replace

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import decimal, floating, smt, window
from ydb.core.kqp.opt.rbo.verification.rbo_verifier import ordering, relation as relation_model
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.window_evaluation import WindowEvaluator
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Expr,
    FLOAT_ORDER_COMPARISON,
    SortOrder,
    SnapshotError,
    WindowFrame,
    parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import (
    Evaluator,
    Outcome,
    RelationFamily,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import Encoder, Value
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    build_problem,
    build_transformation_pair_problem,
    solve,
)


SOLVER = (
    yatest_common.binary_path("contrib/tools/z3/z3")
    if yatest_common is not None
    else os.environ.get("RBO_Z3")
)


def _column(name):
    return {"kind": "column", "column": name}


def _rank(name, execution_order, key):
    return {
        "kind": "window_rank",
        "window_name": name,
        "execution_order": execution_order,
        "partition_by": [],
        "order_by": [
            {
                "column": key,
                "ascending": True,
                "nulls_first": True,
            }
        ],
        "frame": "rows_unbounded_preceding_current_row",
        "type": "Uint64",
        "nullable": False,
    }


def _snapshot(rank_count=2):
    ranks = [
        _rank(f"window{index}", index, "key_a" if index == 0 else "key_b")
        for index in range(rank_count)
    ]
    return {
        "format": "ydb-rbo-semantic-snapshot",
        "version": 1,
        "schema": {
            "tables": [
                {
                    "name": "Rows",
                    "columns": [
                        {"name": "id", "type": "Int64", "nullable": False},
                        {
                            "name": "key_a",
                            "type": "Decimal(15,4)",
                            "nullable": False,
                        },
                        {
                            "name": "key_b",
                            "type": "Decimal(15,4)",
                            "nullable": False,
                        },
                    ],
                    "unique_keys": [],
                }
            ]
        },
        "plan": {
            "nodes": [
                {
                    "id": "scan",
                    "op": "scan",
                    "table": "Rows",
                    "columns": [
                        {"source": name, "output": name}
                        for name in ("id", "key_a", "key_b")
                    ],
                    "pushed_limit": None,
                },
                {
                    "id": "rank",
                    "op": "project",
                    "input": "scan",
                    "ordered": False,
                    "columns": [
                        {"output": name, "expression": _column(name)}
                        for name in ("id", "key_a", "key_b")
                    ]
                    + [
                        {
                            "output": f"rank_{index}",
                            "expression": rank,
                        }
                        for index, rank in enumerate(ranks)
                    ],
                },
            ],
            "root": "rank",
            "output": ["id"]
            + [f"rank_{index}" for index in range(rank_count)],
            "subplans": [],
        },
        "stage_graph": None,
    }


def _staged_snapshot(connection, rank_count=2):
    snapshot = _snapshot(rank_count)
    snapshot["stage_graph"] = {
        "root_stage": "rank_stage",
        "stages": [
            {
                "id": "source",
                "nodes": ["scan"],
                "inputs": [],
                "outputs": [{"index": 0, "node": "scan"}],
                "source_storage": "row",
            },
            {
                "id": "rank_stage",
                "nodes": ["rank"],
                "inputs": ["scan"],
                "outputs": [{"index": 0, "node": "rank"}],
                "source_storage": None,
            },
        ],
        "edges": [
            {
                "id": "source-rank-0",
                "producer": "source",
                "consumer": "rank_stage",
                "occurrence": 0,
                "producer_output": 0,
                "consumer_input": 0,
            }
            | connection
        ],
        "assumptions": [],
    }
    return snapshot


def _rank_in_snapshot():
    snapshot = _snapshot(1)
    plan = snapshot["plan"]
    plan["nodes"].extend([
        {
            "id": "rank_filter", "op": "filter", "input": "rank",
            "predicate": {
                "kind": "lte", "left": _column("rank_0"),
                "right": {"kind": "literal", "type": "Uint64", "value": 1},
            },
        },
        {
            "id": "outer", "op": "scan", "table": "Rows",
            "columns": [{"source": "id", "output": "id"}], "pushed_limit": None,
        },
        {"id": "in_filter", "op": "filter", "input": "outer", "predicate": _column("$in")},
    ])
    plan["root"] = "in_filter"
    plan["output"] = ["id"]
    plan["subplans"] = [{
        "kind": "in", "binding": "$in", "root": "rank_filter",
        "type": "Bool", "nullable": False, "dependencies": [],
        "lookup": {"column": "id", "type": "Int64", "nullable": False},
        "output": {"column": "id", "type": "Int64", "nullable": False},
        "consumers": ["in_filter"],
    }]
    return snapshot


def _cast_snapshot(result_type="Decimal(15,4)"):
    return {
        "format": "ydb-rbo-semantic-snapshot",
        "version": 1,
        "schema": {
            "tables": [
                {
                    "name": "Rows",
                    "columns": [
                        {
                            "name": "source",
                            "type": "Decimal(35,2)",
                            "nullable": False,
                        }
                    ],
                    "unique_keys": [],
                }
            ]
        },
        "plan": {
            "nodes": [
                {
                    "id": "scan",
                    "op": "scan",
                    "table": "Rows",
                    "columns": [{"source": "source", "output": "source"}],
                    "pushed_limit": None,
                },
                {
                    "id": "cast",
                    "op": "project",
                    "input": "scan",
                    "ordered": False,
                    "columns": [
                        {
                            "output": "result",
                            "expression": {
                                "kind": "cast_decimal",
                                "arg": _column("source"),
                                "source_type": "Decimal(35,2)",
                                "type": result_type,
                                "nullable": False,
                            },
                        }
                    ],
                },
            ],
            "root": "cast",
            "output": ["result"],
            "subplans": [],
        },
        "stage_graph": None,
    }


def _ground(term, values=None):
    values = values or {}
    if term.operation == "symbol":
        return values[term.atom]
    if term.operation in {"bool", "int"}:
        return term.atom
    arguments = tuple(_ground(argument, values) for argument in term.arguments)
    if term.operation == "not":
        return not arguments[0]
    if term.operation == "and":
        return all(arguments)
    if term.operation == "or":
        return any(arguments)
    if term.operation == "=":
        return arguments[0] == arguments[1]
    if term.operation == "<":
        return arguments[0] < arguments[1]
    if term.operation == "ite":
        return arguments[1] if arguments[0] else arguments[2]
    if term.operation == "+":
        return sum(arguments)
    if term.operation == "-":
        return arguments[0] - arguments[1]
    if term.operation == "mod":
        return arguments[0] % arguments[1]
    if term.operation == "*":
        result = 1
        for argument in arguments:
            result *= argument
        return result
    raise AssertionError(f"unsupported ground operation {term.operation!r}")


def _concrete_rank_values(keys):
    snapshot = parse_snapshot(_snapshot())
    project = snapshot.plan.nodes[1]
    ranks = tuple(
        projection.expression
        for projection in project.columns
        if projection.expression.kind == "window_rank"
    )
    rows = tuple(
        relation_model.Row(
            smt.TRUE,
            {
                "id": Value("Int64", smt.FALSE, smt.int_value(index)),
                "key_a": Value(
                    "Decimal(15,4)",
                    smt.FALSE,
                    smt.int_value(key_a),
                ),
                "key_b": Value(
                    "Decimal(15,4)",
                    smt.FALSE,
                    smt.int_value(key_b),
                ),
            },
        )
        for index, (key_a, key_b) in enumerate(keys)
    )
    source = relation_model.Relation(
        (
            relation_model.Column("id", "Int64", False),
            relation_model.Column("key_a", "Decimal(15,4)", False),
            relation_model.Column("key_b", "Decimal(15,4)", False),
        ),
        rows,
    )
    script = smt.Script()
    evaluator = WindowEvaluator(Encoder(script), "test")
    ranked, values, enabled, choices = evaluator.rank_values(
        project,
        source,
        ranks,
        0,
    )
    return ranks, ranked, values, enabled, choices, script


def framed(connection=None, *, unit="rows", start=None, kind="window_frame_count", private=True):
    raw = _staged_snapshot(connection, 1) if connection else _snapshot(1)
    raw["unordered_result"] = private
    node = raw["plan"]["nodes"][-1]
    node["op"] = "logical_window"
    expr = node["columns"][-1]["expression"]
    expr.update(kind=kind, partition_by=["key_a"], order_by=[dict(column="id", ascending=True, nulls_first=True)])
    if kind == "window_frame_count":
        expr.update(input="id", frame=dict(unit=unit, start=start, end=0))
    return parse_snapshot(raw)


def tied_frames(shared):
    """The two answers must agree when their positions are chosen together."""
    snapshot = framed()
    scan, window = snapshot.plan.nodes
    count = window.columns[-1]
    count = replace(count, expression=replace(count.expression, order_by=(SortOrder("key_b", True, True),)))
    window = replace(window, columns=(*window.columns[:-1], count))
    number = replace(count, output="pos", expression=replace(
        count.expression, kind="window_row_number", window_name="number", execution_order=int(shared),
        window_frame="rows_unbounded_preceding_current_row", window_input=None,
    ))
    if shared:
        nodes = (scan, replace(window, columns=(*window.columns, number)))
    else:
        copy = replace(count, expression=Expr("column", column=count.output))
        second = replace(window, id="second", input=window.id, columns=(*window.columns[:-1], copy, number))
        nodes = (scan, window, second)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes, root=nodes[-1].id, output=("id", count.output, "pos")))


class WindowRankTest(unittest.TestCase):
    def test_width_specific_window_order_requires_ieee_semantics(self):
        for dtype, other in (("Float", "Double"), ("Double", "Float")):
            raw = _snapshot(1)
            raw["semantic_mode"] = floating.SEMANTIC_MODE
            raw["schema"]["tables"][0]["columns"][1]["type"] = dtype
            rank = raw["plan"]["nodes"][1]["columns"][-1]["expression"]
            order, = rank["order_by"]
            with self.assertRaises(SnapshotError):
                parse_snapshot(raw)
            order["comparison"] = FLOAT_ORDER_COMPARISON[other]
            with self.assertRaises(SnapshotError):
                parse_snapshot(raw)
            order["comparison"] = FLOAT_ORDER_COMPARISON[dtype]
            parse_snapshot(raw)
            del raw["semantic_mode"]
            with self.assertRaises(SnapshotError):
                parse_snapshot(raw)

    def test_floating_partition_and_order_peers_preserve_payloads(self):
        for dtype, sign, inf, one in (
            ("Float", 1 << 31, 0x7F800000, 0x3F800000),
            ("Double", 1 << 63, 0x7FF0000000000000, 0x3FF0000000000000),
        ):
            # Sorted peer groups from NULL to NaN. Include both zero signs,
            # the smallest subnormals, infinities and two different NaNs.
            groups = ((None, None), (sign + inf,), (sign + one,), (sign + 1,),
                      (0, sign), (1,), (one,), (inf,), (inf + 1, sign + inf + 2))
            samples = [v for group in groups for v in group]
            samples = samples[1::2] + samples[::2]
            rows = tuple(relation_model.Row(smt.TRUE, {
                "key": Value(dtype, smt.bool_value(v is None), smt.int_value(v or 0)),
                "id": Value("Int64", smt.FALSE, smt.int_value(i)),
            }) for i, v in enumerate(samples))
            source = relation_model.Relation((relation_model.Column("key", dtype, True),
                                               relation_model.Column("id", "Int64", False)), rows)
            evaluator = WindowEvaluator(Encoder(smt.Script(), semantic_mode=floating.SEMANTIC_MODE), "peers")
            count = Expr("window_count", result_type="Uint64", nullable=False, window_input="id",
                         partition_by=("key",))
            for row, v in zip(rows, samples):
                result = evaluator.whole_partition_value(count, source, row)
                self.assertEqual(_ground(result.value), next(len(g) for g in groups if v in g))
            for asc in (False, True):
                order = (SortOrder("key", asc, asc, FLOAT_ORDER_COMPARISON[dtype]),)
                rank = Expr("window_rank", result_type="Uint64", nullable=False, window_name="w", execution_order=0,
                            partition_by=(), order_by=order, window_frame="rows_unbounded_preceding_current_row")
                dense = replace(rank, kind="window_dense_rank", execution_order=1)
                project = relation_model.Project("w", "input", (), False, True)
                _, result, enabled, choices = evaluator.rank_values(project, source, (rank, dense), 0)
                self.assertEqual((enabled, choices), (smt.TRUE, ()))
                position = 1
                expected = {}
                for i, group in enumerate(groups if asc else reversed(groups), 1):
                    for v in group:
                        expected[v] = position, i
                    position += len(group)
                for v, fields in zip(samples, result):
                    self.assertEqual((_ground(fields[rank].value), _ground(fields[dense].value)), expected[v])

    def test_staged_frame_cannot_publish_its_private_window_order(self):
        with self.assertRaisesRegex(SnapshotError, "fresh result sort or bag observation"):
            framed({"kind": "union_all", "parallel": False}, private=False)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_frames_and_dense_rank_only_see_rows_on_their_own_task(self):
        for unit, kind in (("range", "window_frame_count"), ("rows", "window_frame_count"),
                           ("rows", "window_dense_rank")):
            before = framed(unit=unit, kind=kind)
            for key, expected in (("key_a", "VERIFIED_BOUNDED"), ("id", "COUNTEREXAMPLE")):
                with self.subTest(key=key, unit=unit, kind=kind):
                    route = dict(kind="hash_shuffle", keys=[key], hash_function="HashV2", use_spilling=False)
                    after = framed(route, unit=unit, kind=kind)
                    problem = build_problem(before, after, 2, 5000, use_physical_congruence=True)
                    self.assertEqual(solve(problem, SOLVER, 2, 5000).status, expected)

    def test_capacity_and_placement_are_required_at_large_bounds(self):
        for frame in (dict(unit="rows"), dict(unit="range", start=-1), dict(kind="window_dense_rank"),
                      dict(kind="window_row_number")):
            before = framed(**frame)
            for key, colocated in (("key_a", True), ("id", False)):
                with self.subTest(key=key, frame=frame):
                    route = dict(kind="hash_shuffle", keys=[key], hash_function="HashV2", use_spilling=False)
                    after = framed(route, **frame)
                    def prove(bound):
                        return build_problem(before, after, bound, use_physical_congruence=True, structural_only=True)

                    proof = prove(10**18)
                    if colocated:
                        self.assertEqual(proof.proof_method, "physical_plan_congruence")
                        self.assertIsNone(prove(1 << 64))
                    else:
                        self.assertIsNone(proof)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_matching_order_does_not_hide_frame_changes(self):
        before = framed()
        route = dict(kind="hash_shuffle", keys=["key_a"], hash_function="HashV2", use_spilling=False)
        for frame in (dict(unit="range"), dict(start=0), dict(kind="window_dense_rank")):
            with self.subTest(frame=frame):
                after = framed(route, **frame)
                self.assertIsNone(build_problem(before, after, 10**18, use_physical_congruence=True, structural_only=True))
                problem = build_problem(before, after, 2, 5000, use_physical_congruence=True)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_splitting_a_shared_tie_order_can_separate_count_from_position(self):
        before, after = tied_frames(True), tied_frames(False)
        def pair(right, bound, *, structural=True):
            return build_transformation_pair_problem(
                before, right, bound, 5000, observation_snapshot=before, structural_only=structural)

        self.assertEqual(pair(before, 10**18).proof_method, "logical_bag_congruence")
        self.assertIsNone(pair(after, 10**18))
        self.assertEqual(solve(pair(after, 2, structural=False), SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    def test_running_sum_and_row_number_share_a_tie_order(self):
        project = parse_snapshot(_snapshot(2)).plan.nodes[1]
        number = replace(project.columns[-1].expression, kind="window_row_number",
                         partition_by=(), order_by=(SortOrder("key", True, True),))
        total = replace(number, kind="window_frame_sum", window_input="x", result_type="Int64",
                        window_frame=WindowFrame("rows", None, 0))
        source = relation_model.Relation(
            tuple(relation_model.Column(c, "Int64", False) for c in ("key", "x")),
            tuple(relation_model.Row(smt.bool_value(x != 11), {
                "key": Value("Int64", smt.FALSE, smt.ZERO),
                "x": Value("Int64", smt.FALSE, smt.int_value(x)),
            }) for x in (3, 11, 7)),
        )
        evaluator = WindowEvaluator(Encoder(smt.Script()), "shared")
        for calls in ((number, total), (total, number)):
            _, values, enabled, choices = evaluator.rank_values(project, source, calls, 0)
            self.assertEqual(len(choices), 2)
            observed = set()
            for order in ((0, 1), (1, 0)):
                assignment = {c.term.atom: v for c, v in zip(choices, order)}
                self.assertTrue(_ground(enabled, assignment))
                observed.add(tuple(_ground(row[f].value, assignment) for row in values[::2] for f in (number, total)))
            self.assertEqual(observed, {(1, 3, 2, 10), (2, 10, 1, 7)})

    def test_row_number_matches_partition_permutations(self):
        raw = _snapshot(2)
        node = raw["plan"]["nodes"][1]
        node["op"] = "logical_window"
        for c in node["columns"][-2:]:
            c["expression"].update(kind="window_row_number", partition_by=["id", "key_b"], order_by=[
                {"column": "key_a", "ascending": False, "nulls_first": False}])
        for column in raw["schema"]["tables"][0]["columns"]:
            column["nullable"] = True
        project = parse_snapshot(raw).plan.nodes[1]
        expressions = tuple(c.expression for c in project.columns[-2:])
        data = [(None, 2, 4), (None, 2, 4), (None, None, 4), (1, 2, 4), (None, 2, 7)]
        schema = tuple(relation_model.Column(name, t, True) for name, t in (
            ("id", "Int64"), ("key_a", "Decimal(15,4)"), ("key_b", "Decimal(15,4)")))
        rows = tuple(relation_model.Row(smt.TRUE, {
            c.name: Value(c.type, smt.bool_value(v is None), smt.int_value(v or 0)) for c, v in zip(schema, row)
        }) for row in data)
        # One absent higher-valued input cannot occupy a position.
        source = relation_model.Relation(schema, rows + (replace(rows[0], present=smt.FALSE),))
        evaluator = WindowEvaluator(Encoder(smt.Script()), "number")
        for order in (expressions[0].order_by, ()):
            definitions = tuple(replace(e, order_by=order) for e in expressions)
            ranked, values, enabled, choices = evaluator.rank_values(project, source, definitions, 0)
            self.assertFalse(ranked.sequence)
            self.assertEqual(len(choices), len(data))
            self.assertTrue(all(v[definitions[0]] == v[definitions[1]] for v in values))
            actual, expected = set(), set()
            for visit in itertools.permutations(range(len(data))):
                positions = [visit.index(i) for i in range(len(data))]
                assignment = {c.term.atom: v for c, v in zip(choices, positions)}
                if _ground(enabled, assignment):
                    actual.add(tuple(_ground(v[definitions[0]].value, assignment) for v in values[:len(data)]))
                groups = {}
                reference = [0] * len(data)
                for i in visit:
                    part, key, other = data[i]
                    groups.setdefault((part, other), []).append(i)
                for members in groups.values():
                    if order:
                        members.sort(key=lambda i: (data[i][1] is None, -(data[i][1] or 0)))
                    for number, member in enumerate(members, 1):
                        reference[member] = number
                expected.add(tuple(reference))
            self.assertEqual(actual, expected)
            self.assertFalse(_ground(enabled, {c.term.atom: 0 for c in choices}))

        # With no partition or order there is no native WideSort. An explicitly
        # sorted input can carry symbolic positions different from tuple indices.
        unkeyed = tuple(replace(e, partition_by=(), order_by=()) for e in expressions)
        positions = tuple(smt.int_value(i) for i in (4, 2, 3, 0, 1, 5))
        ordered = replace(source, sequence=True, ordinals=positions)
        _, values, enabled, choices = evaluator.rank_values(project, ordered, unkeyed, 0)
        self.assertEqual((enabled, choices), (smt.TRUE, ()))
        self.assertEqual([_ground(v[unkeyed[0]].value) for v in values[:5]], [5, 3, 4, 1, 2])
        with self.assertRaisesRegex(relation_model.RelationError, "input visitation order"):
            evaluator.rank_values(project, source, unkeyed, 0)

        # Catalog uniqueness across the combined ordering and partition fields
        # removes tie choices even though different partitions can share a key.
        distinct = replace(source, rows=(rows[0], rows[2], rows[3], rows[4]),
                           null_safe_unique_key=frozenset({"id", "key_a", "key_b"}))
        _, values, enabled, choices = evaluator.rank_values(project, distinct, expressions, 0)
        self.assertEqual((enabled, choices), (smt.TRUE, ()))
        self.assertEqual([_ground(v[expressions[0]].value) for v in values], [1, 2, 1, 1])

    def test_closed_leaf_in_rank_preserves_peers_and_rejects_other_owners(self):
        snapshot = parse_snapshot(_rank_in_snapshot())
        script = smt.Script()
        database = relation_model.Database(snapshot, 0, script)
        columns = snapshot.tables[0].columns
        database.relations["Rows"] = relation_model.Relation(columns, tuple(
            relation_model.Row(smt.TRUE, {
                "id": Value("Int64", smt.FALSE, smt.int_value(index)),
                "key_a": Value("Decimal(15,4)", smt.FALSE, smt.int_value(key)),
                "key_b": Value("Decimal(15,4)", smt.FALSE, smt.int_value(key)),
            })
            for index, key in enumerate((10, 10, 20))
        ))
        outcomes = Evaluator(snapshot, database, Encoder(script)).node(snapshot.plan.root).outcomes
        self.assertEqual(len(outcomes), 1)
        outcome = outcomes[0]
        self.assertFalse(_ground(outcome.error))
        self.assertEqual([
            _ground(row.values["id"].value)
            for row in outcome.relation.rows if _ground(row.present)
        ], [0, 1])

        rejected = copy.deepcopy(_rank_in_snapshot())
        rejected["plan"]["subplans"][0] = {
            "kind": "exists", "binding": "$in", "root": "rank_filter",
            "type": "Bool", "nullable": False,
            "predicate": None, "dependencies": [], "consumers": ["in_filter"],
        }
        with self.assertRaisesRegex(SnapshotError, "separate from subplan evaluation"):
            parse_snapshot(rejected)

        attached = _rank_in_snapshot()
        attached["plan"]["nodes"][1]["columns"].append({
            "output": "bound", "expression": _column("$scalar"),
        })
        attached["plan"]["nodes"].extend([
            {"id": "one", "op": "empty_source"},
            {
                "id": "scalar", "op": "project", "input": "one", "ordered": False,
                "columns": [{"output": "value", "expression": {
                    "kind": "literal", "type": "Int64", "value": 1,
                }}],
            },
        ])
        attached["plan"]["subplans"].append({
            "kind": "scalar", "binding": "$scalar", "root": "scalar",
            "type": "Int64", "nullable": True, "dependencies": [], "consumers": ["rank"],
            "output": {"column": "value", "type": "Int64", "nullable": False},
        })
        with self.assertRaisesRegex(SnapshotError, "separate from subplan evaluation"):
            parse_snapshot(attached)

    def test_decimal_rank_key_cast_thresholds_and_specials_are_exact(self):
        threshold = 10**13
        cases = (
            (-decimal.INF, -decimal.INF),
            (-threshold, -decimal.INF),
            (-threshold + 1, (-threshold + 1) * 100),
            (0, 0),
            (threshold - 1, (threshold - 1) * 100),
            (threshold, decimal.INF),
            (decimal.INF, decimal.INF),
            (decimal.NAN, decimal.NAN),
        )
        for source, expected in cases:
            with self.subTest(source=source):
                actual = decimal.cast_decimal(
                    smt.int_value(source),
                    "Decimal(35,2)",
                    "Decimal(15,4)",
                )
                self.assertEqual(_ground(actual), expected)

        expression = parse_snapshot(_cast_snapshot()).plan.nodes[1].columns[
            0
        ].expression
        encoded = Encoder(smt.Script()).evaluate(
            expression,
            {
                "source": Value(
                    "Decimal(35,2)",
                    smt.FALSE,
                    smt.ZERO,
                    10**35 - 1,
                )
            },
        )
        self.assertEqual(
            encoded.decimal_finite_abs_bound,
            (10**13 - 1) * 100,
        )
        for target in ("Decimal(15,3)", "Decimal(35,9)", "Decimal(3,1)"):
            parse_snapshot(_cast_snapshot(target))
        with self.assertRaisesRegex(SnapshotError, "at least one integral digit"):
            parse_snapshot(_cast_snapshot("Decimal(15,15)"))

    def test_rank_json_and_dataflow_gates_are_closed(self):
        parsed = parse_snapshot(_snapshot())
        ranks = tuple(
            projection.expression
            for projection in parsed.plan.nodes[1].columns
            if projection.expression.kind == "window_rank"
        )
        self.assertEqual(
            tuple(
                (rank.window_name, rank.execution_order)
                for rank in ranks
            ),
            (("window0", 0), ("window1", 1)),
        )

        mutations = (
            ("window_name", "", "non-empty string"),
            ("partition_by", ["missing"], "not available"),
            ("partition_by", ["id"] * 5, "at most four"),
            ("frame", "rows_unbounded", "frame must be"),
            ("type", "Int64", "non-null Uint64"),
            ("nullable", True, "non-null Uint64"),
        )
        for field, value, message in mutations:
            raw = _snapshot()
            raw["plan"]["nodes"][1]["columns"][3]["expression"][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(
                SnapshotError,
                message,
            ):
                parse_snapshot(raw)

        for order_field, value in (
            ("ascending", False),
            ("nulls_first", False),
        ):
            raw = _snapshot()
            raw["plan"]["nodes"][1]["columns"][3]["expression"][
                "order_by"
            ][0][order_field] = value
            with self.subTest(order_field=order_field):
                parse_snapshot(raw)

        duplicate_name = _snapshot()
        duplicate_name["plan"]["nodes"][1]["columns"][4]["expression"][
            "window_name"
        ] = "window0"
        with self.assertRaisesRegex(SnapshotError, "one definition"):
            parse_snapshot(duplicate_name)

        duplicate_order = _snapshot()
        duplicate_order["plan"]["nodes"][1]["columns"][4]["expression"][
            "execution_order"
        ] = 0
        with self.assertRaisesRegex(SnapshotError, "complete distinct range"):
            parse_snapshot(duplicate_order)

        nested = _snapshot(1)
        rank = nested["plan"]["nodes"][1]["columns"][3]["expression"]
        nested["plan"]["nodes"][1]["columns"][3]["expression"] = {
            "kind": "add",
            "left": rank,
            "right": {"kind": "literal", "type": "Uint64", "value": 0},
            "type": "Uint64",
            "nullable": False,
        }
        with self.assertRaisesRegex(SnapshotError, "complete top-level"):
            parse_snapshot(nested)

        too_many = _snapshot()
        too_many["plan"]["nodes"][1]["columns"].append(
            {
                "output": "rank_2",
                "expression": _rank("window2", 2, "key_a"),
            }
        )
        too_many["plan"]["output"].append("rank_2")
        with self.assertRaisesRegex(SnapshotError, "Project audit bound"):
            parse_snapshot(too_many)

        nullable_key = _snapshot()
        nullable_key["schema"]["tables"][0]["columns"][1]["nullable"] = True
        parse_snapshot(nullable_key)

        fanout = _snapshot()
        projected = ["id", "key_a", "key_b", "rank_0", "rank_1"]
        for branch in ("left", "right"):
            fanout["plan"]["nodes"].append(
                {
                    "id": branch,
                    "op": "filter",
                    "input": "rank",
                    "predicate": {
                        "kind": "literal",
                        "type": "Bool",
                        "value": True,
                    },
                }
            )
        fanout["plan"]["nodes"].append(
            {
                "id": "union",
                "op": "union_all",
                "inputs": [
                    {"node": branch, "columns": projected}
                    for branch in ("left", "right")
                ],
                "output": projected,
                "ordered": False,
            }
        )
        fanout["plan"]["root"] = "union"
        with self.assertRaisesRegex(SnapshotError, "must not fan out"):
            parse_snapshot(fanout)

    def test_ansi_rank_peers_have_gaps_without_publishing_order(self):
        ranks, ranked, values, enabled, choices, _script = _concrete_rank_values(
            ((10, 10), (10, 20), (20, 20))
        )
        assignment = {
            choice.term.atom: ordinal
            for choice, ordinal in zip(choices, (0, 1, 2, 0, 1, 2))
        }
        self.assertTrue(_ground(enabled, assignment))
        self.assertEqual(
            tuple(_ground(row[ranks[0]].value, assignment) for row in values),
            (1, 1, 3),
        )
        self.assertEqual(
            tuple(_ground(row[ranks[1]].value, assignment) for row in values),
            (1, 2, 2),
        )
        self.assertFalse(ranked.sequence)
        self.assertIsNone(ranked.order)
        self.assertIsNone(ranked.ordinals)

        ranks, _ranked, values, enabled, choices, script = _concrete_rank_values(
            ((decimal.NAN, decimal.NAN), (decimal.NAN, decimal.NAN))
        )
        # Forced YqlSelect emits ANSI Rank using AggrEquals. Runtime confirms
        # NaNs are peers, so neither definition allocates tie-order choices.
        self.assertEqual(choices, ())
        assignment = {
            choice.term.atom: ordinal
            for choice, ordinal in zip(choices, (0, 1, 1, 0))
        }
        self.assertTrue(_ground(enabled, assignment))
        self.assertEqual(
            tuple(
                (
                    _ground(row[ranks[0]].value, assignment),
                    _ground(row[ranks[1]].value, assignment),
                )
                for row in values
            ),
            ((1, 1), (1, 1)),
        )

        family = RelationFamily(
            (
                Outcome(
                    enabled,
                    _ranked,
                    smt.FALSE,
                    choices=tuple(choices),
                ),
            )
        )
        limited = relation_model.limit_family(
            family,
            Expr(
                kind="literal",
                result_type="Uint64",
                nullable=False,
                value=1,
            ),
            None,
            script,
            "test:take",
        ).outcomes[0]
        self.assertEqual(limited.choices[:-1], tuple(choices))
        selector = limited.choices[-1]
        self.assertNotIn(selector, choices)
        self.assertEqual(len(limited.relation.rows), 1)
        output = limited.relation.rows[0]
        # CalcOverWindow declares no output order. Unordered Take(1) retains its own
        # fresh selection and may independently return either input row.
        for selected, expected_id in ((0, 0), (1, 1)):
            selected_assignment = assignment | {selector.term.atom: selected}
            with self.subTest(selected=selected):
                self.assertTrue(_ground(limited.enabled, selected_assignment))
                self.assertTrue(_ground(output.present, selected_assignment))
                self.assertEqual(
                    _ground(output.values["id"].value, selected_assignment),
                    expected_id,
                )

    def test_partitioned_rank_matches_independent_sorted_group_scan(self):
        # The oracle sorts each concrete group and uses the first peer's index;
        # it does not call the encoder's comparison or rank implementation.
        domain = (None, -1, 0, decimal.NAN)
        partitions = (None, None, 7)
        partition_values = tuple((Value(
            "Int32", smt.bool_value(key is None), smt.int_value(key or 0),
        ),) for key in partitions)
        for keys in itertools.product(domain, repeat=3):
            values = tuple(Value(
                "Decimal(15,4)", smt.bool_value(key is None),
                smt.int_value(decimal.NAN if key is None else key),
            ) for key in keys)
            for ascending, nulls_first, present in itertools.product(
                (True, False), (True, False), ((True, True, True), (True, False, True))
            ):
                order = SortOrder("key", ascending, nulls_first)
                actual = window.rank_values(
                    tuple(smt.bool_value(value) for value in present),
                    tuple((value,) for value in values), partition_values,
                    lambda left, right: ordering.key_less(left, right, (order,)),
                    Encoder.not_distinct,
                )

                def sort_key(key):
                    return (0 if nulls_first else 1, 0) if key is None else (
                        1 if nulls_first else 0, key if ascending else -key)
                for index, is_present in enumerate(present):
                    if not is_present:
                        continue
                    group = sorted((
                        key for key, partition, live in zip(keys, partitions, present)
                        if live and partition == partitions[index]
                    ), key=sort_key)
                    expected = group.index(keys[index]) + 1
                    self.assertEqual(
                        _ground(actual[index].value), expected,
                        (keys, ascending, nulls_first, present, index),
                    )

    def test_lexicographic_rank_and_partition_tuples_match_sorted_groups(self):
        domain = ((None, 1), (None, 2), (decimal.NAN, 0), (decimal.NAN, 1), (-1, 0), (0, 0))
        partitions = ((None, None), (None, None), (None, 7))
        partition_values = tuple(
            tuple(Value("Int32", smt.bool_value(key is None), smt.int_value(key or 0)) for key in partition)
            for partition in partitions
        )
        for keys in itertools.product(domain, repeat=3):
            values = tuple((
                Value(
                    "Decimal(15,4)", smt.bool_value(first is None),
                    smt.int_value(decimal.NAN if first is None else first),
                ),
                Value("Int32", smt.FALSE, smt.int_value(second)),
            ) for first, second in keys)
            for ascending, nulls_first in itertools.product((True, False), repeat=2):
                order = (SortOrder("first", ascending, nulls_first), SortOrder("second", not ascending, True))
                actual = window.rank_values(
                    (smt.TRUE,) * 3, values, partition_values,
                    lambda left, right: ordering.key_less(left, right, order), Encoder.not_distinct,
                )

                def key(value):
                    first, second = value
                    primary = ((0 if nulls_first else 1), 0) if first is None else (
                        1 if nulls_first else 0, first if ascending else -first)
                    return primary, -second if ascending else second
                for index, partition in enumerate(partitions):
                    group = sorted((value for value, owner in zip(keys, partitions) if owner == partition), key=key)
                    self.assertEqual(_ground(actual[index].value), group.index(keys[index]) + 1)

    def test_global_rank_serial_gather_proves_and_hash_split_is_wrong(self):
        if SOLVER is None:
            self.skipTest("Z3 is not available")
        # Keep this oracle about StageGraph routing.  Independent rank leaves
        # have a separate exact-language test above.
        logical = parse_snapshot(_snapshot(1))
        serial = parse_snapshot(
            _staged_snapshot(
                {"kind": "union_all", "parallel": False},
                rank_count=1,
            )
        )
        wrong_hash = parse_snapshot(
            _staged_snapshot(
                {
                    "kind": "hash_shuffle",
                    "keys": ["id"],
                    "hash_function": "HashV2",
                    "use_spilling": False,
                },
                rank_count=1,
            )
        )
        self.assertEqual(
            solve(build_problem(logical, serial, 2), SOLVER, 2, 10_000).status,
            "VERIFIED_BOUNDED",
        )
        self.assertEqual(
            solve(
                build_problem(logical, wrong_hash, 2),
                SOLVER,
                2,
                10_000,
            ).status,
            "COUNTEREXAMPLE",
        )


if __name__ == "__main__":
    unittest.main()
