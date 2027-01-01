"""Adversarial checks for the proof-only native window path."""

from contextlib import redirect_stderr, redirect_stdout
import copy
from dataclasses import replace
import io
import json
import math
from pathlib import Path
import struct
import tempfile
import unittest

from native_adapter import AdapterError, NativeArchive
from native_adapter.cli import load_for_verification, main
from native_adapter.lower import Lowerer, lower
from native_adapter.window_context import read_program
from rbo_verifier.ir import Snapshot, SnapshotError, parse_snapshot
from rbo_verifier.verify import (
    VerificationError, build_problem, build_transformation_pair_problem, native_context_requirement, replay_input, solve,
)

from .test_adapter import Fixture, SOLVER, data_type, hx, row_type


def pipeline(*, alias=False, computed_order=False):
    f = Fixture(nullable=True)
    f.raw = f.drop_filter()
    f.expressions = f.raw["expressions"]
    f.scope = {"0": ("Int64", False), "1": ("Int64", True), "3": ("Int64", True)}
    f.raw["registry"].extend({"id": key, "alias_hex": "", "column_hex": hx(name)}
                             for key, name in (("3", "y"), ("4", "alias"), ("5", "other")))
    table = f.raw["catalog"]["tables"][0]
    table["columns"] = [{"name": name, "type": t, "nullable": n}
                        for name, (t, n) in zip(("k", "x", "y"), f.scope.values())]
    root, scan = f.raw["operators"]
    scan["fields"]["columns"].append({"id": "3", "column_hex": hx("y")})
    scan["type"] = row_type(f.scope)
    if alias:
        expr = f.lambda_(lambda row: f.member(row, "1"), data_type("Int64", True))
        f.scope["4"] = f.scope["1"]
        f.wrap("Map", f.scope, {"need_to_push": False, "definitions": [{"output": "4", "expression": expr}]})
    elif computed_order:
        flag = data_type("Bool", True)
        expr = f.lambda_(lambda row: f.call(">", [f.member(row, "1"), f.literal(0)], flag), flag)
        f.scope["4"] = ("Bool", True)
        f.wrap("Map", f.scope, {"need_to_push": False, "definitions": [{"output": "4", "expression": expr}]})
    f.scope.update({"2": ("Int64", True), "5": ("Int64", True)})
    key = {"column": "0", "ascending": True, "nulls_first": True}
    f.wrap("Window", f.scope, {
        "frame": {"type": "Rows", "begin": "Preceding", "begin_value": 2, "end": "Following", "end_value": 0},
        "partition": ["3"], "order": [dict(key, column="4" if computed_order else "0")],
        "functions": [{"output": "2", "kind": "Aggregate", "function": "sum", "arguments": ["4" if alias else "1"]},
                      {"output": "5", "kind": "Aggregate", "function": "max", "arguments": ["1"]}],
    })
    f.wrap("Sort", f.scope, {"phase": "Undefined", "order": [key]}, [{"role": "limit", "root": None}])
    root["fields"]["columns"][1]["id"] = "2"
    return f.raw


def program(raw):
    return read_program(NativeArchive(raw))


def filtered_top(raw, *, fused=False, count=3, offset=None, op=">", key="x", threshold=10, only=None):
    """Filter the scan, including any repeated read, before taking a sorted prefix."""
    f = Fixture()
    f.raw, f.expressions = raw, raw["expressions"]
    for scan in list(raw["operators"]):
        if scan["kind"] != "Read" or only is not None and scan["id"] != only:
            continue
        columns = {bytes.fromhex(c["column_hex"]).decode(): c["id"] for c in scan["fields"]["columns"]}
        f.scope = {iu: ("Int64", k != "k") for k, iu in columns.items()}
        name = columns[key]
        pred = f.lambda_(lambda row: f.call(op, [f.member(row, name), f.literal(threshold)],
                                            data_type("Bool", True)), data_type("Bool", True))
        ident = "filter_" + scan["id"]
        for node in raw["operators"]:
            node["children"] = [ident if c == scan["id"] else c for c in node["children"]]
        raw["operators"].append(f.op(ident, "Filter", [scan["id"]], scan["type"],
                                     {"partially_pushed_down": False}, [{"role": "predicate", "root": pred}]))

    def amount(value):
        return f.lambda_(lambda _: f.call("Uint64", [f.expr("Atom", str(value))], None), None)

    sort = next(n for n in raw["operators"] if n["kind"] == "Sort")
    if fused:
        sort.update(kind="TopSort", expressions=[{"role": "limit", "root": amount(count)}])
    else:
        limit = f.op("limit", "Limit", [sort["id"]], sort["type"], {"phase": "Undefined"},
                     [{"role": "count", "root": amount(count)},
                      {"role": "offset", "root": amount(offset) if offset is not None else None}])
        raw["operators"].append(limit)
        raw["operators"][0]["children"] = [limit["id"]]
    return raw


def partition_pair(grouped=True, function="sum"):
    raw = pipeline()
    root, scan, window, sort = raw["operators"]
    frame = window["fields"]["frame"]
    frame.update(begin="UnboundedPreceding", begin_value=0, end="UnboundedFollowing")
    if not grouped:
        window["fields"]["partition"] = []
    window["fields"]["functions"][0]["function"] = function
    source = {"0": ("Int64", False), "1": ("Int64", True), "3": ("Int64", True)}
    values = {"2": ("Double" if function == "avg" else "Int64", True), "5": ("Int64", True)}
    window["type"] = sort["type"] = row_type(source | values)
    right = {"6": source["0"], "7": source["1"], "8": source["3"]}
    raw["registry"].extend({"id": key, "alias_hex": "", "column_hex": hx("port")} for key in right)
    after = copy.deepcopy(raw)
    root, scan, _, sort = after["operators"]
    rows = Fixture.op("o6", "Replicate", [scan["id"]], row_type(source), {"index": 0, "rebindings": []}, [])
    port = Fixture.op("o7", "Replicate", [scan["id"]], row_type(right), {
        "index": 1, "rebindings": [{"id": a, "value": b} for a, b in zip(source, right)]}, [])
    groups = ({"8": right["8"]} if grouped else {}) | values
    group = Fixture.op("o8", "Aggregate", ["o7"], row_type(groups), {
        "phase": "Undefined", "keys": ["8"] if grouped else [], "distinct_all": False, "pushed_to_olap": False,
        "traits": [{"input": "7", "output": out, "function": name, "distinct": False, "unwrap": False}
                   for out, name in (("2", function), ("5", "max"))]}, [])
    join = Fixture.op("o9", "Join", ["o6", "o8"], row_type(source | groups), {
        "join_kind": "Inner" if grouped else "Cross", "predicates": [], "preserve_input_order": False,
        "keys": [{"left": "3", "right": "8", "equal_nulls": True}] if grouped else []}, [])
    sort["children"] = ["o9"]
    sort["type"] = row_type(source | groups)
    after["operators"] = [root, scan, rows, port, group, join, sort]
    return raw, after


def floating_partition_pair(dtype, function):
    pair = partition_pair(function=function)
    for raw in pair:
        raw["catalog"]["tables"][0]["columns"][2]["type"] = dtype
        for node in raw["operators"]:
            if node["kind"] == "Window":
                node["fields"]["order"] = []
            if node["type"]:
                for field in node["type"]["item"]["items"]:
                    if field["name_hex"] in (hx("3"), hx("8")):
                        field["type"] = data_type(dtype, True)
    return pair


def decimal_pair(dtype="Decimal(9,3)"):
    before, after = partition_pair()
    for raw in (before, after):
        raw["catalog"]["tables"][0]["columns"][1]["type"] = dtype
        for node in raw["operators"]:
            if node["kind"] == "Window":
                node["fields"]["order"] = []
                node["fields"]["functions"].pop()
            if node["kind"] == "Aggregate":
                node["fields"]["traits"].pop()
            if not node["type"]:
                continue
            fields = node["type"]["item"]["items"]
            fields[:] = [f for f in fields if f["name_hex"] != hx("5")]
            for field in fields:
                if field["name_hex"] in (hx("1"), hx("7")):
                    field["type"] = data_type(dtype, True)
                elif field["name_hex"] == hx("2"):
                    field["type"] = data_type("Decimal(35,3)", True)
    return before, after


def assign_join(raw):
    raw["logical_complete"] = False
    raw["join_settings"] = {"use_block_hash_join": True}
    raw["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
    join = next(n for n in raw["operators"] if n["kind"] == "Join")
    join.update(complete=False, physical_properties_present=True, unstaged_properties={"join_algo": 3})
    return raw


def count_pipeline(*, assigned=True):
    _, raw = partition_pair()
    root, _, _, _, group, join, sort = raw["operators"]
    raw["registry"].append({"id": "9", "alias_hex": "", "column_hex": hx("count")})
    first, second = group["fields"]["traits"]
    first["function"] = second["function"] = "count"
    for node in group, join, sort:
        for field in node["type"]["item"]["items"]:
            if field["name_hex"] in (hx("2"), hx("5")):
                field["type"] = data_type("Uint64")
    sort["type"]["item"]["items"].append({"name_hex": hx("9"), "type": data_type("Uint64")})
    root["fields"]["columns"][1]["id"] = "9"
    window = Fixture.op("w", "Window", [join["id"]], sort["type"], {
        "partition": ["3"], "order": [{"column": "0", "ascending": True, "nulls_first": True}],
        "frame": {"type": "Rows", "begin": "Preceding", "begin_value": 1, "end": "CurrentRow", "end_value": 0},
        "functions": [{"output": "9", "kind": "Aggregate", "function": "count", "arguments": ["1"]}]}, [])
    raw["operators"].insert(-1, window)
    sort["children"] = ["w"]
    raw["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
    return assign_join(raw) if assigned else raw


def private_scans(raw):
    """Give the two sides separate reads, as in the input to join assignment."""
    root, scan, rows, port, group, join, sort = raw["operators"]
    other = copy.deepcopy(scan)
    other.update(id=port["id"], type=port["type"])
    for column, binding in zip(other["fields"]["columns"], port["fields"]["rebindings"]):
        column["id"] = binding["value"]
        entry = next(r for r in raw["registry"] if r["id"] == column["id"])
        entry["column_hex"] = column["column_hex"]
    join["children"][0] = scan["id"]
    raw["operators"] = [root, scan, other, group, join, sort]
    raw["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
    return raw


def staged_partition(dtype, function):
    """Two reads and a split reduction reattached by a floating peer comparison."""
    from rbo_verifier.ir import Stage, StageEdge, StageGraph, StageOutput

    def stage(name, ids, inputs=(), storage=None):
        return Stage(name, tuple(ids), tuple(inputs), (StageOutput(0, ids[-1]),), storage)

    initial, expanded = (Lowerer(raw).run(parsed=True) for raw in floating_partition_pair(dtype, function))
    scan, rows, copy, group, join, sort, root = expanded.plan.nodes
    partial = replace(group, id="partial", phase="intermediate",
                      aggregates=tuple(replace(t, output=t.output + "p") for t in group.aggregates))
    final = replace(group, phase="final", input=partial.id,
                    aggregates=tuple(replace(t, input=t.output + "p") for t in group.aggregates))
    scan = replace(scan, storage="column")
    initial = replace(initial, plan=replace(initial.plan, nodes=(scan, *initial.plan.nodes[1:])))
    second = replace(scan, id="second")
    copy = replace(copy, input=second.id)
    sort = replace(sort, phase="intermediate")
    stages = (stage("input", (second.id, copy.id, partial.id), storage="column"),
              stage("groups", (final.id,), (partial.id,)),
              stage("read", (scan.id, rows.id), storage="column"),
              stage("attach", (join.id, sort.id), (rows.id, group.id)),
              stage("result", (root.id,), (sort.id,)))
    edges = (StageEdge("key", "input", "groups", 0, 0, 0, "hash_shuffle", group.keys, "HashV2", False),
             StageEdge("probe", "read", "attach", 0, 0, 0, "map"),
             StageEdge("matches", "groups", "attach", 0, 0, 1, "broadcast"),
             StageEdge("ordered", "attach", "result", 0, 0, 0, "merge", order=sort.order))
    plan = replace(expanded.plan, nodes=(second, copy, partial, final, scan, rows, join, sort, root))
    graph = StageGraph("result", stages, edges, native_block_joins=frozenset({join.id}))
    return initial, replace(expanded, plan=plan, stage_graph=graph)


class FloatingPartitionTest(unittest.TestCase):
    @staticmethod
    def check(left, right, bound=10**18, **options):
        before, after = (Lowerer(raw).run(parsed=True) for raw in (left, right))
        return build_transformation_pair_problem(before, after, bound, observation_snapshot=before, **options)

    def test_partition_expansion_checks_the_complete_peer_relation(self):
        for dtype in ("Float", "Double"):
            for fn in ("sum", "min", "max"):
                with self.subTest(dtype=dtype, fn=fn):
                    before, after = floating_partition_pair(dtype, fn)
                    checked = self.check(before, after, structural_only=True)
                    self.assertEqual(checked.proof_method, "logical_bag_congruence")
                    after["operators"][-2]["fields"]["keys"][0]["equal_nulls"] = False
                    self.assertIsNone(self.check(before, after, structural_only=True))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_a_group_representative_cannot_replace_the_original_key(self):
        for dtype, first, second in (
            ("Float", "80000000", "00000000"),
            ("Double", "7ff8000000000001", "fff8000000000002"),
        ):
            before, after = floating_partition_pair(dtype, "sum")
            for raw in (before, after):
                raw["operators"][0]["fields"]["columns"][1]["id"] = "3"
            self.assertIsNotNone(self.check(before, after, structural_only=True))
            after["operators"][0]["fields"]["columns"][1]["id"] = "8"
            self.assertIsNone(self.check(before, after, structural_only=True))
            problem = self.check(before, after, 2, explicit_rows=True)
            rows = [{"k": i, "x": 1, "y": {"bits": value}} for i, value in enumerate((first, second))]
            result = replay_input(problem, SOLVER, {"T": rows}, timeout_ms=10000)
            self.assertEqual(result.status, "COUNTEREXAMPLE")

    def test_hidden_sort_key_also_observes_the_partition_representative(self):
        before, after = floating_partition_pair("Double", "min")
        for raw in (before, after):
            raw["operators"][-1]["fields"]["order"][0]["column"] = "3"
        self.assertIsNotNone(self.check(before, after, structural_only=True))
        after["operators"][-1]["fields"]["order"][0]["column"] = "8"
        self.assertIsNone(self.check(before, after, structural_only=True))

    def test_partial_reductions_keep_the_complete_partition_and_hidden_representative(self):
        for dtype in ("Float", "Double"):
            for fn in ("sum", "min", "max"):
                with self.subTest(dtype=dtype, fn=fn):
                    left, right = staged_partition(dtype, fn)

                    def check(after):
                        return build_problem(left, after, 10**18, 5000, use_physical_congruence=True, structural_only=True)

                    self.assertEqual(check(right).proof_method, "physical_plan_congruence")
                    nodes = right.plan.nodes
                    join = nodes[-3]
                    broken = replace(join, predicate=replace(join.predicate, null_safe=False))
                    self.assertIsNone(check(replace(right, plan=replace(
                        right.plan, nodes=(*nodes[:-3], broken, *nodes[-2:])))))
                    graph = right.stage_graph
                    # Routing the incoming partial by its sum can split a partition.
                    key = replace(graph.edges[0], keys=("2p",))
                    self.assertIsNone(check(replace(right, stage_graph=replace(graph, edges=(key, *graph.edges[1:])))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_null_partition_survives_the_staged_lookup(self):
        left, right = staged_partition("Float", "sum")
        nodes = right.plan.nodes
        join = nodes[-3]
        broken = replace(join, predicate=replace(join.predicate, null_safe=False))
        bad = replace(right, plan=replace(right.plan, nodes=(*nodes[:-3], broken, *nodes[-2:])))
        problem = build_problem(left, bad, 1, 5000, explicit_rows=True)
        seed = {"T": [{"k": 10, "x": 5, "y": None}]}
        self.assertEqual(replay_input(problem, SOLVER, seed, timeout_ms=5000).status, "COUNTEREXAMPLE")


class GroupedJoinReplayTest(unittest.TestCase):
    @staticmethod
    def check(left, right, bound=10**18, **options):
        before = Lowerer(left).run(parsed=True)
        boundary = Lowerer(right).run(parsed=True, allow_native_context=True)
        return build_transformation_pair_problem(
            before, boundary.snapshot, bound, observation_snapshot=before,
            required_native_context=native_context_requirement(boundary, bound), native_boundaries=(boundary,), **options)

    def test_unordered_whole_partition_extrema_lower_without_explicit_rows(self):
        for fn in ("min", "max"):
            for nullable in (False, True):
                f = Fixture(nullable)
                window = f.wrap("Window", {**f.scope, "2": ("Int32", nullable)}, {
                    "frame": {"type": "Rows", "begin": "UnboundedPreceding", "begin_value": 0,
                              "end": "UnboundedFollowing", "end_value": 0},
                    "partition": ["0"], "order": [],
                    "functions": [{"output": "2", "kind": "Aggregate", "function": fn, "arguments": ["1"]}],
                })
                f.raw["operators"][0]["fields"]["columns"][1]["id"] = "2"
                regular = Lowerer(f.raw).run(parsed=True)
                self.assertEqual(regular, Lowerer(f.raw, explicit_rows=True).run(parsed=True))
                self.assertEqual(regular.plan.node_map()[window["id"]].columns[-1].expression.kind, "window_" + fn)

    def test_exact_same_reduction_can_be_replayed_before_both_join_algorithms(self):
        for raw in (partition_pair(function="avg")[1], decimal_pair("Decimal(22,3)")[1]):
            left = private_scans(raw)
            for algorithm in (3, 4):
                right = assign_join(copy.deepcopy(left))
                right["operators"][-2]["unstaged_properties"]["join_algo"] = algorithm
                self.assertEqual(self.check(left, right).proof_method, "native_grouped_join_congruence")
                with self.assertRaisesRegex(VerificationError, "native contexts differ"):
                    self.check(left, right, 2**64)
                with self.assertRaisesRegex(VerificationError, "contextual proof"):
                    self.check(left, right, explicit_rows=True)

    def test_replay_preserves_the_complete_group_and_observation(self):
        for fault in ("argument", "trait", "key", "nulls", "direction", "block", "result", "order"):
            with self.subTest(fault=fault):
                left = private_scans(partition_pair(function="avg")[1])
                right = assign_join(copy.deepcopy(left))
                root, _, _, group, join, sort = right["operators"]
                if fault == "argument":
                    group["fields"]["traits"][0]["input"] = "8"
                elif fault == "trait":
                    group["fields"]["traits"][1]["function"] = "min"
                elif fault == "key":
                    join["fields"]["keys"][0]["left"] = "1"
                elif fault == "nulls":
                    join["fields"]["keys"][0]["equal_nulls"] = False
                elif fault == "direction":
                    sort["fields"]["order"][0]["ascending"] = False
                elif fault == "block":
                    right["join_settings"]["use_block_hash_join"] = False
                elif fault == "result":
                    # Preserve the schema while switching the observed value.
                    left["operators"][0]["fields"]["columns"][0]["id"] = "1"
                    root["fields"]["columns"][0]["id"] = "3"
                else:
                    # Even identical plans need a separate argument for ties.
                    left["operators"][-1]["fields"]["order"][0]["column"] = "1"
                    sort["fields"]["order"][0]["column"] = "1"
                with self.assertRaisesRegex(VerificationError, "native contexts differ"):
                    self.check(left, right)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_native_command_distinguishes_expansion_from_assignment(self):
        original, expanded = partition_pair(function="avg")
        left = private_scans(expanded)
        original["catalog"] = copy.deepcopy(left["catalog"])
        right = assign_join(copy.deepcopy(left))
        # Remove one unused read field on each side.
        for read, name in zip(right["operators"][1:3], ("1", "6")):
            read["fields"]["columns"] = [c for c in read["fields"]["columns"] if c["id"] != name]
            items = read["type"]["item"]["items"]
            items[:] = [f for f in items if f["name_hex"] != hx(name)]
        columns = right["operators"][-2]["type"]["item"]["items"]
        columns[:] = [f for f in columns if f["name_hex"] != hx("1")]
        right["operators"][-1]["type"] = right["operators"][-2]["type"]
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / s for s in ("initial", "before", "after")]
            for p, raw in zip(paths, (original, left, right)):
                p.write_text(json.dumps(raw))

            def check(a, b):
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    main(["verify", str(paths[a]), str(paths[b]), "--observation", str(paths[0]),
                          "--solver", SOLVER, "--rows", str(10**18)])
                return json.loads(stream.getvalue())

            self.assertIn("may round differently", check(0, 1)["reason"])
            for pair in ((1, 2), (2, 1)):
                self.assertEqual(check(*pair).get("proof_method"), "native_grouped_join_congruence")


class AssignedWindowTest(unittest.TestCase):
    def test_count_frame_requires_identifiable_positions_only_for_rows(self):
        for frame, key, expected in (("Rows", "0", True), ("Rows", "1", False),
                                     ("Range", "1", True), ("Groups", "0", False)):
            with self.subTest(frame=frame, key=key):
                original, assigned = count_pipeline(assigned=False), count_pipeline()
                for plan in original, assigned:
                    window = plan["operators"][-2]["fields"]
                    window["frame"]["type"] = frame
                    window["order"][0]["column"] = key
                left, right = program(original), program(assigned)
                self.assertIsNotNone(left)
                if expected:
                    args = {"observation_snapshot": left.observation}
                    proof = build_transformation_pair_problem(left, right, 2**64 - 1, **args)
                    self.assertEqual(proof.proof_method, "native_window_count_order")
                    with self.assertRaisesRegex(VerificationError, "count may overflow"):
                        build_transformation_pair_problem(left, right, 2**64, **args)
                else:
                    self.assertIsNone(right)

    def test_order_proof_cannot_ignore_routing_or_catalog_faults(self):
        for fault in ("block", "algorithm", "shuffle", "missing", "nulls", "outer", "ties", "nullable",
                      "catalog", "column", "function"):
            with self.subTest(fault=fault):
                raw = count_pipeline()
                join, window, sort = raw["operators"][-3:]
                table = raw["catalog"]["tables"][0]
                if fault == "block":
                    raw["join_settings"]["use_block_hash_join"] = False
                elif fault == "algorithm":
                    join["unstaged_properties"]["join_algo"] = 2
                elif fault == "shuffle":
                    join["unstaged_properties"].update(join_algo=4, right_shuffle_by=[])
                elif fault == "missing":
                    table["unique_keys"] = []
                elif fault == "nulls":
                    join["fields"]["keys"][0]["equal_nulls"] = False
                elif fault == "outer":
                    join["fields"]["join_kind"] = "Left"
                elif fault in ("ties", "nullable"):
                    sort["fields"]["order"][0]["column"] = "1"
                    if fault == "nullable":
                        table["unique_keys"].append({"columns": ["x"], "nulls_distinct": True})
                elif fault == "catalog":
                    table["unique_keys"].append({"columns": ["absent"], "nulls_distinct": False})
                elif fault == "column":
                    table["columns"].append(table["columns"][0])
                else:
                    window["fields"]["functions"][0].update(kind="Native", function="rownumber", arguments=[])
                self.assertIsNone(program(raw))

    def test_sort_ties_fix_only_matched_columns_and_unique_payloads(self):
        # The sort fixes left.y. Its matched right.y must be identical.
        # The right input has one group per y, so that fixes its SUM too.
        raw = assign_join(partition_pair()[1])
        root, *_, join, sort = raw["operators"]
        sort["fields"]["order"][0]["column"] = "3"
        root["fields"]["columns"][0]["id"] = "8"
        lower(raw)
        join["fields"]["join_kind"] = "Left"
        with self.assertRaisesRegex(AdapterError, "visible result"):
            lower(raw)
        join["fields"]["join_kind"] = "Inner"
        root["fields"]["columns"][0]["id"] = "1"
        with self.assertRaisesRegex(AdapterError, "visible result"):
            lower(raw)

    def test_reduction_limits_and_payload_use_are_checked_independently(self):
        for source, limit in ((partition_pair(function="avg")[1], 2), (decimal_pair()[1], 2**64 - 1),
                              (decimal_pair("Decimal(22,3)")[1], 10**13)):
            with self.subTest(limit=limit):
                raw = assign_join(source)
                boundary = Lowerer(raw).run(parsed=True, allow_native_context=True)
                self.assertIsNone(native_context_requirement(boundary, limit))
                self.assertIn("scalar carrier", native_context_requirement(boundary, limit + 1))
                raw["operators"][-1]["fields"]["order"][0]["column"] = "2"
                with self.assertRaisesRegex(AdapterError, "scalar carrier"):
                    lower(raw)

    def test_division_still_requires_total_operands(self):
        from native_adapter.cbo import _total_value
        from rbo_verifier.ir import Expr

        x = Expr("column", column="x")
        zero = Expr("literal", result_type="Int64", value=0)
        self.assertTrue(_total_value(Expr("div", (x, zero), result_type="Int64")))
        self.assertFalse(_total_value(Expr("div", (x, zero), result_type="Double")))
        self.assertFalse(_total_value(Expr("div", (Expr("unwrap", (x,)), zero), result_type="Int64")))

    def test_pruning_a_scalar_product_rechecks_the_downstream_reduction(self):
        from native_adapter.window_partition import _pruned_scalars
        from rbo_verifier.ir import NativePartitionStep, NativeWindowProgram

        observed = program(partition_pair(grouped=False)[1])
        scan, scalar, sort, result = observed.steps
        unit = ("unit_product",)
        self.assertEqual(_pruned_scalars((scan, scalar), (scan, unit)), (1,))
        avg = NativePartitionStep((), (("avg", ("stored", "x", ("Int64", True)), ("Int64", True)),), None)
        for step in (avg, program(partition_pair()[1]).steps[1], program(partition_pair(False)[0]).steps[1]):
            with self.assertRaises(AdapterError):
                _pruned_scalars((scan, step), (scan, unit))
        with self.assertRaises(AdapterError):
            _pruned_scalars((scan, scalar), (scan,))
        pruned = NativePartitionStep((), avg.calls, None, (1,))
        a, b = [NativeWindowProgram(observed.observation, (scan, scalar, s, sort, result)) for s in (avg, pruned)]
        args = {"observation_snapshot": observed.observation}
        self.assertEqual(build_transformation_pair_problem(a, b, 2, **args).proof_method,
                         "native_scalar_product_pruning")
        with self.assertRaisesRegex(VerificationError, "may round differently"):
            build_transformation_pair_problem(a, b, 3, **args)


class ExplicitWindowTest(unittest.TestCase):
    def test_computed_order_uses_general_frames_when_the_compact_program_declines(self):
        raw = pipeline(computed_order=True)
        self.assertIsNone(program(raw))
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "window.json"

            def decode():
                path.write_text(json.dumps(raw))
                return load_for_verification(path, allow_native_context=True)[0]

            left = decode()
            self.assertEqual(left, self.lower(raw))
            proof = build_transformation_pair_problem(left, left, 10**18, observation_snapshot=left)
            self.assertEqual(proof.proof_method, "logical_bag_congruence")
            fields = next(n["fields"] for n in raw["operators"] if n["kind"] == "Window")
            fields["order"][0].update(ascending=False, nulls_first=False)
            right = decode()
            self.assertIsNone(build_transformation_pair_problem(
                left, right, 10**18, observation_snapshot=left, structural_only=True))
            if SOLVER:
                problem = build_transformation_pair_problem(left, right, 2, observation_snapshot=left)
                self.assertEqual(solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")
            fields["frame"]["begin_value"] = 1 << 64
            with self.assertRaisesRegex(SnapshotError, "invalid window frame bound"):
                decode()

    def test_native_endpoint_keeps_stages_and_checks_general_frames(self):
        raw = pipeline()
        scan = Lowerer(raw, explicit_rows=True).run()["plan"]["nodes"][0]
        raw.update(stage_graph_present=True, logical_complete=False)
        raw["stage_graph"]["stage_ids"] = [5]
        for operator in raw["operators"]:
            operator["complete"] = False
            if operator["kind"] != "Root":
                operator.update(stage_id=5, physical_properties_present=True)
        stage = {"id": "s0", "inputs": [], "nodes": ["o2", "o3", "o4", "o0"],
                 "outputs": [{"index": 0, "node": "o0"}], "source_storage": "row"}
        raw["execution"] = {"reads": {"o2": scan}, "graph": {
            "assumptions": [], "root_stage": "s0", "stages": [stage], "edges": []}}
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "window.json"
            path.write_text(json.dumps(raw))
            plan, _ = load_for_verification(path, endpoint=True)
            self.assertEqual(plan.stage_graph.stages[0].nodes, ("o2", "o3", "o4", "o0"))
            window = plan.plan.node_map()["o3"]
            self.assertTrue(window.logical_window)
            self.assertEqual([c.expression.kind for c in window.columns[-2:]], ["window_frame_sum", "window_frame_max"])
            raw["operators"][2]["fields"]["frame"]["begin_value"] = 1 << 64
            path.write_text(json.dumps(raw))
            with self.assertRaisesRegex(SnapshotError, "invalid window frame bound"):
                load_for_verification(path, endpoint=True)

    def test_integer_abs_order_retains_large_bound_rank_proof(self):
        def ranking(absolute):
            f = Fixture(nullable=True)
            f.raw = f.drop_filter()
            f.expressions = f.raw["expressions"]
            f.raw["registry"].append({"id": "3", "alias_hex": "", "column_hex": hx("number")})
            dtype = data_type("Int32", True)

            def sort_key(row):
                x = f.member(row, "1")
                return f.call("Abs", [x], dtype) if absolute else x

            expr = f.lambda_(sort_key, dtype)
            f.scope["2"] = f.scope["1"]
            f.wrap("Map", f.scope, {"need_to_push": False, "definitions": [{"output": "2", "expression": expr}]})
            f.scope["3"] = ("Uint64", False)
            f.wrap("Window", f.scope, {
                "frame": {"type": "Range", "begin": "UnboundedPreceding", "begin_value": 0,
                          "end": "CurrentRow", "end_value": 0},
                "order": [{"column": c, "ascending": True, "nulls_first": True} for c in ("2", "0")],
                "partition": [],
                "functions": [{"kind": "Native", "function": "rownumber", "output": "3", "arguments": []}],
            })
            f.raw["operators"][0]["fields"]["columns"][1]["id"] = "3"
            return f.raw

        original = ranking(True)
        changed = copy.deepcopy(original)
        changed["operators"][-1]["type"] = None
        left, right = (Lowerer(plan).run(parsed=True) for plan in (original, changed))
        proof = build_transformation_pair_problem(left, right, 10**18, observation_snapshot=left)
        self.assertEqual(proof.proof_method, "logical_bag_congruence")
        signed = Lowerer(ranking(False)).run(parsed=True)
        self.assertIsNone(build_transformation_pair_problem(
            left, signed, 10**18, observation_snapshot=left, structural_only=True))
        if SOLVER:
            self.assertEqual(self.compare(original, ranking(False))[1].status, "COUNTEREXAMPLE")

    @staticmethod
    def lower(raw):
        return Lowerer(raw, explicit_rows=True).run(parsed=True, allow_native_context=True)

    def compare(self, original, expanded, rows=2, **limits):
        from rbo_verifier.bounds import resolve_table_bounds

        before, after = map(self.lower, (original, expanded))
        bound = resolve_table_bounds(rows, [], before.tables, **limits)
        problem = build_transformation_pair_problem(
            before, after, bound, 10000, observation_snapshot=before, explicit_rows=True)
        self.assertIsNone(problem.proof_method)
        return problem, solve(problem, SOLVER, bound, 10000)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_integer_reductions_and_dropped_null_partitions(self):
        for function in ("sum", "min", "max"):
            with self.subTest(function=function):
                before, after = partition_pair(function=function)
                self.assertEqual(self.compare(before, after)[1].status, "VERIFIED_BOUNDED")
                after["operators"][-2]["fields"]["keys"][0]["equal_nulls"] = False
                _, result = self.compare(before, after)
                self.assertEqual(result.status, "COUNTEREXAMPLE")
                self.assertIsNotNone(result.witness)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_integer_avg_observes_both_window_and_group_before_join(self):
        before, after = partition_pair(function="avg")
        for raw in before, after:
            raw["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
        problem, result = self.compare(before, after)
        self.assertEqual(result.status, "VERIFIED_BOUNDED")
        self.assertCountEqual([e.name.split(":")[0] for e in problem.soundness_exclusions], ["before", "after"])
        _, result = self.compare(before, after, 3)
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIn("may round differently", result.reason)
        for limits in ({"integer_ranges": ["T.x=-7..7"]}, {"key_row_bounds": ["T:y=2"]}):
            with self.subTest(limits=limits):
                self.assertEqual(self.compare(before, after, 3, **limits)[1].status, "VERIFIED_BOUNDED")
        after["operators"][-2]["fields"]["keys"][0]["equal_nulls"] = False
        _, result = self.compare(before, after)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness_method, "disjoint_outcomes")
        # The rewritten inner join drops the NULL partition for every AVG result.
        self.assertTrue(any(row["y"] is None for row in result.witness["T"]))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_ordered_count_observes_frame_offsets(self):
        for kind in ("Rows", "Range"):
            with self.subTest(kind=kind):
                before = count_pipeline(assigned=False)
                before["operators"][-2]["fields"]["frame"]["type"] = kind
                after = copy.deepcopy(before)
                after["operators"][-2]["fields"]["frame"]["begin_value"] = 0
                self.assertEqual(self.compare(before, after)[1].status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_moving_sum_detects_changed_extent_and_numeric_gaps(self):
        before = pipeline()
        before["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
        self.assertEqual(self.compare(before, before)[1].status, "VERIFIED_BOUNDED")
        for change in ({"begin_value": 0}, {"type": "Range"}, {"end": "Preceding", "end_value": 1}):
            with self.subTest(change=change):
                after = copy.deepcopy(before)
                after["operators"][-2]["fields"]["frame"].update(change)
                self.assertEqual(self.compare(before, after)[1].status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_moving_average_checks_rounding_on_selected_inputs(self):
        raw, _ = partition_pair(function="avg")
        raw["operators"][-2]["fields"]["frame"].update(begin="Preceding", begin_value=2, end="CurrentRow")
        raw["catalog"]["tables"][0]["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
        self.assertEqual(self.compare(raw, raw)[1].status, "VERIFIED_BOUNDED")
        _, result = self.compare(raw, raw, 3)
        self.assertEqual(result.status, "UNKNOWN")
        self.assertIn("may round differently", result.reason)
        limited = self.compare(raw, raw, 3, integer_ranges=["T.x=-7..7"])[1]
        self.assertEqual(limited.status, "VERIFIED_BOUNDED")
        raw["operators"][-2]["fields"]["frame"]["begin_value"] = 1
        self.assertEqual(self.compare(raw, raw, 3)[1].status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_double_range_current_row_uses_peer_groups(self):
        raw = pipeline()
        table = raw["catalog"]["tables"][0]
        table["unique_keys"] = [{"columns": ["k"], "nulls_distinct": False}]
        table["columns"][2]["type"] = "Double"
        for node in raw["operators"][1:]:
            for field in node["type"]["item"]["items"]:
                if field["name_hex"] == hx("3"):
                    field["type"] = data_type("Double", True)
        fields = raw["operators"][-2]["fields"]
        fields["partition"] = []
        fields["order"][0]["column"] = "3"
        fields["frame"].update(type="Range", begin="CurrentRow", begin_value=0, end="CurrentRow")
        self.assertEqual(self.compare(raw, raw)[1].status, "VERIFIED_BOUNDED")
        other = copy.deepcopy(raw)
        other["operators"][-2]["fields"]["frame"]["begin"] = "UnboundedPreceding"
        _, verdict = self.compare(raw, other)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE")
        self.assertEqual(verdict.witness_method, "disjoint_outcomes")

        def order(row):
            if row["y"] is None:
                return (0,)
            value, = struct.unpack(">d", bytes.fromhex(row["y"]["bits"]))
            return (2,) if math.isnan(value) else (1, value)

        # A prefix can differ from the peer group only when the two rows
        # are ordered strictly and the earlier row changes the later SUM.
        first, last = sorted(verdict.witness["T"], key=order)
        self.assertLess(order(first), order(last))
        self.assertIsNotNone(first["x"])
        self.assertTrue(first["x"] != 0 or last["x"] is None)

    def test_join_assignment_needs_unique_positions_only_for_rows(self):
        raw = count_pipeline()
        fields = raw["operators"][-2]["fields"]
        fields["order"][0]["column"] = "1"
        self.assertIn("unreviewed evaluation", native_context_requirement(self.lower(raw), 2))
        fields["frame"]["type"] = "Range"
        self.assertIsInstance(self.lower(raw), Snapshot)

    def test_reject_unmodeled_count_frames(self):
        for changes in ({"begin_value": -1}, {"end": "Preceding", "end_value": 2}, {"begin_value": 1 << 63},
                        {"type": "Range", "begin_value": 1 << 31}, {"type": "Groups"}):
            with self.subTest(changes=changes):
                raw = count_pipeline(assigned=False)
                raw["operators"][-2]["fields"]["frame"].update(changes)
                with self.assertRaises((AdapterError, SnapshotError)):
                    self.lower(raw)
        raw = count_pipeline(assigned=False)
        fields = raw["operators"][-2]["fields"]
        fields["frame"]["type"] = "Range"
        fields["order"].append(dict(fields["order"][0], column="1"))
        with self.assertRaisesRegex((AdapterError, SnapshotError), "single integer or Double order key"):
            self.lower(raw)


class PartitionExpansionTest(unittest.TestCase):
    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_numeric_limit_rechecks_the_whole_window_and_replays_its_bounds(self):
        with tempfile.TemporaryDirectory() as tmp:
            left, right = (Path(tmp) / s for s in ("before", "after"))

            def check(*limits):
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    code = main(["verify", str(left), str(right), "--observation", str(left),
                                 "--solver", SOLVER, *limits])
                return code, json.loads(stream.getvalue())

            for grouped, kind, expected in ((True, "key_rows", "--max-key-rows=T:y=2"),
                                            (False, "table_rows", "--table-rows=T=2")):
                before, after = partition_pair(grouped=grouped, function="avg")
                left.write_text(json.dumps(filtered_top(before)))
                right.write_text(json.dumps(filtered_top(copy.deepcopy(after), fused=True)))
                bound = "--rows=1000000000000000000"
                code, result = check(bound)
                self.assertEqual((code, result["status"]), (2, "UNKNOWN"))
                self.assertNotIn("proof_method", result)
                proof = result["restricted_proofs"][kind]
                self.assertEqual(proof["replay_bounds"], [bound, expected])
                code, replay = check(*proof["replay_bounds"])
                self.assertEqual((code, replay["status"]), (0, "VERIFIED_BOUNDED"))
                self.assertEqual(replay["proof_method"], "native_partition_expansion")
                code, wider = check(bound, expected[:-1] + "3")
                self.assertEqual((code, wider["status"]), (2, "UNKNOWN"))
                self.assertEqual(wider["restricted_proofs"][kind], proof)
                # The numerical check runs before the terminal sort comparison.
                # A smaller partition cannot repair a different prefix.
                right.write_text(json.dumps(filtered_top(after, fused=True, count=2)))
                code, changed = check(bound)
                self.assertEqual(code, 2)
                self.assertNotIn("restricted_proofs", changed)

    def test_partition_cap_applies_to_expansion_and_join_assignment(self):
        from rbo_verifier.bounds import resolve_table_bounds

        original, expanded = partition_pair(function="avg")
        before, after = program(original), program(expanded)
        boundary = Lowerer(assign_join(expanded)).run(parsed=True, allow_native_context=True)
        for key, accepted in (("y=2", True), ("y=3", False), ("x=2", False), ("x,y=2", False)):
            with self.subTest(key=key):
                bound = resolve_table_bounds(10**18, [], before.tables, key_row_bounds=[f"T:{key}"])
                self.assertEqual(native_context_requirement(boundary, bound) is None, accepted)
                args = {"observation_snapshot": before.observation}
                if accepted:
                    proof = build_transformation_pair_problem(before, after, bound, **args)
                    self.assertEqual(proof.proof_method, "native_partition_expansion")
                else:
                    with self.assertRaisesRegex(VerificationError, "may round differently"):
                        build_transformation_pair_problem(before, after, bound, **args)

    def test_per_key_limit_cannot_bound_a_global_reduction(self):
        from rbo_verifier.bounds import resolve_table_bounds

        a, b = map(program, partition_pair(grouped=False, function="avg"))
        bound = resolve_table_bounds(10**18, [], a.tables, key_row_bounds=["T:y=1"])
        with self.assertRaisesRegex(VerificationError, "may round differently"):
            build_transformation_pair_problem(a, b, bound, observation_snapshot=a.observation)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_expanded_scalar_replay_only_after_the_row_budget_runs_out(self):
        # Both plans are ordinary joins. Reversing the scalar product
        # preserves one partner and every projected value.
        original, left = partition_pair(grouped=False)
        right = copy.deepcopy(left)
        right["operators"][-2]["children"].reverse()
        with tempfile.TemporaryDirectory() as tmp:
            a, b, observation = (Path(tmp) / s for s in ("before", "after", "original"))
            observation.write_text(json.dumps(original))
            a.write_text(json.dumps(left))

            def check(bound, *flags):
                b.write_text(json.dumps(right))
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    main(["verify", str(a), str(b), "--observation", str(observation), "--solver", SOLVER,
                          "--rows", str(bound), *flags])
                return json.loads(stream.getvalue())

            self.assertEqual(check(2)["proof_method"], "smt")
            self.assertEqual(check(10**18)["proof_method"], "native_window_congruence")
            self.assertIn("candidate rows", check(10**18, "--explicit-rows")["reason"])
            right["operators"][-3]["fields"]["traits"][0]["function"] = "min"
            mismatch = check(10**18)
            self.assertEqual((mismatch["status"], mismatch["witness_row_bound"]), ("COUNTEREXAMPLE", 2))
            self.assertTrue(mismatch["witness"]["T"])
            self.assertEqual(check(2)["status"], "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_typed_partition_expansion_preserves_the_per_key_cap(self):
        before, after = decimal_pair("Decimal(22,3)")
        # Both plans have an explicit interpretation. The ordered native
        # proof can also bound the accumulator from the source key.
        with tempfile.TemporaryDirectory() as tmp:
            left, right, initial = (Path(tmp) / s for s in ("before", "after", "original"))
            left.write_text(json.dumps(before))
            initial.write_text(json.dumps(before, indent=2))

            def check(rows, *flags):
                right.write_text(json.dumps(after))
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    main(["verify", str(left), str(right), "--observation", str(initial), "--solver", SOLVER,
                          "--rows", str(rows), *flags])
                return json.loads(stream.getvalue())

            cap = ["--max-key-rows", "T:y=10000000000001"]
            self.assertEqual(check(10**18, *cap)["proof_method"], "native_partition_expansion")
            self.assertIn("accumulator", check(10**18, "--max-key-rows", "T:y=10000000000002")["reason"])
            self.assertIn("candidate rows", check(10**18, *cap, "--explicit-rows")["reason"])
            self.assertEqual(check(2, "--explicit-rows")["proof_method"], "smt")
            initial.write_bytes(left.read_bytes())
            self.assertEqual(check(10**18, *cap)["proof_method"], "native_partition_expansion")
            after["operators"][-2]["fields"]["keys"][0]["equal_nulls"] = False
            self.assertEqual(check(2)["status"], "COUNTEREXAMPLE")

    def test_second_decoding_cannot_use_different_bytes(self):
        from rbo_verifier.native_pair import _pinned_window
        from rbo_verifier.ir import SnapshotError

        def changed(path, *, window_program):
            return program(pipeline()), "modified"

        with self.assertRaisesRegex(SnapshotError, "bytes changed"):
            _pinned_window("plan", changed, "original")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_compare_structural_replay_to_independent_explicit_decimal_rows(self):
        # This subset has both a row interpreter and a replay proof.
        original, expanded = decimal_pair()
        left, right = program(original), program(expanded)
        replay = build_transformation_pair_problem(left, right, 2, observation_snapshot=left.observation)
        self.assertEqual(replay.proof_method, "native_partition_expansion")
        for equal_nulls, expected in ((True, "VERIFIED_BOUNDED"), (False, "COUNTEREXAMPLE")):
            expanded["operators"][-2]["fields"]["keys"][0]["equal_nulls"] = equal_nulls
            self.assertEqual(program(expanded) is not None, equal_nulls)
            a, b = (parse_snapshot(lower(raw)) for raw in (original, expanded))
            rows = build_transformation_pair_problem(a, b, 2, 10000, observation_snapshot=a, explicit_rows=True)
            self.assertIsNone(rows.proof_method)
            self.assertEqual(solve(rows, SOLVER, 2, 10000).status, expected)

    def test_global_join_can_have_the_scalar_on_either_side(self):
        before, after = partition_pair(grouped=False)
        after["operators"][-2]["children"].reverse()
        left, right = program(before), program(after)
        proof = build_transformation_pair_problem(left, right, 2, observation_snapshot=left.observation)
        self.assertEqual(proof.proof_method, "native_partition_expansion")

    def test_untyped_ordinary_avg_derives_result_but_partial_state_does_not(self):
        for grouped in (False, True):
            before, after = partition_pair(grouped=grouped, function="avg")
            annotated = program(after)
            self.assertIsNotNone(annotated)
            group = after["operators"][-3]
            group["type"] = None
            self.assertEqual(annotated, program(after))
            group["fields"]["phase"] = "Intermediate"
            self.assertIsNone(program(after))

    def test_empty_global_and_nullable_grouped_inputs(self):
        for grouped in (True, False):
            before, after = map(program, partition_pair(grouped))
            for bound in (0, 1, 2, 10**18):
                with self.subTest(grouped=grouped, bound=bound):
                    proof = build_transformation_pair_problem(before, after, bound, observation_snapshot=before.observation)
                    self.assertEqual(proof.proof_method, "native_partition_expansion")

    def test_cannot_drop_null_keys_or_change_the_partition(self):
        for fault in ("inner", "nulls", "key", "missing", "extra", "input", "port", "function",
                      "distinct", "unwrap", "frame", "type", "storage"):
            with self.subTest(fault=fault):
                before, after = partition_pair()
                window = before["operators"][2]["fields"]
                _, scan, rows, port, group, join, sort = after["operators"]
                pair = join["fields"]["keys"][0]
                trait = group["fields"]["traits"][0]
                if fault == "inner":
                    join["fields"]["join_kind"] = "Left"
                elif fault == "nulls":
                    pair["equal_nulls"] = False
                elif fault == "key":
                    pair["left"] = "1"
                elif fault == "missing":
                    join["fields"]["keys"] = []
                elif fault == "extra":
                    join["fields"]["keys"].append(pair)
                elif fault == "input":
                    trait["input"] = "8"
                elif fault == "port":
                    port["fields"]["rebindings"][1]["value"] = "8"
                    port["fields"]["rebindings"][2]["value"] = "7"
                elif fault == "function":
                    trait["function"] = "min"
                elif fault in ("distinct", "unwrap"):
                    trait[fault] = True
                elif fault == "frame":
                    window["frame"]["end"] = "CurrentRow"
                elif fault == "type":
                    group["type"] = row_type({"2": ("Int64", False), "5": ("Int64", True), "8": ("Int64", True)})
                else:
                    scan["fields"]["storage_type"] = 2
                left, right = program(before), program(after)
                if right is not None:
                    with self.assertRaises(VerificationError):
                        build_transformation_pair_problem(left, right, 2, observation_snapshot=left.observation)

    def test_unrestricted_integer_avg_can_round_even_when_hidden(self):
        raw, expanded = partition_pair(function="avg")
        for plan in (raw, expanded):
            plan["operators"][0]["fields"]["columns"][1]["id"] = "5"
        before, after = program(raw), program(expanded)
        args = {"observation_snapshot": before.observation}
        self.assertEqual(build_transformation_pair_problem(before, after, 2, **args).proof_method,
                         "native_partition_expansion")
        with self.assertRaisesRegex(VerificationError, "may round differently"):
            build_transformation_pair_problem(before, after, 3, **args)

    def test_decimal_and_interval_headroom_are_checked_before_discharge(self):
        from rbo_verifier.window_proof import _Partition, _check_reduction

        table = program(decimal_pair("Decimal(22,3)")[0]).tables[0]
        dtype = ("Decimal(22,3)", True)
        for name, argument, signature, maximum in (
                ("sum", ("stored", "x", dtype), dtype, 10**13 + 1),
                ("avg", ("stored", "x", dtype), dtype, 10**13 + 1),
                ("sum", ("literal", "Interval", 1_000_000), ("Interval", False), 10**29 - 1),
                ("sum", ("literal", "Interval", -1_000_000), ("Interval", False), 10**29 - 1),
                ("count", ("void",), ("Void", False), 2**64 - 1)):
            with self.subTest(name=name, argument=argument):
                _check_reduction(name, argument, signature, _Partition(table, maximum, frozenset(), ()))
                with self.assertRaises(ValueError):
                    _check_reduction(name, argument, signature, _Partition(table, maximum + 1, frozenset(), ()))

    def test_stored_limits_apply_to_the_exact_reduction_argument(self):
        from rbo_verifier.bounds import resolve_table_bounds

        for spec, success in (("x=0..4503599627370496", True), ("x=-4503599627370497..0", False),
                              ("y=0..1", False)):
            a, b = map(program, partition_pair(function="avg"))
            domain = resolve_table_bounds(10**18, [], a.tables, [f"T.{spec}"], key_row_bounds=["T:y=3"])
            with self.subTest(spec=spec):
                if success:
                    proof = build_transformation_pair_problem(a, b, domain, observation_snapshot=a.observation)
                    self.assertEqual(proof.proof_method, "native_partition_expansion")
                else:
                    with self.assertRaisesRegex(VerificationError, "may round differently"):
                        build_transformation_pair_problem(a, b, domain, observation_snapshot=a.observation)

        a, b = map(program, decimal_pair("Decimal(22,3)"))
        for cap in (10**35 - 1, 10**35):
            domain = resolve_table_bounds(10**18, [], a.tables, decimal_abs_sums=[f"T.x={cap}"])
            if cap < 10**35:
                proof = build_transformation_pair_problem(a, b, domain, observation_snapshot=a.observation)
                self.assertEqual(proof.proof_method, "native_partition_expansion")
            else:
                with self.assertRaisesRegex(VerificationError, "Decimal reduction may overflow"):
                    build_transformation_pair_problem(a, b, domain, observation_snapshot=a.observation)

    def test_avg_of_sums_counts_all_contributing_rows(self):
        from rbo_verifier.bounds import resolve_table_bounds
        from rbo_verifier.window_proof import _Partition, _check_reduction

        table = program(partition_pair(function="avg")[0]).tables[0]
        dtype = ("Int64", True)
        sums = ((("stored", "x", dtype), dtype),)
        domain = resolve_table_bounds(10**18, [], (table,), ["T.x=-1024..1024"],
                                      key_row_bounds=[f"T:y={2**43}"])
        _check_reduction("avg", ("sum", 0), dtype, _Partition(table, domain, frozenset({"y"}), sums))
        with self.assertRaisesRegex(ValueError, "may round differently"):
            _check_reduction("avg", ("sum", 0), dtype, _Partition(table, domain, frozenset(), sums))

    def test_avg_of_sums_can_use_a_common_conversion_only_for_singleton_groups(self):
        from rbo_verifier.bounds import resolve_table_bounds
        from rbo_verifier.window_proof import _Partition, _check_reduction

        table = program(partition_pair(function="avg")[0]).tables[0]
        dtype = ("Int64", True)
        sums = ((("stored", "x", dtype), dtype),)
        domain = resolve_table_bounds(3, [], (table,), [f"T.x={2**53}..{2**53 + 1}"])
        part = _Partition(table, domain, frozenset(), sums, frozenset({"y"}))
        # With three non-NULL sums every group is a singleton. Both
        # possible x values then convert to the same binary64 number.
        _check_reduction("avg", ("sum", 0), dtype, part)
        with self.assertRaisesRegex(ValueError, "may round differently"):
            _check_reduction("avg", ("sum", 0), dtype, replace(part, domain=replace(domain, default=10)))

    def test_two_grouped_sums_need_only_one_average_addition(self):
        from rbo_verifier.bounds import resolve_table_bounds
        from rbo_verifier.window_proof import _Partition, _check_reduction

        original = program(partition_pair(function="avg")[0]).tables[0]
        # A required k with no uniqueness guarantee. Group by (k, y),
        # partition by k and allow a separate group for y IS NULL.
        table = replace(original, unique_keys=(), primary_key=None)
        dtype = ("Int64", True)
        sums = ((("stored", "x", dtype), dtype),)
        for high, groups in ((7, 2), (8, 3)):
            domain = resolve_table_bounds(10**18, [], (table,), [f"T.y=7..{high}"])
            part = _Partition(table, domain, frozenset({"k"}), sums, frozenset({"k", "y"}))
            self.assertEqual(part.rows(), 10**18)
            self.assertEqual(part.members(part.rows()), groups)
            if groups == 2:
                _check_reduction("avg", ("sum", 0), dtype, part)
            else:
                # Even tiny inputs can have a large sum. Do not apply a
                # bound on group count to the SUM's contributing rows.
                restricted = replace(domain, integer_ranges={**domain.integer_ranges, ("T", "x"): (0, 1)})
                with self.assertRaisesRegex(ValueError, "may round differently"):
                    _check_reduction("avg", ("sum", 0), dtype, replace(part, domain=restricted))
            with self.assertRaisesRegex(ValueError, "may round differently"):
                _check_reduction("avg", ("sum", 0), dtype, replace(part, fixed=frozenset()))
        # k -> y includes a possibly NULL y. The reverse dependency
        # exempts rows with NULL y, even within a fixed partition.
        for determinant, dependent, count in (("k", "y", 1), ("y", "k", 10**18)):
            domain = resolve_table_bounds(10**18, [], (table,), dependencies=[f"T:{determinant}={dependent}"])
            part = _Partition(table, domain, frozenset({determinant}), sums, frozenset({"k", "y"}))
            self.assertEqual(part.members(part.rows()), count)


class WindowContextTest(unittest.TestCase):
    def test_filter_bounds_are_local_to_the_matching_window_inputs(self):
        from rbo_verifier.bounds import resolve_table_bounds

        def check(key, op, threshold, *ranges):
            left, right = (program(filtered_top(raw, key=key, op=op, threshold=threshold))
                           for raw in partition_pair(function="avg"))
            domain = resolve_table_bounds(10**18, [], left.tables, ranges)
            return build_transformation_pair_problem(left, right, domain, observation_snapshot=left.observation)

        self.assertEqual(check("x", "==", 0).proof_method, "native_partition_expansion")
        # The filter and the supplied upper bound together force x = 0.
        self.assertEqual(check("x", ">=", 0, "T.x=-100..0").proof_method, "native_partition_expansion")
        for args in (("y", "==", 0), ("x", "==", 1), ("x", ">=", 0, "T.x=-100..1")):
            with self.subTest(args=args), self.assertRaisesRegex(VerificationError, "may round differently"):
                check(*args)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_changed_window_prefix_uses_explicit_rows_and_lifts_only_a_witness(self):
        with tempfile.TemporaryDirectory() as tmp:
            left, right = (Path(tmp) / s for s in ("before", "after"))
            left.write_text(json.dumps(filtered_top(pipeline())))

            def check(bound, *limits):
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    code = main(["verify", str(left), str(right), "--observation", str(left),
                                 "--solver", SOLVER, "--rows", str(bound), *limits])
                return code, json.loads(stream.getvalue())

            right.write_text(json.dumps(filtered_top(pipeline(), fused=True, threshold=11)))
            for bound in (2, 10**18):
                code, result = check(bound)
                self.assertEqual((code, result["status"]), (1, "COUNTEREXAMPLE"))
                self.assertEqual(result["row_bound"], bound)
                self.assertIn("witness", result)
            self.assertEqual(result["witness_row_bound"], 2)
            code, result = check(10**18, "--table-rows=T=0")
            self.assertEqual((code, result["status"]), (0, "VERIFIED_BOUNDED"))
            self.assertNotIn("witness", result)

            # LIMIT 2 agrees with LIMIT 3 on every two-row input. The first
            # differing prefix needs three rows that all pass the filter.
            right.write_text(json.dumps(filtered_top(pipeline(), fused=True, count=2)))
            code, result = check(2)
            self.assertEqual((code, result["status"], result["proof_method"]), (0, "VERIFIED_BOUNDED", "smt"))
            code, result = check(10**18, "--timeout-ms=20000")
            self.assertEqual((code, result["status"]), (1, "COUNTEREXAMPLE"))
            self.assertEqual(result["witness_row_bound"], 3)
            rows = result["witness"]["T"]
            self.assertEqual(len(rows), 3)
            self.assertTrue(all(r["x"] > 10 for r in rows))

            # Beyond the search budget, a successful comparison of the
            # smaller sample cannot certify the requested bound.
            left.write_text(json.dumps(filtered_top(pipeline(), count=100)))
            right.write_text(json.dumps(filtered_top(pipeline(), fused=True, count=101)))
            code, result = check(10**18)
            self.assertEqual(code, 2)
            self.assertNotIn("proof_method", result)

    def test_filtered_top_replays_occurrences_and_slice(self):
        left = program(filtered_top(pipeline()))
        right = program(filtered_top(pipeline(alias=True), fused=True))
        self.assertIsNotNone(left)
        for a, b in ((left, right), (right, left)):
            proof = build_transformation_pair_problem(a, b, 10**18, observation_snapshot=left.observation)
            self.assertEqual(proof.proof_method, "native_window_congruence")
        for change in (dict(op=">="), dict(key="y"), dict(threshold=11), dict(count=2), dict(offset=1)):
            with self.subTest(**change):
                other = program(filtered_top(pipeline(), **change))
                self.assertIsNotNone(other)
                with self.assertRaises(VerificationError):
                    build_transformation_pair_problem(left, other, 2, observation_snapshot=left.observation)
        self.assertIsNone(program(filtered_top(pipeline(), count=0)))

    def test_both_window_join_inputs_must_scan_the_same_filtered_rows(self):
        before, after = partition_pair()
        copied = private_scans(after)
        before["catalog"] = copy.deepcopy(copied["catalog"])
        left = program(filtered_top(before))
        self.assertIsNotNone(left)
        right = program(filtered_top(copy.deepcopy(copied), fused=True))
        proof = build_transformation_pair_problem(left, right, 10**18, observation_snapshot=left.observation)
        self.assertEqual(proof.proof_method, "native_partition_expansion")
        for scan in (node for node in copied["operators"] if node["kind"] == "Read"):
            self.assertIsNone(program(filtered_top(copy.deepcopy(copied), only=scan["id"])))

    def test_frame_that_can_be_empty_makes_required_sum_optional(self):
        raw = pipeline()
        window = raw["operators"][2]["fields"]
        window["functions"][0]["arguments"] = ["0"]
        self.assertIsNone(program(raw))
        window["frame"].update(begin="Following", begin_value=1, end_value=2)
        self.assertIsNotNone(program(raw))
        window["frame"]["begin_value"] = 0
        self.assertIsNone(program(raw))

    def test_alias_proof_is_separate_from_evaluation(self):
        raw = pipeline()
        with self.assertRaises(AdapterError):
            lower(raw)
        before, after = program(raw), program(pipeline(alias=True))
        self.assertIsNotNone(before)
        self.assertEqual(before, after)
        problem = build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before.observation)
        self.assertEqual(problem.proof_method, "native_window_congruence")
        self.assertEqual(problem.observation_kind, "sequence")
        for options in ({"explicit_rows": True}, {"boundary_observer": object()}, {"required_native_context": "guard"}):
            with self.assertRaises(VerificationError):
                build_transformation_pair_problem(before, after, 2, observation_snapshot=before.observation, **options)

    def test_each_binding_is_part_of_the_obligation(self):
        before = program(pipeline())
        for fault in ("frame", "offset", "partition", "order", "direction", "nulls", "function", "argument",
                      "call_order", "sort", "result", "label", "alias"):
            with self.subTest(fault=fault):
                raw = pipeline(alias=True)
                root, scan, alias, window, sort = raw["operators"]
                spec = window["fields"]
                if fault == "frame":
                    spec["frame"]["type"] = "Range"
                elif fault == "offset":
                    spec["frame"]["begin_value"] = 3
                elif fault == "partition":
                    spec["partition"] = ["1"]
                elif fault == "order":
                    spec["order"][0]["column"] = "1"
                elif fault == "direction":
                    spec["order"][0]["ascending"] = False
                elif fault == "nulls":
                    spec["order"][0]["nulls_first"] = False
                elif fault == "function":
                    spec["functions"][1]["function"] = "min"
                elif fault == "argument":
                    spec["functions"][0]["arguments"] = ["3"]
                elif fault == "call_order":
                    spec["functions"].reverse()
                elif fault == "sort":
                    sort["fields"]["order"][0]["column"] = "1"
                elif fault == "result":
                    root["fields"]["columns"][1]["id"] = "5"
                elif fault == "label":
                    root["fields"]["columns"][1]["label_hex"] = hx("renamed")
                else:
                    member = next(e for e in reversed(raw["expressions"]) if e["content_hex"] == hx("Member"))
                    next(e for e in raw["expressions"] if e["id"] == member["children"][1])["content_hex"] = hx("3")
                after = program(raw)
                self.assertIsNotNone(after)
                with self.assertRaises(VerificationError):
                    build_transformation_pair_problem(before, after, 2, observation_snapshot=before.observation)

    def test_malformed_or_effectful_pipelines_are_ineligible_even_for_identity(self):
        for fault in ("type", "duplicate", "dangling", "bad_offset", "extra", "storage", "stage", "unordered", "effect"):
            with self.subTest(fault=fault):
                raw = pipeline()
                root, scan, window, sort = raw["operators"]
                spec = window["fields"]
                if fault == "type":
                    spec["functions"][0]["function"] = "count"
                elif fault == "duplicate":
                    spec["functions"][0]["output"] = "5"
                elif fault == "dangling":
                    spec["functions"][0]["arguments"] = ["4"]
                elif fault == "bad_offset":
                    spec["frame"]["begin_value"] = True
                elif fault == "extra":
                    spec["functions"][0]["distinct"] = True
                elif fault == "storage":
                    scan["fields"]["has_range_info"] = True
                elif fault == "stage":
                    window["physical_properties_present"] = True
                elif fault == "unordered":
                    raw["unordered_result"] = True
                else:
                    raw["with_effects"] = True
                self.assertIsNone(program(raw))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_cli_selects_proof_only_for_equal_programs_and_preserves_audit_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            before, after = (Path(tmp) / s for s in ("before", "after"))
            before.write_text(json.dumps(pipeline()))
            changed = pipeline(alias=True)
            after.write_text(json.dumps(changed))
            command = ["verify", str(before), str(after), "--observation", str(before), "--solver", SOLVER,
                       "--rows", str(10**18)]

            def check(*flags):
                stream = io.StringIO()
                with redirect_stdout(stream), redirect_stderr(stream):
                    code = main(command + list(flags))
                return code, json.loads(stream.getvalue())

            code, result = check("--search-scalar-witness")
            self.assertEqual(code, 0)
            self.assertEqual(result["proof_method"], "native_window_congruence")
            self.assertEqual(result["row_bound"], 10**18)
            self.assertNotEqual(result["native_structure_sha256"]["before"], result["native_structure_sha256"]["after"])
            self.assertEqual(check("--explicit-rows")[1]["status"], "UNSUPPORTED")
            changed["operators"][-2]["fields"]["frame"]["begin_value"] += 1
            after.write_text(json.dumps(changed))
            self.assertEqual(check("--search-scalar-witness")[1]["status"], "UNSUPPORTED")
