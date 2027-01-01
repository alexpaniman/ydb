"""Cross-check endpoint proof premises with independently routed task rows."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import bundle, decimal, guard_probe, physical_congruence, smt, stages, verify
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.conditions import Condition
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.global_scalar import guarded_logical_bags
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import proven_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar_inputs import has_only_blocking_limits, input_subtree
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.subquery_congruence import checked_filter_observation
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.outcomes import GuardKind, ScalarGuard
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Aggregate, AggregateTrait, AverageStateType, BINARY64_SEMANTIC_MODE, Column, EmptySource, Expr, Filter,
    InSubplan, Join, JoinKey, Limit, LookupKey, MarkJoin, Plan, PointLookup, Project, Projection, ScalarSubplan,
    Scan, ScanColumn, Snapshot,
    SnapshotError, Sort, SortOrder, Stage, StageEdge, StageGraph, StageOutput, SubplanOutput, Table, UnionAll,
    UnionInput, UniqueKey, WINDOW_RANK_FRAME, parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.stage_validation import split_fused_inputs
from .test_join import SOLVER, _snapshot
from .test_logical_congruence import split_distinct_pair
from .test_verify import aggregate_stage_snapshot, passive_double_snapshot, passthrough_stage_snapshot
from .test_window_rank import _snapshot as rank_spec, _staged_snapshot as staged_rank_spec
from .test_window_sum import _snapshot as window_sum_spec


def stage(name, nodes, inputs=(), storage=None):
    return Stage(name, tuple(nodes), tuple(inputs), (StageOutput(0, nodes[-1]),), storage)


def checked_filter_pair(membership, *, nullable=False, explicit_error=False):
    """Keep the same partial scalar on the probe side of both logical filters."""
    def col(name):
        return Expr("column", column=name)

    tables = tuple(Table(t, (Column("k", "Int64", False), Column("v", "Int64", True)), ())
                   for t in ("values", "probe", "allowed"))
    values = Scan("values", "values", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
    probe = Scan("probe", "probe", (ScanColumn("k", "pk"), ScanColumn("v", "pv")), None, None)
    allowed = Scan("allowed", "allowed", (ScanColumn("v" if nullable else "k", "key"),), None, None)
    count = AggregateTrait("k", "count", "n", "Uint64", False, False, False)
    minimum = AggregateTrait("v", "min", "m", "Int64", True, False, False)
    prefix = [values]
    if explicit_error:
        prefix.append(Limit("checked_prefix", values.id, Expr("literal", result_type="Uint64", nullable=False, value=2),
                            None, "undefined", True))
    total = Aggregate("total", prefix[-1].id, (), (count, minimum), "undefined", False)
    value = Projection("out", col("m"), require_at_most_one=None if explicit_error else "n")
    checked = Project("checked", total.id, (value,), False)
    alias = Project("copy", checked.id, (Projection("scalar", col("out")),), False)
    true = Expr("literal", result_type="Bool", nullable=False, value=True)
    cross = Join("cross", probe.id, alias.id, "cross", (), true)
    prefix.extend((total, checked, alias, probe, allowed, cross))
    equal = Expr("eq", (col("pv"), col("scalar")))
    use = Filter("equal", cross.id, equal)
    join = Join("join", cross.id, allowed.id, "left", (JoinKey("pk", "key"),), true)

    def snapshot(*suffix, calls=()):
        return Snapshot(tables, Plan((*prefix, *suffix), suffix[-1].id, ("pk",), calls), unordered_result=True)

    if membership:
        member = InSubplan("member", allowed.id, SubplanOutput("pk", "Int64", False),
                           SubplanOutput("key", "Int64", nullable), (use.id,), nullable)
        first = replace(use, predicate=Expr("and", (col("member"), equal)))
        return snapshot(first, calls=(member,)), snapshot(replace(join, kind="left_semi"), replace(use, input=join.id))
    keep = Expr("exists", (col("key"),))
    both = Filter("both", join.id, Expr("and", (equal, keep)))
    return snapshot(join, both), snapshot(use, replace(join, left=use.id), replace(both, predicate=keep))


def checked_range_pair(*, explicit_error=False, upper_op="add", upper_offset=3, upper_source="values", single=False):
    def col(name):
        return Expr("column", column=name)

    def lit(value, kind="Int64"):
        return Expr("literal", result_type=kind, nullable=False, value=value)

    tables = (Table("values", (Column("v", "Int64", True),), ()),
              Table("probe", (Column("v", "Int64", not single),), ()))
    probe = Scan("probe", "probe", (ScanColumn("v", "p"),), None, None)
    prefix = [probe]
    for name, table, op, offset in (("lo", "values", "add", 1), ("hi", upper_source, upper_op, upper_offset)):
        if name == "hi" and single:
            break
        scan = Scan(name + "_scan", table, (ScanColumn("v", "v"),), None, None)
        shift = Expr(op, (col("v"), lit(offset)), result_type="Int64", nullable=True)
        project = Project(name + "_shift", scan.id, (Projection("k", shift),), False)
        unique = Aggregate(name + "_distinct", project.id, ("k",), (), "undefined", False)
        fields = (Projection("k", col("k")), Projection("one", lit(1, "Uint64")))
        prefix.extend((scan, project, unique, Project(name + "_rows", unique.id, fields, False)))
        if explicit_error:
            prefix.append(Limit(name + "_error", prefix[-1].id, lit(2, "Uint64"), None, "undefined", True))
        count = AggregateTrait("one", "count", "n", "Uint64", False, False, False)
        minimum = AggregateTrait("k", "min", "m", "Int64", True, False, False)
        group = Aggregate(name + "_total", prefix[-1].id, (), (count, minimum), "undefined", False)
        value = Projection(name, col("m"), require_at_most_one=None if explicit_error else "n")
        prefix.extend((group, Project(name, group.id, (value,), False)))

    true = lit(True, "Bool")
    low = Join("lower", probe.id, "lo", "cross", (), true)
    high = Join("upper", low.id, "hi", "cross", (), true)
    first = Expr("gte", (col("p"), col("lo")))
    second = Expr("lte", (col("p"), col("hi")))
    where = Filter("range", high.id, Expr("and", (first, second)))

    def snapshot(*suffix):
        return Snapshot(tables, Plan((*prefix, *suffix), suffix[-1].id, ("p",), ()), unordered_result=True)

    fused = replace(low, kind="inner", predicate=first)
    if single:
        return snapshot(low, replace(where, input=low.id, predicate=first)), snapshot(fused)
    return snapshot(low, high, where), snapshot(fused, replace(high, kind="inner", predicate=second))


def range_subplans(snapshot, *filters):
    """Use the original scalar invocations instead of the checked cross products."""
    nodes = snapshot.plan.node_map()
    sites = ("lo", "hi") if "hi" in nodes else ("lo",)
    if not filters:
        filters = (replace(nodes["range"], input="probe"),)
    inputs = tuple(nodes[k + suffix] for k in sites for suffix in ("_scan", "_shift", "_distinct"))
    key = SubplanOutput("k", "Int64", True)
    calls = tuple(ScalarSubplan(k, k + "_distinct", key, (filters[0 if k == "lo" else -1].id,))
                  for k in sites)
    return replace(snapshot, plan=Plan((nodes["probe"], *inputs, *filters), filters[-1].id, ("p",), calls))


def sum_after_filter(snapshot, field="amount"):
    """Signed inputs can overflow a partial sum and then cancel in a different order."""
    columns = tuple(Column(k, "Decimal(34,2)", True) for k in ("amount", "other"))
    tables = tuple(replace(t, columns=(*t.columns, *columns)) if t.name == "probe" else t for t in snapshot.tables)
    read = tuple(ScanColumn(c.name, c.name) for c in columns)
    nodes = tuple(replace(n, columns=(*n.columns, *read)) if n.id == "probe" else n for n in snapshot.plan.nodes)
    trait = AggregateTrait(field, "sum", "paid", "Decimal(35,2)", True, False, False)
    group = Aggregate("sum_amount", snapshot.plan.root, (), (trait,), "undefined", False)
    return replace(snapshot, tables=tables, plan=replace(snapshot.plan, nodes=(*nodes, group), root=group.id,
                                                         output=("paid",)))


def joined(kind, routes, hash_functions=("HashV1", "HashV1")):
    logical = _snapshot(kind, unique=False)
    stages = (stage("a", ["L"], storage="column"), stage("b", ["R"], storage="column"),
              stage("root", ["join"], ["L", "R"]))
    edges = tuple(StageEdge(f"e{i}", source, "root", 0, 0, i, route,
                            keys=(field,) if route == "hash_shuffle" else (),
                            hash_function=hash_functions[i] if route == "hash_shuffle" else None,
                            use_spilling=False if route == "hash_shuffle" else None)
                  for i, (source, field, route) in enumerate(zip(("a", "b"), ("L.k", "R.k"), routes)))
    return logical, replace(logical, stage_graph=StageGraph("root", stages, edges))


def decimal_join(kind, types, routes=("map", "broadcast"), *, nullable=True):
    before, after = joined("inner" if kind == "mark" else kind, routes, ("HashV2", "HashV2"))
    tables = tuple(replace(t, columns=(Column("k", dtype, nullable),)) for t, dtype in zip(before.tables, types))
    plan = before.plan
    if kind == "mark":
        left, right, join = plan.nodes
        mark = MarkJoin(join.id, left.id, right.id, (), join.keys, "hit")
        plan = replace(plan, nodes=(left, right, mark), output=("L.k", "hit"))
    return replace(before, tables=tables, plan=plan), replace(after, tables=tables, plan=plan)


def reduced_probe(kind, *, numbered=False, partition=("R.k",), count=1):
    """Reduce only the right input before the final join."""
    before = replace(_snapshot(kind, unique=False), unordered_result=True)
    left, right, join = before.plan.nodes
    if numbered:
        rank = Expr("window_row_number", result_type="Uint64", nullable=False, partition_by=partition,
                    order_by=(SortOrder("R.k", True, True),), window_name="w", execution_order=0,
                    window_frame=WINDOW_RANK_FRAME)
        columns = (Projection("R.k", Expr("column", column="R.k")), Projection("pos", rank))
        window = Project("numbered", right.id, columns, False, logical_window=True)
        prefix = Expr("literal", result_type="Uint64", nullable=False, value=count)
        selected = Filter("selected", window.id, Expr("lte", (Expr("column", column="pos"), prefix)))
        local, reduced = (), (window, selected)
    else:
        part = Aggregate("part", right.id, ("R.k",), (), "intermediate", False)
        local, reduced = (part,), (replace(part, id="keys", input=part.id, phase="final"),)
    source = (right, *local)
    stages = (stage("a", [left.id], storage="column"), stage("b", [n.id for n in source], storage="column"),
              stage("reduce", [n.id for n in reduced], [source[-1].id]),
              stage("root", [join.id], [left.id, reduced[-1].id]))
    routes = (("b", "reduce", 0), ("a", "root", 0), ("reduce", "root", 1))
    edges = tuple(StageEdge(f"edge{i}", src, dst, 0, 0, pos, "union_all", parallel=False)
                  for i, (src, dst, pos) in enumerate(routes))
    nodes = (left, *source, *reduced, replace(join, right=reduced[-1].id))
    return before, replace(before, plan=replace(before.plan, nodes=nodes), stage_graph=StageGraph("root", stages, edges))


def aggregate_pair(final_function="sum", missing=False):
    base = _snapshot()
    scan = base.plan.nodes[0]
    value = Expr("column", column="L.k")
    pred = Expr("eq", args=(value, Expr("literal", result_type="Int64", nullable=False, value=1)))
    where = Filter("selected", scan.id, pred)
    total = AggregateTrait("L.k", "sum", "v", "Int64", True, False, False)
    group = Aggregate("group", where.id, (), (total,), "undefined", False)
    logical = replace(base, plan=Plan((scan, where, group), group.id, ("v",), ()))
    pushed = Expr("if_present", args=(pred, Expr("bound", depth=0),
                                      Expr("literal", result_type="Bool", nullable=False, value=missing)),
                  result_type="Bool", nullable=False)
    partial = replace(group, id="partial", input=scan.id, phase="intermediate",
                      aggregates=(replace(total, output="p"),))
    final = replace(group, input=partial.id, phase="final",
                    aggregates=(replace(total, input="p", function=final_function),))
    physical = replace(logical, plan=replace(logical.plan, nodes=(replace(scan, predicate=pushed), partial, final)),
                       stage_graph=StageGraph("root", (stage("source", [scan.id, partial.id], storage="column"),
                                                       stage("root", [final.id], [partial.id])),
                                              (StageEdge("e", "source", "root", 0, 0, 0, "union_all", parallel=False),)))
    return logical, physical


def split_scalar_pair(table):
    base = _snapshot(unique=False)
    tables = tuple(replace(t, columns=(Column("k", "Int64", True),)) for t in base.tables)
    scan = next(n for n in base.plan.nodes if n.id == table)
    key = scan.columns[0].output
    count = AggregateTrait(key, "count", table + ".n", "Uint64", False, False, False)
    total = AggregateTrait(key, "sum", table + ".total", "Int64", True, False, False)
    group = Aggregate(table + ".global", scan.id, (), (count, total), "undefined", False)
    before = replace(base, tables=tables, plan=Plan((scan, group), group.id, (count.output, total.output), ()))
    true = Expr("literal", value=True, result_type="Bool", nullable=False)
    absent_count = Expr("null", result_type="Uint64", nullable=True)
    absent_sum = Expr("null", result_type="Int64", nullable=True)
    partial = replace(group, id=table + ".count", phase="intermediate", aggregates=(replace(count, output="c"),))
    copy = replace(scan, id=table + ".copy")
    other = replace(group, id=table + ".sum", input=copy.id, phase="intermediate", aggregates=(replace(total, output="s"),))
    present_count = Expr("if", (true, Expr("column", column="c"), absent_count), result_type="Uint64", nullable=True)
    x = Project(table + ".x", partial.id, (Projection("a", present_count), Projection("b", absent_sum)), False)
    y = Project(table + ".y", other.id, (Projection("z", absent_count), Projection("v", Expr("column", column="s"))), False)
    union = UnionAll(table + ".both", (UnionInput(x.id, ("a", "b")), UnionInput(y.id, ("z", "v"))), ("counts", "sums"), False)
    end = replace(group, input=union.id, phase="final", aggregates=(
        replace(count, input="counts", function="sum", output_nullable=True, unwrap=True), replace(total, input="sums")))
    stages = (stage(partial.id, [scan.id, partial.id], storage="column"), stage(other.id, [copy.id, other.id], storage="column"),
              stage(x.id, [x.id], [partial.id]), stage(y.id, [y.id], [other.id]),
              stage(union.id, [union.id], [x.id, y.id]), stage(end.id, [end.id], [union.id]))
    routing = ((partial.id, x.id, 0), (other.id, y.id, 0), (x.id, union.id, 0), (y.id, union.id, 1), (union.id, end.id, 0))
    edges = tuple(StageEdge(table + str(i), a, b, 0, 0, k, "union_all", parallel=False) for i, (a, b, k) in enumerate(routing))
    plan = replace(before.plan, nodes=(scan, partial, x, copy, other, y, union, end))
    return before, replace(before, plan=plan, stage_graph=StageGraph(end.id, stages, edges))


def staged_distinct_average(grouped, argument_type):
    """Split the DISTINCT key reduction across tasks, then gather both partials."""
    before, split = split_distinct_pair(grouped, distinct="avg", argument_type=argument_type)
    scan, a, b, pairs, left, right, *tail = split.plan.nodes
    scan = replace(scan, storage="column")
    copy = replace(scan, id="copy")
    local = replace(pairs, id="local", phase="intermediate")
    pairs = replace(pairs, input=local.id, phase="final")
    nodes = (scan, a, local, pairs, left, copy, replace(b, input=copy.id), right, *tail)
    x, y, *root = tail
    stages = (stage("keys", [scan.id, a.id, local.id], storage="column"),
              stage("avg", [pairs.id, left.id], [local.id]),
              stage("sum", [copy.id, b.id, right.id], storage="column"),
              stage("x", [x.id], [left.id]), stage("y", [y.id], [right.id]),
              stage("root", [n.id for n in root], [x.id, y.id]))
    routes = (("keys", "avg", 0), ("avg", "x", 0), ("sum", "y", 0), ("x", "root", 0), ("y", "root", 1))
    edges = tuple(StageEdge(f"edge{i}", src, dst, 0, 0, pos, "union_all", parallel=False)
                  for i, (src, dst, pos) in enumerate(routes))
    return before, replace(split, plan=replace(split.plan, nodes=nodes), stage_graph=StageGraph("root", stages, edges))


def distinct_unwrap_pair(*, second=False, fallback=0, mapped=False):
    """Deduplicate a checked column and a nullable payload, optionally checking both."""
    table = Table("T", (Column("a", "Int64", True), Column("b", "Int64", True)), ())
    scan = Scan("read", "T", (ScanColumn("a", "x"), ScanColumn("b", "y")), None, None, storage="column")

    def unwrap(name, source):
        return Projection(name, Expr("column", column=source), error_on_null=True, require_total=True)

    otherwise = Expr("literal", result_type="Int64", nullable=False, value=fallback)
    args = Expr("column", column="y"), Expr("bound", depth=0), otherwise
    payload = unwrap("v", "y") if second else Projection(
        "v", Expr("if_present", args, result_type="Int64", nullable=False))
    checked = Project("keys", scan.id, (unwrap("k", "x"), payload), False)
    traits = tuple(AggregateTrait(k, "distinct", k + "1", "Int64", False, False, False) for k in ("k", "v"))
    logical = Aggregate("groups", checked.id, ("k", "v"), traits, "undefined", True)
    before = Snapshot((table,), Plan((scan, checked, logical), logical.id, ("k1", "v1"), ()))
    partial = replace(logical, id="partial", phase="intermediate",
                      aggregates=tuple(replace(t, output=t.input + "0") for t in traits))
    final = replace(logical, input=partial.id, phase="final", keys=("k0", "v0"),
                    aggregates=tuple(replace(t, input=t.input + "0") for t in traits))
    stages = (stage("src", [scan.id, checked.id, partial.id], storage="column"),
              stage("out", [final.id], [partial.id]))
    edge = StageEdge("route", "src", "out", 0, 0, 0, "hash_shuffle", ("k0",), "HashV2", False)
    if mapped:
        edge = StageEdge("route", "src", "out", 0, 0, 0, "map")
    after = replace(before, plan=replace(before.plan, nodes=(scan, checked, partial, final)),
                    stage_graph=StageGraph("out", stages, (edge,)))
    return before, after


@unittest.skipUnless(SOLVER, "requires Z3")
def phased_double(function, dtype="Double"):
    table = Table("T", (Column("v", dtype, True),), ())
    scan = Scan("read", "T", (ScanColumn("v", "v"),), None, None, storage="column")
    if function == "keys":
        keys, traits, output = ("v",), (), ("v",)
        edge = StageEdge("e", "source", "root", 0, 0, 0, "hash_shuffle", keys=keys, hash_function="HashV2", use_spilling=False)
    else:
        state = AverageStateType("Double", "Uint64", True, "binary64_average_v1", "Double") if function == "avg" else None
        trait = AggregateTrait("v", function, "x", dtype, True, False, False, state)
        keys, traits, output = (), (trait,), ("x",)
        edge = StageEdge("e", "source", "root", 0, 0, 0, "union_all", parallel=False)
    group = Aggregate("group", scan.id, keys, traits, "undefined", False)
    logical = Snapshot((table,), Plan((scan, group), group.id, output, ()), semantic_mode=BINARY64_SEMANTIC_MODE)
    partial = replace(group, id="partial", phase="intermediate", aggregates=tuple(replace(t, output="p") for t in traits))
    final = replace(group, input=partial.id, phase="final", aggregates=tuple(replace(t, input="p") for t in traits))
    graph = StageGraph("root", (stage("source", [scan.id, partial.id], storage="column"),
                                stage("root", [final.id], [partial.id])), (edge,))
    return logical, replace(logical, plan=replace(logical.plan, nodes=(scan, partial, final)), stage_graph=graph)


def phased_interval(micros):
    table = Table("T", (Column("x", "Interval", True),), ())
    scan = Scan("read", "T", (ScanColumn("x", "x"),), None, None, storage="column")
    value = (Expr("column", column="x") if micros is None else
             Expr("literal", result_type="Interval", nullable=False, value=micros))
    item = Project("item", scan.id, (Projection("v", value),), False)
    trait = AggregateTrait("v", "sum", "total", "Interval", True, False, False)
    group = Aggregate("group", item.id, (), (trait,), "undefined", False)
    logical = Snapshot((table,), Plan((scan, item, group), group.id, ("total",), ()))
    partial = replace(group, id="partial", phase="intermediate", aggregates=(replace(trait, output="p"),))
    final = replace(group, input=partial.id, phase="final", aggregates=(replace(trait, input="p"),))
    graph = StageGraph("root", (stage("source", [scan.id, item.id, partial.id], storage="column"),
                                stage("root", [final.id], [partial.id])),
                       (StageEdge("e", "source", "root", 0, 0, 0, "union_all", parallel=False),))
    physical = replace(logical, plan=replace(logical.plan, nodes=(scan, item, partial, final)), stage_graph=graph)
    return logical, physical


class EndpointCongruenceTest(unittest.TestCase):
    def placement_checks(self, pair, rule, bound=2):
        proof = physical_congruence.endpoint_proof(*map(ValidatedPlan, pair), bound)
        self.assertIsNotNone(proof)
        placement = proof.children[0]
        self.assertEqual(placement.rule, "stage_placement")
        return [dict(child.facts) for child in placement.children if child.rule == rule]

    def test_join_ownership_reports_the_checked_input_and_hash_vector(self):
        rule = "distributed_join_ownership"
        for kind, routes, owner, copied in (
                ("left_anti", ("map", "broadcast"), "left", "right"),
                ("inner", ("broadcast", "map"), "right", "left")):
            with self.subTest(kind=kind):
                facts, = self.placement_checks(joined(kind, routes), rule)
                self.assertEqual(facts, {"node": "join", "tasks": 2, "kind": kind, "strategy": "broadcast",
                                         "owner": owner, "broadcast_input": copied})

        routes = ("hash_shuffle", "hash_shuffle")
        facts, = self.placement_checks(joined("full", routes), rule)
        self.assertEqual(facts, {"node": "join", "tasks": 2, "kind": "full", "strategy": "hash",
                                 "left_input": "hash_shuffle", "left_keys": ("L.k",),
                                 "right_input": "hash_shuffle", "right_keys": ("R.k",),
                                 "hash_function": "HashV1", "key_types": ("Int64",)})
        for pair in (joined("inner", routes, ("HashV1", "HashV2")), joined("left", ("broadcast", "map"))):
            self.assertIsNone(physical_congruence.endpoint_proof(*map(ValidatedPlan, pair), 2))

    def test_partial_aggregate_needs_placement_state_and_a_matching_logical_result(self):
        logical, physical = aggregate_pair()
        proof = physical_congruence.endpoint_proof(ValidatedPlan(logical), ValidatedPlan(physical), 2)
        placement, result = proof.children
        self.assertEqual(placement.rule, "stage_placement")
        group, = placement.children
        self.assertEqual(group.rule, "combine_partial_and_final_aggregate")
        checks = dict(group.facts)
        self.assertEqual((checks["partial"], checks["final"]), ("partial", "group"))
        self.assertEqual(checks["ownership"], "single_task")
        self.assertEqual(checks["state_types"], ("Int64",))
        self.assertEqual(checks["merge_functions"], ("sum",))
        self.assertEqual(dict(result.facts)["observation"], "bag")
        signature, = result.children
        self.assertEqual(signature.rule, "equal_result_signatures")
        self.assertEqual(dict(signature.facts)["scalar_errors"], 0)
        for pair in (aggregate_pair(final_function="max"), aggregate_pair(missing=True)):
            self.assertIsNone(physical_congruence.endpoint_proof(*map(ValidatedPlan, pair), 2))

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_interval_overflow_can_reset_a_partial_sum_before_the_next_row(self):
        day = 86_400_000_000
        for increment, bound, expected in (
                (None, 2, "VERIFIED_BOUNDED"),
                (day, 4, "VERIFIED_BOUNDED"),
                (20_000 * day, 3, "VERIFIED_BOUNDED"),
                (30_000 * day, 2, "VERIFIED_BOUNDED"),
                (30_000 * day, 3, "COUNTEREXAMPLE"),
                (-30_000 * day, 3, "COUNTEREXAMPLE")):
            with self.subTest(increment=increment, bound=bound):
                before, after = phased_interval(increment)
                problem = verify.build_problem(before, after, bound, 5000, use_physical_congruence=True)
                self.assertIsNone(problem.proof_method)
                result = verify.solve(problem, SOLVER, bound, 5000)
                self.assertEqual(result.status, expected)
                if expected == "COUNTEREXAMPLE":
                    self.assertEqual(len(result.witness["T"]), 3)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_interval_search_can_only_lift_a_witness(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import cli

        def check(days, *options, slots=1):
            pair = phased_interval(days * 86_400_000_000)
            hashes = {"native_capture_sha256": "fixed", "native_structure_sha256": [{"before": "a", "after": "b"}] * slots}
            return cli.run(["--capture", "report", "--rows", str(10**18), "--solver", str(SOLVER), *options],
                           native_capture_loader=lambda path: ((pair,) * slots, hashes))

        for days, slots in ((30_000, 1), (-30_000, 2)):
            with self.subTest(days=days, slots=slots):
                code, result = check(days, slots=slots)
                self.assertEqual((code, result["status"]), (1, "COUNTEREXAMPLE"))
                self.assertEqual((result["row_bound"], result["witness_row_bound"]), (10**18, 3))
                self.assertEqual(len(result["witness"]["T"]), 3)

        code, result = check(30_000, "--table-rows", "T=2")
        self.assertEqual((code, result["status"]), (0, "VERIFIED_BOUNDED"))
        self.assertEqual(result["table_row_bounds"], {"T": 2})

        # With a 20,000-day increment the first overflow is on the last
        # row of the sample. This smaller proof must never be promoted.
        for code, result in (check(20_000), check(30_000, "--explicit-rows")):
            self.assertEqual((code, result["status"]), (2, "UNSUPPORTED"))
            self.assertEqual(result["row_bound"], 10**18)
            self.assertIn("row construction audit bound", result["reason"])
            self.assertNotIn("proof_method", result)
            self.assertNotIn("witness", result)

    def test_order_dependent_interval_overflow_requires_more_than_a_logical_sum(self):
        for increment in (None, 20_000 * 86_400_000_000):
            before, after = phased_interval(increment)
            with self.assertRaisesRegex(verify.VerificationError, "order-dependent"):
                verify.build_problem(before, after, 4, 5000, use_physical_congruence=True)

    def test_interval_partials_must_not_escape_or_be_replicated(self):
        _, after = phased_interval(None)
        graph = after.stage_graph
        for edge in (replace(graph.edges[0], parallel=True), replace(graph.edges[0], kind="broadcast", parallel=None)):
            with self.assertRaises(SnapshotError):
                ValidatedPlan(replace(after, stage_graph=replace(graph, edges=(edge,))))
        partial = replace(after.plan, nodes=after.plan.nodes[:-1], output=("p",), root="partial")
        alone = StageGraph("source", (graph.stages[0],), ())
        with self.assertRaisesRegex(SnapshotError, "partials cannot be exposed"):
            ValidatedPlan(replace(after, plan=partial, stage_graph=alone))

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_phased_double_couples_peer_selection_only_for_nonarithmetic_reductions(self):
        for function in ("sum", "min", "max", "avg", "keys"):
            with self.subTest(function=function):
                before, after = phased_double(function)
                proof = physical_congruence.endpoint_proof(ValidatedPlan(before), ValidatedPlan(after), 2)
                self.assertEqual(proof is not None, function in ("min", "max", "keys"))
                if proof:
                    self.assertEqual(proof.children[1].rule, "group_peer_selection")
                # One physical value suffices to check a final reduction
                # consuming its actual partial state or surviving key.
                problem = verify.build_problem(before, after, 1, 5000, explicit_rows=True)
                self.assertEqual(verify.solve(problem, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_double_distinct_returns_the_selected_peer_through_both_aliases(self):
        before, after = phased_double("keys")
        scan, partial, final = after.plan.nodes
        alias = AggregateTrait("v", "distinct", "p", "Double", True, False, False)
        local = replace(partial, aggregates=(alias,), distinct_all=True)
        end = replace(final, keys=("p",), aggregates=(replace(alias, input="p", output="v"),), distinct_all=True)
        edge = replace(after.stage_graph.edges[0], keys=("p",))
        routed = replace(after, plan=replace(after.plan, nodes=(scan, local, end)),
                         stage_graph=replace(after.stage_graph, edges=(edge,)))
        check = verify.build_problem(before, routed, 1, 5000, explicit_rows=True)
        self.assertEqual(verify.solve(check, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")

    def test_double_grouping_requires_a_checked_router_and_stable_lanes(self):
        _, after = phased_double("keys")
        graph = after.stage_graph
        for function in ("HashV1", "ColumnShardHashV1"):
            route = replace(graph.edges[0], hash_function=function)
            with self.assertRaisesRegex(SnapshotError, "binary64 HashV2"):
                ValidatedPlan(replace(after, stage_graph=replace(graph, edges=(route,))))
        scan, partial, final = after.plan.nodes
        count = AggregateTrait("v", "count", "p", "Uint64", False, False, False)
        summed = replace(count, input="p", function="sum", output="n")
        nodes = scan, replace(partial, aggregates=(count,)), replace(final, aggregates=(summed,))
        ValidatedPlan(replace(after, plan=replace(after.plan, nodes=nodes, output=("v", "n"))))
        mixed = replace(partial, aggregates=(AggregateTrait("v", "max", "p", "Double", True, False, False),))
        with self.assertRaisesRegex(SnapshotError, "keys: aggregate keys may not consume Double"):
            ValidatedPlan(replace(after, plan=replace(after.plan, nodes=(scan, mixed, final))))

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_two_phase_float_preserves_width_and_requires_the_peer_router(self):
        for function in ("keys", "min", "max", "some"):
            with self.subTest(function=function):
                before, after = phased_double(function, "Float")
                check = verify.build_problem(before, after, 1, 5000, explicit_rows=True)
                self.assertEqual(verify.solve(check, SOLVER, 1, 5000).status, "VERIFIED_BOUNDED")
        _, after = phased_double("keys", "Float")
        graph = after.stage_graph
        route = replace(graph.edges[0], hash_function="HashV1")
        with self.assertRaisesRegex(SnapshotError, "binary64 HashV2"):
            ValidatedPlan(replace(after, stage_graph=replace(graph, edges=(route,))))

    def test_inlining_global_scalars_keeps_decimal_visits_under_the_guards(self):
        bound = 10**18
        for single in (True, False):
            attached, _ = checked_range_pair(single=single)
            original = sum_after_filter(range_subplans(attached))
            inlined = sum_after_filter(attached)
            for a, b in ((original, inlined), (inlined, original)):
                # The amounts need not fit a finite partial sum. Only the
                # size of the lookup is restricted for this proof.
                singleton = TableRowBounds(bound, {"values": 1})
                proof = verify.build_transformation_pair_problem(
                    a, b, singleton, observation_snapshot=original, structural_only=True)
                self.assertEqual(proof.proof_method, "logical_bag_congruence")
                # On unrestricted inputs, the empty probe can leave a
                # failing lookup unread. The visit proof must retain this.
                sample = guard_probe.prepare(a, b, original, bound, 10000)
                report = guard_probe.check(sample, SOLVER, bound, 10000)
                self.assertEqual(report["status"], "UNKNOWN")
                self.assertEqual(report["in_domain_proof_method"], "logical_guarded_congruence")
                self.assertEqual(len(report["guard_example"]["failed_guards"]), 1 if single else 2)

            small = TableRowBounds(2, {"values": 1})
            for target, expected in ((inlined, "VERIFIED_BOUNDED"),
                                     (sum_after_filter(attached, "other"), "COUNTEREXAMPLE")):
                raw = verify.build_logical_kernel_problem_for_tests(original, target, small, 10000)
                self.assertIsNone(raw.proof_method)
                self.assertEqual(verify.solve(raw, SOLVER, small, 10000).status, expected)

    def test_scalar_visit_proof_checks_lookup_capacity_and_entire_filter(self):
        attached, _ = checked_range_pair()
        original = ValidatedPlan(sum_after_filter(range_subplans(attached)))

        def guarded(changed, bound=10**18, sites=("lo", "hi")):
            return guarded_logical_bags(
                original, ValidatedPlan(changed), bound, {("after", k) for k in sites})

        inlined = sum_after_filter(attached)
        self.assertTrue(guarded(inlined, 2**64 - 1))
        self.assertFalse(guarded(inlined, 2**64))
        self.assertFalse(guarded(inlined, sites=("lo",)))
        self.assertFalse(guarded(sum_after_filter(attached, "other")))
        for altered in (checked_range_pair(upper_offset=2), checked_range_pair(upper_source="probe")):
            self.assertFalse(guarded(sum_after_filter(altered[0])))
        site = attached.plan.node_map()["range"]
        lower, upper = site.predicate.args
        for change in (replace(upper, kind="lt"), replace(upper, args=lower.args)):
            test = replace(site, predicate=replace(site.predicate, args=(lower, change)))
            nodes = tuple(test if n.id == site.id else n for n in inlined.plan.nodes)
            self.assertFalse(guarded(replace(inlined, plan=replace(inlined.plan, nodes=nodes))))

    def test_checked_singletons_preserve_decimal_visits(self):
        for single in (True, False):
            pair = tuple(map(sum_after_filter, checked_range_pair(single=single)))
            for a, b in (pair, pair[::-1]):
                problem = verify.build_transformation_pair_problem(a, b, 10**18, observation_snapshot=a, structural_only=True)
                self.assertEqual(problem.proof_method, "logical_checked_filter_congruence")
                self.assertEqual(verify.solve(problem, "unused", 10**18, 1000).status, "VERIFIED_BOUNDED")
            # The two original scalar checks can fail. The explicit-error
            # variant lets the independent kernel compare both outcomes.
            a, b = map(sum_after_filter, checked_range_pair(single=single, explicit_error=True))
            raw = verify.build_logical_kernel_problem_for_tests(a, b, 2, 10000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(verify.solve(raw, SOLVER, 2, 10000).status, "VERIFIED_BOUNDED")

    def test_singleton_proof_keeps_the_sum_input_and_guard_capacity(self):
        def proof(a, b, rows):
            return checked_filter_observation(ValidatedPlan(a), ValidatedPlan(b), rows, (a, b))

        for single in (True, False):
            left, right = checked_range_pair(single=single)
            a, b = map(sum_after_filter, (left, right))
            self.assertIsNone(proof(a, sum_after_filter(right, "other"), 10**18))
            self.assertIsNone(proof(a, b, 1 << 64))
            self.assertEqual(proof(a, b, TableRowBounds(1 << 64, {"values": 2})), "bag")
            left, right = checked_range_pair(single=single, explicit_error=True)
            raw = verify.build_logical_kernel_problem_for_tests(
                sum_after_filter(left), sum_after_filter(right, "other"), 1, 10000)
            self.assertEqual(verify.solve(raw, SOLVER, 1, 10000).status, "COUNTEREXAMPLE")

    def test_only_keyless_singleton_joins_get_the_visit_proof(self):
        # A leading comparison moved below a left join or a membership
        # test can change the traversal. Bag equality alone is insufficient.
        for membership in (False, True):
            a, b = map(sum_after_filter, checked_filter_pair(membership))
            self.assertIsNone(checked_filter_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18, (a, b)))
        a, b = map(sum_after_filter, checked_range_pair(upper_source="probe"))
        self.assertIsNone(checked_filter_observation(ValidatedPlan(a), ValidatedPlan(b), 10**18, (a, b)))

    def test_checked_range_counts_null_groups_and_preserves_errors(self):
        for op in ("add", "sub"):
            before, after = checked_range_pair(upper_op=op)
            problem = verify.build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before)
            self.assertEqual(problem.proof_method, "logical_checked_filter_congruence")
            self.assertEqual(verify.solve(problem, "unused", 10**18, 1000).status, "VERIFIED_BOUNDED")
            a, b = checked_range_pair(explicit_error=True, upper_op=op)
            for bound in (2, TableRowBounds(2, {"probe": 0}), TableRowBounds(2, {"values": 0})):
                raw = verify.build_logical_kernel_problem_for_tests(a, b, bound, 10000)
                self.assertIsNone(raw.proof_method)
                self.assertEqual(verify.solve(raw, SOLVER, bound, 10000).status, "VERIFIED_BOUNDED")

    def test_checked_range_requires_common_counts_and_unchanged_guard_sites(self):
        def proof(a, b):
            return checked_filter_observation(ValidatedPlan(a), ValidatedPlan(b), 2, (a, b))

        def change(snapshot, node):
            return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(
                node if n.id == node.id else n for n in snapshot.plan.nodes)))

        self.assertIsNone(proof(*checked_range_pair(upper_source="probe")))
        self.assertIsNone(proof(*checked_range_pair(upper_op="mul", upper_offset=0)))
        a, b = checked_range_pair()
        self.assertEqual(proof(a, b), "bag")
        where = a.plan.node_map()["range"]
        swapped = replace(where, predicate=replace(where.predicate, args=where.predicate.args[::-1]))
        self.assertIsNone(proof(change(a, swapped), b))
        high = b.plan.node_map()["upper"]
        self.assertIsNone(proof(a, change(b, replace(high, predicate=replace(high.predicate, kind="lt")))))
        upper = b.plan.node_map()["hi"]
        missing = replace(upper, columns=(replace(upper.columns[0], require_at_most_one=None),))
        self.assertIsNone(proof(a, change(b, missing)))
        self.assertIsNone(proof(*(replace(s, plan=replace(s.plan, output=("p", "lo"))) for s in (a, b))))

    def test_checked_range_distinct_counts_in_the_row_model(self):
        # Compare counts directly. The error at the second distinct row
        # can mask a count mismatch when both producers are evaluated.
        for op, offset, expected in (("add", 3, "VERIFIED_BOUNDED"), ("sub", 3, "VERIFIED_BOUNDED"),
                                     ("mul", 0, "COUNTEREXAMPLE")):
            plan, _ = checked_range_pair(upper_op=op, upper_offset=offset)
            nodes = plan.plan.node_map()
            a, b = (input_subtree(plan, nodes, key, ("n",)) for key in ("lo_total", "hi_total"))
            raw = verify.build_logical_kernel_problem_for_tests(a, b, 2, 10000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(verify.solve(raw, SOLVER, 2, 10000).status, expected)

    def test_checked_range_losing_both_errors_is_observable(self):
        a, b = checked_range_pair(explicit_error=True)
        unchecked = tuple(replace(n, ensure_at_most_one=False) if isinstance(n, Limit) else n for n in b.plan.nodes)
        b = replace(b, plan=replace(b.plan, nodes=unchecked))
        raw = verify.build_logical_kernel_problem_for_tests(a, b, 2, 10000)
        self.assertIsNone(raw.proof_method)
        result = verify.solve(raw, SOLVER, 2, 10000)
        self.assertEqual(result.status, "COUNTEREXAMPLE")
        self.assertEqual(result.witness_error_side, "before")

    def test_checked_range_demand_at_the_comparison(self):
        # Invoke each scalar only at its comparison. With independent
        # sources, an empty lower lookup yields UNKNOWN while the upper
        # lookup can still raise an error on the unsplit path.
        for source, expected in (("values", "VERIFIED_BOUNDED"), ("probe", "COUNTEREXAMPLE")):
            plan, _ = checked_range_pair(upper_source=source)
            nodes = plan.plan.node_map()
            both = replace(nodes["range"], input="probe")
            first, second = both.predicate.args
            lower = Filter("lower", "probe", first)
            upper = Filter("upper", lower.id, second)

            raw = verify.build_logical_kernel_problem_for_tests(
                range_subplans(plan, both), range_subplans(plan, lower, upper), 2, 10000)
            self.assertIsNone(raw.proof_method)
            result = verify.solve(raw, SOLVER, 2, 10000)
            self.assertEqual(result.status, expected)
            if expected == "COUNTEREXAMPLE":
                self.assertEqual(result.witness_error_side, "before")

    def test_checked_filters_preserve_the_scalar_on_empty_and_duplicate_probes(self):
        for membership in (False, True):
            before, after = checked_filter_pair(membership)
            problem = verify.build_transformation_pair_problem(before, after, 10**18, observation_snapshot=before)
            self.assertEqual(problem.proof_method, "logical_checked_filter_congruence")
            self.assertEqual(verify.solve(problem, "unused", 10**18, 1000).status, "VERIFIED_BOUNDED")
            # Express a second scalar row as an actual error in the row
            # model. Neither operand then relies on a guard exclusion.
            a, b = checked_filter_pair(membership, explicit_error=True)
            for bound in (2, TableRowBounds(2, {"probe": 0}), TableRowBounds(2, {"allowed": 0})):
                raw = verify.build_logical_kernel_problem_for_tests(a, b, bound, 10000)
                self.assertIsNone(raw.proof_method)
                self.assertEqual(verify.solve(raw, SOLVER, bound, 10000).status, "VERIFIED_BOUNDED")

    def test_checked_filters_keep_guard_placement_predicate_order_and_all_consumers(self):
        def proof(a, b):
            return checked_filter_observation(ValidatedPlan(a), ValidatedPlan(b), 2, (a, b))

        def change(snapshot, node):
            return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(
                node if n.id == node.id else n for n in snapshot.plan.nodes)))

        self.assertIsNone(proof(*checked_filter_pair(True, nullable=True)))
        for membership in (False, True):
            a, b = checked_filter_pair(membership)
            self.assertEqual(proof(a, b), "bag")
            where = a.plan.node_map()[a.plan.root]
            swapped = replace(where, predicate=replace(where.predicate, args=where.predicate.args[::-1]))
            self.assertIsNone(proof(change(a, swapped), b))
            right = b.plan.node_map()
            check = right["checked"]
            unguarded = replace(check, columns=(replace(check.columns[0], require_at_most_one=None),))
            self.assertIsNone(proof(a, change(b, unguarded)))
            wrong = replace(right["equal"], predicate=replace(right["equal"].predicate, kind="lt"))
            self.assertIsNone(proof(a, change(b, wrong)))

            # Passing the same checked value on to the result is an
            # additional use even through the copy above the count check.
            def expose(s):
                return replace(s, plan=replace(s.plan, output=("pk", "scalar")))

            self.assertIsNone(proof(expose(a), expose(b)))
            limit = Limit("none", a.plan.root, Expr("literal", result_type="Uint64", nullable=False, value=0),
                          None, "undefined")
            capped = replace(a, plan=replace(a.plan, nodes=(*a.plan.nodes, limit), root=limit.id))
            self.assertIsNone(checked_filter_observation(ValidatedPlan(a), ValidatedPlan(b), 2, (capped, b)))
        a, b = checked_filter_pair(False)
        # A hash key may be materialized before the first probe. Testing
        # the same equality on the rows of a cross join cannot justify it.
        nodes = b.plan.node_map()
        nodes["cross"] = replace(nodes["cross"], kind="inner", keys=(JoinKey("pv", "scalar"),))
        nodes["join"] = replace(nodes["join"], left="cross")
        del nodes["equal"]
        keyed = replace(b, plan=replace(b.plan, nodes=tuple(nodes.values())))
        self.assertIsNone(proof(a, keyed))
        inner = replace(a.plan.node_map()["join"], kind="inner")
        self.assertIsNone(proof(change(a, inner), change(b, replace(inner, left="equal"))))

    def test_group_limit_is_anchored_on_the_initial_aggregate_input(self):
        bound = 10**18
        left = aggregate_stage_snapshot("avg", False, False, nullable_input=True)
        right = aggregate_stage_snapshot("avg", False, True, nullable_input=True)
        repeated = aggregate_stage_snapshot("avg", False, True, nullable_input=True, duplicate_input=True)
        plain = tuple(replace(snapshot, tables=left.tables) for snapshot in
                      (passthrough_stage_snapshot(), passthrough_stage_snapshot({"kind": "map"})))
        pairs = ((left, right), (left, repeated), plain)
        for cap, expected in ((2, [True, False, True]), (3, [False, False, True])):
            rows = bundle.verify_inputs(pairs, bound, Condition.GROUP, group_limit=cap)
            self.assertEqual([r["proved"] for r in rows], expected)
            self.assertEqual([r["result_ordinal"] for r in rows], [0, 1, 2])
            self.assertEqual([len(r["initial_aggregates"]) for r in rows], [1, 1, 0])
        self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(left), ValidatedPlan(right), bound))
        with self.assertRaisesRegex(verify.VerificationError, "nonnegative integer"):
            bundle.verify_inputs(pairs, bound, Condition.GROUP, group_limit=-1)
        with self.assertRaisesRegex(verify.VerificationError, "nonnegative integer"):
            bundle.verify_inputs(pairs, bound, Condition.GROUP)
        with self.assertRaisesRegex(verify.VerificationError, "only a group check"):
            bundle.verify_inputs(pairs, bound, Condition.AVERAGE, group_limit=2)
        with self.assertRaisesRegex(verify.VerificationError, "Initial plan"):
            bundle.verify_inputs(pairs, bound, Condition.SCHEDULE)

    def test_integer_sample_deviation_two_contributors(self):
        for grouped in (False, True):
            for nullable in (False, True):
                plans = [ValidatedPlan(aggregate_stage_snapshot("stddev_samp", grouped, staged, nullable_input=nullable))
                         for staged in (False, True)]
                with self.subTest(grouped=grouped, nullable=nullable):
                    self.assertTrue(physical_congruence.proves_endpoint(*plans, 2))
                    self.assertFalse(physical_congruence.proves_endpoint(*plans, 3))

    def test_returned_scalar_checks_the_value_cardinality_and_demand(self):
        table = Table("A", (Column("v", "Int32", True), Column("other", "Int32", True), Column("w", "Int32", False)), ())
        scan = Scan("read", "A", tuple(ScanColumn(c.name, c.name) for c in table.columns), None, None)
        unit = EmptySource("unit")
        scalar = ScalarSubplan("scalar", scan.id, SubplanOutput("v", "Int32", True), ("result",))
        result = Project("result", unit.id, (Projection("out", Expr("column", column="scalar")),), False)
        left = Snapshot((table,), Plan((scan, unit, result), result.id, ("out",), (scalar,)))

        def endpoint(count_input="w", value_input="v", keys=()):
            count = AggregateTrait(count_input, "count", "c", "Uint64", False, False, False)
            minimum = AggregateTrait(value_input, "min", "m", "Int32", True, False, False)
            partial = Aggregate("part", scan.id, keys, (count, minimum), "intermediate", False)
            total = Aggregate("total", partial.id, keys, (replace(count, input="c", function="sum", output="n"),
                                                          replace(minimum, input="m", output="v")), "final", False)
            checked = Project("checked", total.id, (Projection("out", Expr("column", column="v"), require_at_most_one="n"),), False)
            graph = StageGraph("root", (stage("read_task", [scan.id, partial.id], storage="column"),
                                        stage("root", [total.id, checked.id], [partial.id])),
                               (StageEdge("gather", "read_task", "root", 0, 0, 0, "union_all", parallel=False),))
            return Snapshot((table,), Plan((scan, partial, total, checked), checked.id, ("out",), ()), stage_graph=graph)

        def proves(logical, physical, bound):
            return physical_congruence.proves_endpoint(ValidatedPlan(logical), ValidatedPlan(physical), bound)

        for physical, bound, expected in ((endpoint(), 1, True), (endpoint(), 2, False),
                                          (endpoint(count_input="v"), 1, False)):
            project = physical.plan.nodes[-1]
            self.assertEqual(physical_congruence.bounded_scalar_guards(physical, [(project, project.columns[0])], bound),
                             expected)
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import resolve_table_bounds

        keyed = endpoint(keys=("other",))
        checked = keyed.plan.nodes[-1]
        for cap, expected in (("A:other=1", True), ("A:other=2", False), ("A:v=1", False)):
            bound = resolve_table_bounds(10**18, [], (table,), key_row_bounds=[cap])
            self.assertEqual(physical_congruence.bounded_scalar_guards(keyed, [(checked, checked.columns[0])], bound), expected)
        self.assertTrue(proves(left, endpoint(), 2**64 - 1))
        self.assertFalse(proves(left, endpoint(), 2**64))
        self.assertFalse(proves(left, endpoint(count_input="v"), 2))
        self.assertFalse(proves(left, endpoint(value_input="other"), 2))
        outer = replace(scan, id="outer", columns=(ScanColumn("w", "outer.w"),))
        empty_consumer = replace(left, plan=replace(left.plan, nodes=(scan, outer, replace(result, input=outer.id))))
        self.assertFalse(proves(empty_consumer, endpoint(), 2))
        zero = Limit("zero", result.id, Expr("literal", result_type="Uint64", nullable=False, value=0), None, "undefined")
        discarded = replace(left, plan=replace(left.plan, nodes=(*left.plan.nodes, zero), root=zero.id))
        self.assertFalse(proves(discarded, endpoint(), 2))
        self.assertEqual(physical_congruence.returned_scalar_table(left), "A")
        for variant in (empty_consumer, discarded, replace(left, plan=replace(left.plan, nodes=(
                replace(scan, predicate=Expr("literal", result_type="Bool", nullable=False, value=False)), unit, result)))):
            self.assertIsNone(physical_congruence.returned_scalar_table(variant))

        # A buffered scalar over A fails on both sides when A has two or
        # more rows. Its sibling AVG only needs to agree up to one row.
        state = AverageStateType("Double", "Uint64", True, "integral_double_v1", "Int32", 2)
        avg = AggregateTrait("v", "avg", "mean", "Double", True, False, False, state)
        group = Aggregate("mean", scan.id, (), (avg,), "undefined", False)
        logical = replace(left, plan=Plan((scan, group), group.id, ("mean",), ()))
        physical = endpoint()
        _, part, final, _ = physical.plan.nodes
        part = replace(part, aggregates=(replace(avg, output="partial"),))
        final = replace(final, aggregates=(replace(avg, input="partial"),))
        source, sink = physical.stage_graph.stages
        physical = replace(physical, plan=Plan((scan, part, final), final.id, ("mean",), ()),
                           stage_graph=replace(physical.stage_graph, stages=(source, stage(sink.id, [final.id], [part.id]))))
        bound = 10**18
        self.assertFalse(proves(logical, physical, bound))
        pairs = ((left, endpoint()), (logical, physical))
        for ordered in (pairs, pairs[::-1]):
            problem = bundle.build_bundle_problem(ordered, bound, 2000, use_physical_congruence=True)
            self.assertEqual(problem.proof_method, "buffered_scalar_cardinality")
            self.assertEqual(verify.solve(problem, SOLVER, bound, 2000).status, "VERIFIED_BOUNDED")

    def test_scalar_inside_membership_matches_failure_domain_and_success_rows(self):
        tables = tuple(Table(t, (Column("key", "Int64", False), Column("v", "Int64", True)), ()) for t in ("A", "B"))

        def col(name):
            return Expr("column", column=name)

        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        scalar_rows = Scan("values", "A", (ScanColumn("key", "k"), ScanColumn("v", "v")), None, None)
        probe = Scan("probe", "A", (ScanColumn("key", "pk"), ScanColumn("v", "pv")), None, None)
        outer = Scan("outer", "B", (ScanColumn("key", "lookup"),), None, None)
        same = Filter("equal", probe.id, Expr("eq", (col("pv"), col("scalar"))))
        member = Filter("keep", outer.id, col("member"))
        descriptors = (ScalarSubplan("scalar", scalar_rows.id, SubplanOutput("v", "Int64", True), (same.id,)),
                       InSubplan("member", same.id, SubplanOutput("lookup", "Int64", False),
                                 SubplanOutput("pk", "Int64", False), (member.id,), False))
        left = Snapshot(tables, Plan((scalar_rows, probe, same, outer, member), member.id, ("lookup",), descriptors))

        count = AggregateTrait("k", "count", "c", "Uint64", False, False, False)
        minimum = AggregateTrait("v", "min", "m", "Int64", True, False, False)
        partial = Aggregate("part", scalar_rows.id, (), (count, minimum), "intermediate", False)
        total = Aggregate("total", partial.id, (), (
            replace(count, input="c", function="sum", output="n"), replace(minimum, input="m", output="value"),
        ), "final", False)
        checked = Project("checked", total.id, (Projection("out", col("value"), require_at_most_one="n"),), False)
        matched = Join("matched", checked.id, probe.id, "inner", (JoinKey("out", "pv"),), true)
        result = Join("result", outer.id, matched.id, "left_semi", (JoinKey("lookup", "pk"),), true)
        graph = StageGraph("result", (
            stage("source", ["values", "part"], storage="column"), stage("scalar", ["total", "checked"], ["part"]),
            stage("probe", ["probe"], storage="column"), stage("members", ["matched"], ["checked", "probe"]),
            stage("outer", ["outer"], storage="column"), stage("result", ["result"], ["outer", "matched"]),
        ), (
            StageEdge("gather", "source", "scalar", 0, 0, 0, "union_all", parallel=False),
            StageEdge("scalar_edge", "scalar", "members", 0, 0, 0, "map"),
            StageEdge("probe_edge", "probe", "members", 0, 0, 1, "broadcast"),
            StageEdge("outer_edge", "outer", "result", 0, 0, 0, "map"),
            StageEdge("set_edge", "members", "result", 0, 0, 1, "broadcast"),
        ))
        right = Snapshot(tables, Plan((scalar_rows, partial, total, checked, probe, matched, outer, result),
                                      result.id, ("lookup",), ()), stage_graph=graph)

        def substitute(snapshot, *changed):
            nodes = snapshot.plan.node_map()
            nodes.update((n.id, n) for n in changed)
            return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes.values())))

        def proves(a, b, bound=2):
            return physical_congruence.proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), bound)

        self.assertTrue(proves(left, right, 2**64 - 1))
        self.assertFalse(proves(left, right, 2**64))
        # COUNT(nullable) misses multi-row errors consisting of NULLs.
        nullable = replace(partial, aggregates=(replace(count, input="v"), minimum))
        self.assertFalse(proves(left, substitute(right, nullable)))
        # Count on the wrong relation, and equal error domains with wrong
        # successful results, independently invalidate the proof.
        self.assertFalse(proves(left, substitute(right, replace(scalar_rows, predicate=Expr("exists", (col("v"),))))))
        different_join = replace(result, keys=(JoinKey("lookup", "pv"),))
        self.assertFalse(proves(left, substitute(right, different_join)))
        for emptied in (replace(probe, table="B"), replace(probe, predicate=Expr("exists", (col("pv"),)))):
            lazy = substitute(left, emptied)
            eager = substitute(right, emptied)
            self.assertFalse(proves(lazy, eager))
            guards = [(checked, checked.columns[0])]
            for lhs, rhs, expected in ((left, right, True), (lazy, eager, False)):
                self.assertEqual(physical_congruence.scalar_guards_match_demanded_errors(
                    ValidatedPlan(lhs), ValidatedPlan(rhs), guards, 10**18), expected)
            slots = bundle.verify_inputs(((left, right), (lazy, eager)), 10**18, Condition.SCALAR)
            self.assertEqual(slots, [
                {"result_ordinal": 0, "proved": True, "initial_scalar_lookups": []},
                {"result_ordinal": 1, "proved": True,
                 "initial_scalar_lookups": [{"root": "values", "binding": "scalar", "column": "v"}]},
            ])
            for wrong in (nullable, different_join, replace(scalar_rows, predicate=Expr("exists", (col("v"),)))):
                slot, = bundle.verify_inputs(((lazy, substitute(eager, wrong)),), 10**18, Condition.SCALAR)
                self.assertFalse(slot["proved"])
                self.assertIsNone(slot["initial_scalar_lookups"])

        def compare(field, op, value):
            return Expr(op, (col(field), Expr("literal", result_type="Int64", value=value, nullable=False)))

        values = replace(scalar_rows, predicate=compare("k", "eq", 10))
        includes_ten = Expr("or", (compare("pk", "eq", 9), compare("pk", "eq", 10)))
        skips_ten = Expr("or", (compare("pk", "eq", 9), compare("pk", "eq", 11)))
        for condition, expected in ((compare("pk", "eq", 10), True), (compare("pk", "gte", 9), True),
                                    (includes_ten, True), (compare("pk", "gt", 10), False), (skips_ten, False)):
            initial = substitute(left, values, replace(same, predicate=Expr("and", (condition, same.predicate))))
            final = substitute(right, values, replace(probe, predicate=condition))
            self.assertEqual(proves(initial, final, 10**18), expected)
        # A filter applied only to the physical probe can remove successful
        # membership rows even if it admits some failing scalar inputs.
        self.assertFalse(proves(substitute(left, values), substitute(right, values, replace(probe, predicate=skips_ten))))
        # A zero-limit main result can cancel its IN producer.
        zero = Limit("zero", member.id, Expr("literal", result_type="Uint64", nullable=False, value=0), None, "undefined")
        self.assertFalse(proves(replace(left, plan=replace(left.plan, nodes=(*left.plan.nodes, zero), root=zero.id)), right))
        ordered = Sort("sorted", member.id, (SortOrder("lookup", True, True),), None, "undefined")
        for first, last, expected in ((100, 1001, True), (100, 1, True), (0, 1001, False), (100, 0, False)):
            take = replace(zero, id="take", input=ordered.id, count=replace(zero.count, value=first))
            client = replace(zero, id="client", input=take.id, count=replace(zero.count, value=last))
            plan = replace(left.plan, nodes=(*left.plan.nodes, ordered, take, client), root=client.id)
            self.assertEqual(has_only_blocking_limits(replace(left, plan=plan)), expected)

    @unittest.skipUnless(SOLVER, "requires the pinned solver")
    def test_guarded_bag_proof_keeps_exclusions_and_checks_the_counted_rows(self):
        def col(name):
            return Expr("column", column=name)

        tables = tuple(Table(t, (Column("k", "Int64", False), Column("v", "Int64", True)), ()) for t in ("A", "B"))
        values = Scan("values", "A", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        probe = Scan("probe", "B", (ScanColumn("k", "pk"),), None, None)
        use = Filter("equal", probe.id, Expr("eq", (col("pk"), col("scalar"))))
        scalar = ScalarSubplan("scalar", values.id, SubplanOutput("v", "Int64", True), (use.id,))
        initial = Snapshot(tables, Plan((values, probe, use), use.id, ("pk",), (scalar,)))
        count = AggregateTrait("k", "count", "n", "Uint64", False, False, False)
        minimum = AggregateTrait("v", "min", "m", "Int64", True, False, False)
        checked = Project("checked", "total", (Projection("scalar", col("m"), require_at_most_one="n"),), False)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        cross = Join("cross", probe.id, checked.id, "cross", (), true)

        def inlined(source=values, counter=count, condition=use.predicate):
            total = Aggregate("total", source.id, (), (counter, minimum), "undefined", False)
            root = replace(use, input=cross.id, predicate=condition)
            return Snapshot(tables, Plan((source, total, checked, probe, cross, root), root.id, ("pk",), ()))

        for a, b in ((initial, inlined()), (inlined(), initial)):
            problem = verify.build_transformation_pair_problem(a, b, 2, observation_snapshot=initial)
            self.assertEqual(problem.proof_method, "logical_guarded_congruence")
            self.assertEqual(problem.semantic_mismatch.predicate, smt.FALSE)
            self.assertNotEqual(problem.soundness_exclusion.predicate, smt.FALSE)
            verdict = verify.solve(problem, SOLVER, 2, 5000)
            self.assertEqual(verdict.status, "UNKNOWN")
            self.assertIn("unprobed scalar group", verdict.reason)
            guard, = problem.soundness_exclusions
            side = "after" if a is initial else "before"
            self.assertEqual(guard.scalar_guard, ScalarGuard(side, checked.id, GuardKind.UNPROBED))
            self.assertEqual(verdict.to_json()["in_domain_proof_method"], "logical_guarded_congruence")
        lhs, rhs = ValidatedPlan(initial), ValidatedPlan(inlined())
        checked_nodes = {("after", checked.id)}
        self.assertFalse(guarded_logical_bags(lhs, rhs, 2, set()))
        self.assertFalse(guarded_logical_bags(lhs, rhs, 2**64, checked_nodes))
        self.assertTrue(guarded_logical_bags(lhs, rhs, 2**64 - 1, checked_nodes))
        # Two uses of one table can trade positions during inlining. Rename
        # both scans so only the checked inputs and outputs identify them.
        lookup = replace(probe, table="A")
        shared = replace(initial, plan=replace(initial.plan, nodes=(values, lookup, use)))
        totals = Aggregate("counts", "other", (), (
            replace(count, input="id"), replace(minimum, input="value")), "undefined", False)
        other = replace(values, id="other", columns=(ScanColumn("k", "id"), ScanColumn("v", "value")))
        outer = replace(lookup, id="outer", columns=(ScanColumn("k", "key"),))
        check = replace(checked, input=totals.id)
        product = replace(cross, left=check.id, right=outer.id)

        def reordered(comparison):
            selected = replace(use, input=product.id, predicate=Expr(comparison, (col("key"), col("scalar"))))
            plan = Plan((other, totals, check, outer, product, selected), selected.id, ("key",), ())
            return ValidatedPlan(Snapshot(tables, plan))

        def compare(operator, checked_sites):
            return guarded_logical_bags(
                ValidatedPlan(shared), reordered(operator), 10**18, checked_sites)

        self.assertTrue(compare("eq", checked_nodes))
        self.assertFalse(compare("eq", set()))
        self.assertFalse(compare("gt", checked_nodes))

        # The two-row example must respect the smaller caps and ranges,
        # even when the requested bound is too large to allocate.
        bound = TableRowBounds(10**18, {"B": 0}, integer_ranges={("A", "k"): (7, 7)})
        for a, b in ((initial, inlined()), (inlined(), initial)):
            sample_problem = guard_probe.prepare(a, b, initial, bound, 5000)
            self.assertIsNone(guard_probe.check(sample_problem, SOLVER, 2**64, 5000))
            answer = guard_probe.check(sample_problem, SOLVER, bound, 5000)
            self.assertEqual(answer["status"], "UNKNOWN")
            self.assertEqual(answer["row_bound"], 10**18)
            self.assertEqual(answer["in_domain_proof_method"], "logical_guarded_congruence")
            self.assertNotIn("proof_method", answer)
            self.assertNotIn("witness", answer)
            sample = answer["guard_example"]
            self.assertEqual(sample["sample_bounds"]["row_bound"], 2)
            self.assertEqual(sample["witness"]["B"], [])
            self.assertEqual([r["k"] for r in sample["witness"]["A"]], [7, 7])
        # An unreachable sampled guard gives no verdict. A count that
        # may wrap cannot be justified by the small proof either.
        eight = Expr("literal", result_type="Int64", nullable=False, value=8)
        empty = replace(values, predicate=Expr("eq", (col("k"), eight)))
        filtered = replace(initial, plan=replace(initial.plan, nodes=(empty, probe, use)))
        sample_problem = guard_probe.prepare(filtered, inlined(empty), filtered, bound, 5000)
        self.assertIsNone(guard_probe.check(sample_problem, SOLVER, bound, 5000))
        self.assertIsNone(guard_probe.prepare(initial, inlined(), initial, 2**64, 5000))
        # COUNT(v) can be zero on two rows. A different lookup or filter
        # can also disagree on a database satisfying every guard.
        for change in (inlined(counter=replace(count, input="v")),
                       inlined(source=replace(values, predicate=Expr("exists", (col("v"),)))),
                       inlined(condition=true)):
            self.assertFalse(guarded_logical_bags(lhs, ValidatedPlan(change), 2, checked_nodes))
            self.assertIsNone(guard_probe.prepare(initial, change, initial, 10, 5000))
            problem = verify.build_transformation_pair_problem(initial, change, 2, observation_snapshot=initial)
            self.assertIsNone(problem.proof_method)
            result = verify.solve(problem, SOLVER, 2, 5000)
            self.assertEqual(result.status, "COUNTEREXAMPLE", result.reason)
            self.assertNotIn("in_domain_proof_method", result.to_json())

    def test_logical_membership_requires_the_same_scalar_error_and_success_domains(self):
        def col(name):
            return Expr("column", column=name)

        tables = tuple(Table(t, (Column("k", "Int64", False), Column("v", "Int64", True)), ()) for t in ("A", "B"))
        values = Scan("values", "A", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
        probe = Scan("probe", "A", (ScanColumn("k", "pk"), ScanColumn("v", "pv")), None, None)
        outer = Scan("outer", "B", (ScanColumn("k", "lookup"),), None, None)
        use = Filter("equal", probe.id, Expr("eq", (col("pv"), col("scalar"))))
        keep = Filter("keep", outer.id, col("member"))
        scalar = ScalarSubplan("scalar", values.id, SubplanOutput("v", "Int64", True), (use.id,))
        member = InSubplan("member", use.id, SubplanOutput("lookup", "Int64", False),
                           SubplanOutput("pk", "Int64", False), (keep.id,), False)

        def snapshot(nodes, subplans=()):
            return Snapshot(tables, Plan(nodes, nodes[-1].id, ("lookup",), subplans))

        original = snapshot((values, probe, use, outer, keep), (scalar, member))
        count = AggregateTrait("k", "count", "n", "Uint64", False, False, False)
        minimum = AggregateTrait("v", "min", "m", "Int64", True, False, False)
        total = Aggregate("total", values.id, (), (count, minimum), "undefined", False)
        checked = Project("checked", total.id, (Projection("out", col("m"), require_at_most_one="n"),), False)
        alias = Project("copy", checked.id, (Projection("scalar", col("out")),), False)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        cross = Join("cross", probe.id, alias.id, "cross", (), true)
        equal = replace(use, input=cross.id)
        matched = Join("matched", checked.id, probe.id, "inner", (JoinKey("out", "pv"),), true)
        semi = Join("semi", outer.id, equal.id, "left_semi", (JoinKey("lookup", "pk"),), true)
        final = replace(semi, right=matched.id)
        prefix = (values, total, checked, probe, outer)
        inlined = snapshot((*prefix, alias, cross, equal, keep), (member,))
        joined = snapshot((*prefix, alias, cross, equal, semi))
        result = snapshot((*prefix, matched, final))

        def proof(a, b, bound=2**64 - 1):
            lhs, rhs = ValidatedPlan(a), ValidatedPlan(b)
            return physical_congruence.logical_membership_observation(lhs, rhs, bound, (a, b))

        for a, b in ((original, inlined), (inlined, joined), (joined, result), (original, result), (result, original)):
            problem = verify.build_transformation_pair_problem(a, b, 10**18, observation_snapshot=original)
            self.assertEqual((problem.proof_method, problem.observation_kind), ("logical_membership_scalar_congruence", "bag"))
            self.assertEqual(verify.solve(problem, SOLVER, 10**18, 2000).status, "VERIFIED_BOUNDED")
        self.assertEqual(proof(original, result), "bag")
        self.assertIsNone(proof(original, result, 2**64))

        def change(plan, node):
            return replace(plan, plan=replace(plan.plan, nodes=tuple(node if n.id == node.id else n for n in plan.plan.nodes)))

        # COUNT(v) can miss two NULLs. A guard over different rows, a dead
        # guarded field, or a different result key cannot establish equality.
        for mutation in (replace(total, aggregates=(replace(count, input="v"), minimum)),
                         replace(values, predicate=Expr("exists", (col("v"),))),
                         replace(final, keys=(JoinKey("lookup", "pv"),))):
            self.assertIsNone(proof(original, change(result, mutation)))
        unchecked = replace(checked, columns=(*checked.columns, Projection("raw", col("m"))))
        bypass = change(change(result, unchecked), replace(matched, keys=(JoinKey("raw", "pv"),)))
        self.assertIsNone(proof(original, bypass))
        for other in (replace(probe, table="B"), replace(probe, predicate=Expr("exists", (col("pv"),)))):
            self.assertIsNone(proof(change(original, other), change(result, other)))
        masked = replace(equal, predicate=Expr("and", (Expr("exists", (col("pv"),)), equal.predicate)))
        self.assertIsNone(proof(inlined, change(joined, masked)))
        zero = Limit("zero", final.id, Expr("literal", result_type="Uint64", nullable=False, value=0), None, "undefined")
        self.assertIsNone(proof(original, snapshot((*result.plan.nodes, zero))))

        # Independently express the failure as a checked two-row prefix.
        # Even with an empty outer table the membership producer can fail.
        guard = replace(zero, input=values.id, count=replace(zero.count, value=2), ensure_at_most_one=True)
        output = replace(checked, columns=(Projection("out", col("m")),))
        reference = snapshot((values, guard, replace(total, input=guard.id), output, probe, outer, matched, final))
        for plan, bound, expected in ((reference, 2, "VERIFIED_BOUNDED"),
                                      (change(result, output), TableRowBounds(2, {"B": 0}), "COUNTEREXAMPLE")):
            raw = verify.build_logical_kernel_problem_for_tests(original, plan, bound, 5000)
            self.assertIsNone(raw.proof_method)
            self.assertEqual(verify.solve(raw, SOLVER, bound, 5000).status, expected)

    def test_running_windows_preserve_peer_choices_and_task_partitions(self):
        table = Table("A", (Column("k", "Int64", False), Column("d", "Utf8", True), Column("v", "Decimal(35,2)", True)), ())
        names = tuple(c.name for c in table.columns)
        scan = Scan("scan", table.name, tuple(ScanColumn(n, n) for n in names), None, None)

        def copies(names):
            return tuple(Projection(n, Expr("column", column=n)) for n in names)

        def maximum(output, order):
            return Projection(output, Expr("window_rows_max", window_input="v", partition_by=("k",),
                                           order_by=(SortOrder("d", True, True),), window_name="w", execution_order=order,
                                           window_frame="rows_unbounded_preceding_current_row", result_type="Decimal(35,2)", nullable=True))

        both = Project("both", scan.id, copies(names) + (maximum("a", 0), maximum("b", 1)), False, logical_window=True)
        out = Project("out", both.id, copies(("a", "b")), False)
        logical = Snapshot((table,), Plan((scan, both, out), out.id, ("a", "b"), ()), unordered_result=True)
        shuffle = StageEdge("hash", "source", "windows", 0, 0, 0, "hash_shuffle", keys=("k",), hash_function="HashV1", use_spilling=False)
        gather = StageEdge("gather", "windows", "root", 0, 0, 0, "union_all", parallel=False)

        def staged(windows, route):
            graph = StageGraph("root", (stage("source", [scan.id], storage="column"), stage("windows", [w.id for w in windows], [scan.id]),
                                        stage("root", [out.id], [windows[-1].id])), (route, gather))
            return replace(logical, plan=replace(logical.plan, nodes=(scan, *windows, replace(out, input=windows[-1].id))), stage_graph=graph)

        correct = staged((both,), shuffle)
        self.assertTrue(physical_congruence.proves_endpoint(ValidatedPlan(logical), ValidatedPlan(correct), 10**18))
        first = replace(both, id="first", columns=copies(names) + (maximum("a", 0),))
        second = replace(both, id="second", input=first.id, columns=copies((*names, "a")) + (maximum("b", 0),))
        for mutant in (staged((first, second), shuffle), staged((both,), replace(shuffle, keys=("d",)))):
            self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(logical), ValidatedPlan(mutant), 2))
            if SOLVER:
                problem = verify.build_problem(logical, mutant, 2, 10000, use_physical_congruence=True)
                self.assertEqual(verify.solve(problem, SOLVER, 2, 10000).status, "COUNTEREXAMPLE")
        with self.assertRaisesRegex(SnapshotError, "fresh result sort or bag observation"):
            ValidatedPlan(replace(correct, unordered_result=False))

        def capped(count):
            local = Limit("take", both.id, Expr("literal", result_type="Uint64", nullable=False, value=count), None, "intermediate")
            return staged((both, local), shuffle)

        # A local prefix of two rows includes the full input at this bound.
        # With one row of capacity two rows in the same partition can lose
        # an output. A proof must keep the actual cap and its traversal order.
        for cap in (1, 2):
            after = capped(cap)
            proof = physical_congruence.proves_endpoint(ValidatedPlan(logical), ValidatedPlan(after), 2)
            self.assertEqual(proof, cap == 2)
            if SOLVER:
                problem = verify.build_problem(logical, after, 2, 10000, use_physical_congruence=False)
                expected = "VERIFIED_BOUNDED" if cap == 2 else "COUNTEREXAMPLE"
                self.assertEqual(verify.solve(problem, SOLVER, 2, 10000).status, expected)
        self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(logical), ValidatedPlan(capped(2)), 3))

    def compare(self, pair, expected, *, proved):
        before, after = pair
        actual = verify.build_problem(before, after, 2, 4000, use_physical_congruence=True)
        self.assertEqual(verify.solve(actual, SOLVER, 2, 4000).status, expected)
        self.assertEqual(actual.mismatch_branches[0].name == "physical_plan_congruence", proved)
        generic = verify.build_problem(before, after, 2, 4000)
        self.assertEqual(verify.solve(generic, SOLVER, 2, 4000).status, expected)

    def test_broadcast_keeps_one_copy_per_probe(self):
        for kind in ("inner", "left", "left_semi", "left_anti"):
            with self.subTest(kind=kind):
                self.compare(joined(kind, ("map", "broadcast")), "VERIFIED_BOUNDED", proved=True)
        self.compare(joined("left", ("broadcast", "map")), "COUNTEREXAMPLE", proved=False)
        self.compare(joined("inner", ("map", "hash_shuffle")), "COUNTEREXAMPLE", proved=False)

    def test_bundle_requires_a_certificate_for_every_shared_input_result(self):
        pair = joined("inner", ("hash_shuffle", "hash_shuffle"))
        changed = joined("inner", ("hash_shuffle", "hash_shuffle"), ("HashV1", "HashV2"))
        for pairs, n, expected in (((pair, pair), 10**12, "VERIFIED_BOUNDED"),
                                   ((pair, changed), 2, "COUNTEREXAMPLE"),
                                   ((changed, pair), 2, "COUNTEREXAMPLE")):
            with self.subTest(rows=n, expected=expected):
                problem = bundle.build_bundle_problem(pairs, n, 4000, use_physical_congruence=True)
                self.assertEqual(verify.solve(problem, SOLVER, n, 4000).status, expected)
        observations = []
        bundle.build_bundle_problem((pair, pair), 2, use_physical_congruence=True,
                                    boundary_observer=lambda side, family: observations.append(side))
        self.assertEqual(observations, ["before", "after"] * 2)

    def test_large_proof_preserves_the_explicit_row_allocation_bound(self):
        before, after = joined("inner", ("map", "broadcast"))
        problem = verify.build_problem(before, after, 1_000_000, use_physical_congruence=True)
        self.assertEqual(verify.solve(problem, SOLVER, 1_000_000).status, "VERIFIED_BOUNDED")
        with self.assertRaisesRegex(verify.VerificationError, "row construction audit bound"):
            problem.witness["L"]
        with self.assertRaisesRegex(verify.VerificationError, "row construction audit bound"):
            verify.build_problem(before, after, 1_000_000)

    def test_checked_returned_column_drains_the_scan_even_without_grouping(self):
        def plans(**changes):
            original, _ = distinct_unwrap_pair(**changes)
            scan, checked, _ = original.plan.nodes
            project = Project("result", checked.id, tuple(
                Projection(c, Expr("column", column=c)) for c in ("k", "v")), True)
            plan = Plan((scan, checked, project), project.id, ("k", "v"), ())
            before = replace(original, plan=plan)
            stages = (stage("read", [scan.id, checked.id], storage="column"), stage("root", [project.id], [checked.id]))
            edge = StageEdge("gather", "read", "root", 0, 0, 0, "union_all", parallel=False)
            return before, replace(before, stage_graph=StageGraph("root", stages, (edge,)))

        before, after = plans()
        self.assertTrue(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18))
        self.compare((before, after), "VERIFIED_BOUNDED", proved=True)
        self.compare((before, plans(second=True)[1]), "COUNTEREXAMPLE", proved=False)
        self.compare((before, plans(fallback=1)[1]), "COUNTEREXAMPLE", proved=False)
        # A dropped checked field can have different demand.
        hidden = replace(before, plan=replace(before.plan, output=("v",)))
        raw = verify.build_logical_kernel_problem_for_tests(hidden, hidden, 1, 4000)
        self.assertEqual(verify.solve(raw, SOLVER, 1, 4000).status, "UNKNOWN")

    def test_top_sort_requires_stored_presence_to_move_a_partial_payload(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import endpoint_probe

        table = Table("T", (Column("sort", "Int64", False), Column("v", "String", True),
                            Column("other", "String", True)), ())
        scan = Scan("read", "T", (ScanColumn("sort", "k"), ScanColumn("v", "x"), ScanColumn("other", "y")), None, None)
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        key = Projection("k", Expr("column", column="k"))
        checked = Projection("result", Expr("column", column="x"), error_on_null=True, require_total=True)
        project = Project("p", scan.id, (key, checked), True)
        order = (SortOrder("k", True, False),)
        sort = Sort("sorted", project.id, order, None, "undefined")
        take = Limit("take", sort.id, one, None, "undefined")
        initial = Snapshot((table,), Plan((scan, project, sort, take), take.id, ("result",), ()))
        stages = (stage("read", [scan.id, sort.id, project.id], storage="column"), stage("root", [take.id], [project.id]))
        merged = StageEdge("merge", "read", "root", 0, 0, 0, "merge", order=order)

        def physical(value):
            local = replace(sort, input=scan.id, phase="intermediate", limit=one)
            outputs = replace(project, input=local.id, columns=(key, value))
            nodes = (scan, local, outputs, replace(take, input=project.id, phase="final"))
            return replace(initial, plan=replace(initial.plan, nodes=nodes), stage_graph=StageGraph("root", stages, (merged,)))

        end = physical(checked)
        pair = initial, end
        a, b = map(ValidatedPlan, pair)
        self.assertFalse(physical_congruence.proves_endpoint(a, b, 10**18))
        result = endpoint_probe.explain((pair,), 10**18)
        self.assertEqual(result["status"], "UNKNOWN")
        proof = result["restricted_proofs"]["not_null_columns"]
        self.assertEqual(proof["replay_bounds"], [f"--rows={10**18}", "--not-null=T.v"])
        wrong = physical(replace(checked, expression=Expr("column", column="y")))
        self.assertIsNone(endpoint_probe.restricted_unwrap_proof((pair, (initial, wrong)), 10**18))
        for column, safe in (("v", True), ("other", False)):
            bound = TableRowBounds(2, {}, not_null_columns={("T", column)})
            self.assertEqual(physical_congruence.proves_endpoint(a, b, bound), safe)
            raw = verify.build_problem(initial, end, bound, 5000)
            status = verify.solve(raw, SOLVER, bound, 5000).status
            self.assertEqual(status, "VERIFIED_BOUNDED" if safe else "UNKNOWN")

    def test_nonnull_stored_input_does_not_cover_join_padding(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.distinct_unwrap import stored_unwraps

        base = _snapshot("right", unique=False)
        checked = Projection("result", Expr("column", column="L.k"), error_on_null=True, require_total=True)
        project = Project("unwrap", base.plan.root, (checked,), True)
        snapshot = replace(base, plan=Plan((*base.plan.nodes, project), project.id, ("result",), ()))
        self.assertFalse(stored_unwraps(snapshot))
        bound = TableRowBounds(1, {}, not_null_columns={("L", "k")})
        problem = verify.build_logical_kernel_problem_for_tests(snapshot, snapshot, bound, 5000)
        self.assertEqual(verify.solve(problem, SOLVER, bound, 5000).status, "UNKNOWN")

    def test_returned_distinct_keys_compare_both_unwrap_failure_and_success(self):
        before, after = distinct_unwrap_pair()
        self.compare((before, after), "VERIFIED_BOUNDED", proved=True)
        self.assertTrue(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18))
        both = distinct_unwrap_pair(second=True)
        self.compare(both, "VERIFIED_BOUNDED", proved=True)
        # One more checked column changes only failures. One changed default
        # instead preserves all failures and changes a successful result.
        self.compare((before, both[1]), "COUNTEREXAMPLE", proved=False)
        self.compare((before, distinct_unwrap_pair(fallback=1)[1]), "COUNTEREXAMPLE", proved=False)
        # A map can leave equal occurrences on separate tasks.
        self.compare(distinct_unwrap_pair(mapped=True), "COUNTEREXAMPLE", proved=False)

    def test_unwrap_demand_requires_a_returned_distinct_key_and_complete_drain(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.distinct_unwrap import demanded_keys

        before, _ = distinct_unwrap_pair()
        logical = before.plan.nodes[-1]
        hidden = replace(before, plan=replace(before.plan, output=("v1",)))
        one = Expr("literal", value=1, result_type="Uint64", nullable=False)
        limit = Limit("take", logical.id, one, None, "undefined")
        take = replace(before, plan=replace(before.plan, nodes=(*before.plan.nodes, limit), root=limit.id))
        keep = Filter("keep", logical.id, Expr("literal", value=True, result_type="Bool", nullable=False))
        filtered = replace(before, plan=replace(before.plan, nodes=(*before.plan.nodes, keep), root=keep.id))
        for s in (hidden, take, filtered):
            ValidatedPlan(s)
            self.assertIsNone(demanded_keys(s, s.plan.node_map()))
            result = verify.solve(verify.build_logical_kernel_problem_for_tests(s, s, 1, 4000), SOLVER, 1, 4000)
            self.assertEqual(result.status, "UNKNOWN")

    def test_distinct_across_map_needs_ownership_of_nullable_key(self):
        base = _snapshot()
        scan = base.plan.nodes[0]
        trait = AggregateTrait("L.k", "distinct", "value", "Int64", True, False, False)
        logical = Aggregate("dedup", scan.id, ("L.k",), (trait,), "undefined", True)
        partial = replace(logical, id="partial", phase="intermediate",
                          aggregates=(replace(trait, output="partial_key"),))
        final = replace(logical, input=partial.id, phase="final", keys=("partial_key",),
                        aggregates=(replace(trait, input="partial_key"),))
        stages = (stage("src", [scan.id, partial.id], storage="column"), stage("root", [final.id], [partial.id]))
        cases = (("hash_shuffle", True, "VERIFIED_BOUNDED"), ("map", False, "VERIFIED_BOUNDED"),
                 ("map", True, "COUNTEREXAMPLE"))
        for route, nulls_distinct, expected in cases:
            with self.subTest(route=route, nulls_distinct=nulls_distinct):
                table = replace(base.tables[0], unique_keys=(UniqueKey(("k",), nulls_distinct),))
                plan = Plan((replace(scan, storage="column"), logical), logical.id, ("value",), ())
                before = replace(base, tables=(table,), plan=plan)
                edge = StageEdge("e", "src", "root", 0, 0, 0, route,
                                 keys=("partial_key",) if route == "hash_shuffle" else (),
                                 hash_function="HashV1" if route == "hash_shuffle" else None,
                                 use_spilling=False if route == "hash_shuffle" else None)
                after = replace(before, plan=replace(before.plan, nodes=(scan, partial, final)),
                                stage_graph=StageGraph("root", stages, (edge,)))
                self.compare((before, after), expected, proved=expected == "VERIFIED_BOUNDED")

    def test_broadcast_lookup_requires_global_uniqueness_after_gather(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier import keys

        def pair(route, nulls_distinct):
            _, staged = reduced_probe("left")
            left, right, part, final, join = staged.plan.nodes
            join = replace(join, keys=(JoinKey("L.k", "R.k", True),))
            table = Table("R", (Column("k", "Int64", True),), (UniqueKey(("k",), nulls_distinct),))
            logical = replace(final, input=right.id, phase="undefined")
            base = replace(staged, tables=(staged.tables[0], table))
            before = replace(base, plan=replace(base.plan, nodes=(left, right, logical, join)), stage_graph=None)
            group, probe, lookup = base.stage_graph.edges
            edges = (replace(group, kind=route, parallel=None,
                             keys=("R.k",) if route == "hash_shuffle" else (),
                             hash_function="HashV2" if route == "hash_shuffle" else None,
                             use_spilling=False if route == "hash_shuffle" else None),
                     replace(probe, kind="map", parallel=None),
                     replace(lookup, kind="broadcast", parallel=None))
            after = replace(base, plan=replace(base.plan, nodes=(left, right, part, final, join)),
                            stage_graph=replace(base.stage_graph, edges=edges))
            return before, after

        def check(inputs):
            widths = []

            def observe(scope, node, family):
                if node == "join":
                    widths.extend(len(o.relation.rows) for o in family.outcomes)

            problem = verify.build_problem(*inputs, 2, 5000, after_node_observer=observe, explicit_rows=True)
            return widths, verify.solve(problem, SOLVER, 2, 5000)

        for route, nulls_distinct in (("hash_shuffle", True), ("map", False), ("map", True)):
            inputs = pair(route, nulls_distinct)
            widths, compact = check(inputs)
            with patch.object(keys, "unique_lookup_side", return_value=None):
                ordinary, baseline = check(inputs)
            self.assertEqual(compact.status, baseline.status)
            self.assertGreater(min(ordinary), 2)
            if route == "map" and nulls_distinct:
                # The two tasks may retain separate NULL groups. Broadcasting
                # both must still produce two matches for a NULL probe.
                self.assertEqual(widths, ordinary)
                self.assertEqual(compact.status, "COUNTEREXAMPLE")
                self.assertEqual([row["k"] for row in compact.witness["R"]], [None, None])
            else:
                self.assertEqual(widths, [2, 2])
                self.assertEqual(compact.status, "VERIFIED_BOUNDED")

    def test_hash_join_needs_a_common_hash(self):
        self.compare(joined("full", ("hash_shuffle", "hash_shuffle")), "VERIFIED_BOUNDED", proved=True)
        self.compare(joined("inner", ("hash_shuffle", "hash_shuffle"), ("HashV1", "HashV2")),
                     "COUNTEREXAMPLE", proved=False)

    def test_hash_v2_agrees_for_equal_boolean_and_temporal_keys(self):
        before, after = joined("inner", ("hash_shuffle", "hash_shuffle"), ("HashV2", "HashV2"))
        for dtype in ("Bool", "Date", "Datetime", "Timestamp", "Interval",
                      "Date32", "Datetime64", "Timestamp64", "Interval64"):
            with self.subTest(dtype=dtype):
                tables = tuple(replace(t, columns=(replace(t.columns[0], type=dtype),)) for t in before.tables)
                self.compare((replace(before, tables=tables), replace(after, tables=tables)),
                             "VERIFIED_BOUNDED", proved=True)

    def test_packed_decimal_nan_is_distinct_from_sql_equality_and_null_matching(self):
        types = ("Decimal(10,0)",) * 2
        for kind in ("inner", "left", "left_semi", "left_anti", "mark"):
            with self.subTest(kind=kind):
                pair = decimal_join(kind, types)
                self.compare(pair, "COUNTEREXAMPLE", proved=False)
                for x, y in ((decimal.NAN, decimal.NAN), (None, None), (None, decimal.NAN),
                             (decimal.NAN, None), (decimal.INF, decimal.INF), (1, 1), (2, 1)):
                    problem = verify.build_problem(*pair, 1, explicit_rows=True)
                    result = verify.replay_input(problem, SOLVER, {"L": [{"k": x}], "R": [{"k": y}]}, timeout_ms=4000)
                    self.assertEqual(result.status, "COUNTEREXAMPLE" if x == y == decimal.NAN
                                     else "WITNESS_NOT_REPRODUCED", (kind, x, y, result.reason))

    def test_packed_decimal_comparison_survives_removing_stages(self):
        before, staged = decimal_join("inner", ("Decimal(10,0)",) * 2)
        resolved = ValidatedPlan(staged).snapshot
        folded = replace(resolved, stage_graph=None)
        self.assertIs(ValidatedPlan(resolved).snapshot, resolved)
        self.assertFalse(before.plan.nodes[-1].keys[0].equal_nan)
        self.assertTrue(folded.plan.nodes[-1].keys[0].equal_nan)
        problem = verify.build_logical_kernel_problem_for_tests(before, folded, 1)
        self.assertEqual(verify.solve(problem, SOLVER, 1, 4000).status, "COUNTEREXAMPLE")
        self.assertIsNone(proven_observation(before, folded, before_evaluation=True, row_bound=10**18,
                                             schemas=(ValidatedPlan(before).schemas, ValidatedPlan(folded).schemas)))
        for invalid, equal_nulls in ((_snapshot(), False), (before, True)):
            left, right, join = invalid.plan.nodes
            bad = replace(join.keys[0], equal_nan=True, equal_nulls=equal_nulls)
            plan = replace(invalid.plan, nodes=(left, right, replace(join, keys=(bad,))))
            with self.assertRaisesRegex(SnapshotError, "stored Decimal equality"):
                ValidatedPlan(replace(invalid, plan=plan))

    def test_packed_comparisons_reject_unmodeled_decimal_conversions(self):
        for kind, types, message in (
            ("mark", ("Decimal(10,0)", "Decimal(12,1)"), "lossy Decimal mark"),
            ("inner", ("Decimal(35,0)", "Decimal(35,1)"), "alignment would exceed"),
        ):
            with self.subTest(kind=kind):
                _, staged = decimal_join(kind, types)
                with self.assertRaisesRegex(SnapshotError, message):
                    ValidatedPlan(staged)

    def test_packed_key_needs_finite_intermediates_as_well_as_finite_inputs(self):
        # A small version of the revenue expression in TPC-H Q15.
        dtype = "Decimal(4,2)"
        before, staged = decimal_join("inner", (dtype, dtype), nullable=False)
        left, right, join = before.plan.nodes
        columns = tuple(Column(k, dtype, False) for k in ("price", "discount"))
        tables = (replace(before.tables[0], columns=columns), before.tables[1])
        one = Expr("literal", result_type=dtype, nullable=False, value=decimal.Literal(decimal.FINITE, 100))
        factor = Expr("sub", (one, Expr("column", column="discount")), result_type=dtype, nullable=False)
        amount = Expr("mul", (Expr("column", column="price"), factor), result_type=dtype, nullable=False)
        scan = replace(left, id="items", columns=tuple(ScanColumn(k.name, k.name) for k in columns))
        project = Project(left.id, scan.id, (Projection("L.k", amount),), False)
        plan = replace(before.plan, nodes=(scan, project, right, join))
        first, *others = staged.stage_graph.stages
        graph = replace(staged.stage_graph, stages=(replace(first, nodes=(scan.id, project.id)), *others))
        pair = replace(before, tables=tables, plan=plan), replace(staged, tables=tables, plan=plan, stage_graph=graph)

        def limits(price, discount):
            return TableRowBounds(2, {}, decimal_abs_sums={("L", "price"): price, ("L", "discount"): discount})

        # Even two inputs strictly inside their storage range can
        # overflow the subtraction. Multiplication by zero then gives NaN.
        bound = limits(0, 9900)
        problem = verify.build_problem(*pair, bound, 5000, use_physical_congruence=True)
        rows = {"L": [{"price": 0, "discount": -9900}], "R": [{"k": decimal.NAN}]}
        self.assertEqual(verify.replay_input(problem, SOLVER, rows, timeout_ms=5000).status, "COUNTEREXAMPLE")
        # Check both arithmetic boundaries. A failure to certify finiteness
        # does not by itself establish the existence of a counterexample.
        for price, discount, fits in ((0, 9899, True), (0, 9900, False),
                                      (4999, 100, True), (5000, 100, False)):
            with self.subTest(price=price, discount=discount):
                proof = verify.build_problem(*pair, limits(price, discount), 5000,
                                             use_physical_congruence=True, structural_only=True)
                self.assertEqual(proof is not None, fits)

    def test_same_stored_decimal_cannot_split_just_because_scales_differ(self):
        pair = decimal_join("left_semi", ("Decimal(10,0)", "Decimal(12,1)"),
                            ("hash_shuffle", "hash_shuffle"), nullable=False)
        # A nonzero finite match has different coefficients. On zero
        # and either infinity, the hash sees identical bits. The lossy
        # conversion on the right rejects NaN, as does SQL equality.
        for coefficient in (0, decimal.INF, -decimal.INF):
            with self.subTest(coefficient=coefficient):
                problem = verify.build_problem(*pair, 1, use_physical_congruence=False)
                for table in ("L", "R"):
                    row, = problem.witness[table]
                    problem.script.assert_global(row.present)
                    problem.script.assert_global(smt.eq(row.cells["k"].value, smt.int_value(coefficient)))
                self.assertEqual(verify.query_solver(problem, SOLVER, timeout_ms=4000).status, "unsat")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_decimal_shuffle_precedes_join_conversion(self):
        low, high = "Decimal(10,0)", "Decimal(12,1)"

        def pair(kind, types, routes=("hash_shuffle", "hash_shuffle")):
            return decimal_join(kind, types, routes, nullable=False)

        # The same-scale hash agrees on routing. The two comparisons
        # still disagree when the packed Decimal on each side is NaN.
        same_scale = pair("full", (low, "Decimal(12,0)"))
        self.compare(same_scale, "COUNTEREXAMPLE", proved=False)
        finite = TableRowBounds(2, {}, decimal_abs_sums={("L", "k"): 2 * (10**10 - 1)})
        problem = verify.build_problem(*same_scale, finite, 4000, use_physical_congruence=True)
        self.assertEqual(verify.solve(problem, SOLVER, finite, 4000).status, "VERIFIED_BOUNDED")
        self.assertEqual(problem.mismatch_branches[0].name, "physical_plan_congruence")
        facts, = self.placement_checks(same_scale, "distributed_join_ownership", finite)
        self.assertEqual((facts["hash_function"], facts["key_types"]), ("HashV2", ("Decimal(scale=0)",)))
        for kind in ("left_semi", "left_anti"):
            for types in ((low, high), (high, low)):
                with self.subTest(kind=kind, types=types):
                    shuffled = pair(kind, types)
                    self.compare(shuffled, "COUNTEREXAMPLE", proved=False)
                    # Broadcast avoids the routing error. A strict cast
                    # from high to low drops NaN while widening retains it.
                    self.compare(pair(kind, types, ("map", "broadcast")),
                                 "VERIFIED_BOUNDED" if types[0] == low else "COUNTEREXAMPLE",
                                 proved=types[0] == low)

                    # Restrict the symbolic routing to the two outputs observed
                    # by routing_ut for these concrete stored coefficients.
                    original = stages.Router.key_task
                    for number, split in ((1, True), (3, False)):
                        def routed(router, function, keys, row):
                            task = original(router, function, keys, row)
                            dtype = row.values[keys[0]].type
                            router.script.assert_global(smt.eq(task, smt.bool_value(split and dtype == high)))
                            return task

                        with patch.object(stages.Router, "key_task", routed):
                            problem = verify.build_problem(*shuffled, 1, use_physical_congruence=False)
                        for table, dtype in zip(("L", "R"), types):
                            row, = problem.witness[table]
                            coefficient = number if dtype == low else number * 10
                            problem.script.assert_global(row.present)
                            problem.script.assert_global(smt.eq(row.cells["k"].value, smt.int_value(coefficient)))
                        self.assertEqual(verify.query_solver(problem, SOLVER, timeout_ms=4000).status,
                                         "sat" if split else "unsat")

    def test_fused_column_input_restores_only_the_missing_map(self):
        for side in (0, 1):
            logical = _snapshot("inner", unique=False)
            left, right, join = logical.plan.nodes
            scans = tuple(replace(node, storage="column") for node in (left, right))
            logical = replace(logical, plan=replace(logical.plan, nodes=(*scans, join)))
            read, remote = scans[side].id, scans[1 - side].id
            broadcast = StageEdge("e", "b", "j", 0, 0, 0, "broadcast")
            fused = stage("j", [read, "join"], [remote], "column")
            graph = StageGraph("j", (stage("b", [remote], storage="column"), fused), (broadcast,))
            restored = split_fused_inputs(logical.plan, graph, {1: read})
            self.assertEqual(restored.stages[1].inputs, ("L", "R"))
            self.assertEqual([(edge.kind, edge.consumer_input) for edge in restored.edges],
                             [("broadcast", 1 - side), ("map", side)])
            self.compare((logical, replace(logical, stage_graph=restored)), "VERIFIED_BOUNDED", proved=True)
            with self.assertRaises(SnapshotError):
                ValidatedPlan(replace(logical, stage_graph=graph))
            for bad in (replace(fused, source_storage="row"), replace(fused, inputs=(read,)),
                        replace(fused, nodes=(read, read, "join"))):
                with self.assertRaises(SnapshotError):
                    split_fused_inputs(logical.plan, replace(graph, stages=(graph.stages[0], bad)), {1: read})
            for bad in (replace(broadcast, kind="map"), replace(broadcast, consumer_input=False)):
                with self.assertRaises(SnapshotError):
                    split_fused_inputs(logical.plan, replace(graph, edges=(bad,)), {1: read})
            with self.assertRaises(SnapshotError):
                split_fused_inputs(logical.plan, graph, {1: remote})

    def test_shard_placement_survives_selection_and_a_right_broadcast(self):
        original, _ = joined("inner", ("map", "broadcast"))
        ltable, rtable = original.tables
        ltable = replace(ltable, unique_keys=(UniqueKey(("k",), False),), primary_key=("k",),
                         uniform_column_shard_keys=("k",), columns=(Column("k", "Int64", False),))
        left, right, join = original.plan.nodes
        other = replace(right, id="B", columns=(ScanColumn("k", "B.k"),))
        present = Expr("exists", args=(Expr("column", column="L.k"),))
        selected = Filter("selected", "L", present)
        cross = replace(join, id="cross", left=selected.id, right=other.id, kind="cross", keys=())
        join = replace(join, left=cross.id)
        plan = replace(original.plan, nodes=(left, selected, right, other, cross, join))
        before = replace(original, tables=(ltable, rtable), plan=plan)
        stages = (stage("l", ["L", selected.id], storage="column"), stage("b", ["B"], storage="column"),
                  stage("r", ["R"], storage="column"), stage("x", ["cross"], [selected.id, "B"]),
                  stage("root", ["join"], ["cross", "R"]))
        edges = (StageEdge("lx", "l", "x", 0, 0, 0, "map"), StageEdge("bx", "b", "x", 0, 0, 1, "broadcast"),
                 StageEdge("xj", "x", "root", 0, 0, 0, "map"),
                 StageEdge("rj", "r", "root", 0, 0, 1, "hash_shuffle", ("R.k",), "ColumnShardHashV1", False))
        after = replace(before, stage_graph=StageGraph("root", stages, edges))
        self.compare((before, after), "VERIFIED_BOUNDED", proved=True)
        cross, match = self.placement_checks((before, after), "distributed_join_ownership")
        self.assertEqual((cross["node"], cross["owner"]), ("cross", "left"))
        self.assertEqual((match["hash_function"], match["left_input"]), ("ColumnShardHashV1", "map"))
        self.assertEqual((match["uniform_shard_stage"], match["uniform_shard_keys"]), ("l", ("L.k",)))
        wrong = (replace(edges[0], kind="broadcast"), replace(edges[1], kind="map"), *edges[2:])
        with self.assertRaisesRegex(SnapshotError, "uniform shard keys"):
            ValidatedPlan(replace(after, stage_graph=replace(after.stage_graph, edges=wrong)))

    def test_stream_lookup_inherits_probe_tasks_but_not_fetched_key_values(self):
        logical, staged = joined("inner", ("map", "hash_shuffle"), (None, "ColumnShardHashV1"))
        left, right, join = logical.plan.nodes
        probe = replace(logical.tables[0], columns=logical.tables[1].columns, primary_key=("k",),
                        unique_keys=(UniqueKey(("k",), False),), uniform_column_shard_keys=("k",))
        target = replace(probe, name="T", columns=probe.columns + (Column("payload", "Int64", False),),
                         uniform_column_shard_keys=())
        scan = replace(left, id="scan", columns=(ScanColumn("k", "probe"),))
        graph = staged.stage_graph
        lookup_stage = stage("a", ["L"], ["scan"])
        stream = StageEdge("probe", "source", "a", 0, 0, 0, "stream_lookup")
        graph = replace(graph, stages=(stage("source", ["scan"], storage="column"), lookup_stage, *graph.stages[1:]),
                        edges=(stream, *graph.edges))
        for field in ("k", "payload"):
            lookup = PointLookup("L", "scan", "T", (LookupKey("probe", "k"),), (ScanColumn(field, "L.k"),))
            plan = replace(logical.plan, nodes=(scan, lookup, right, join))
            before = replace(logical, tables=(probe, target, logical.tables[1]), plan=plan)
            after = replace(before, stage_graph=graph)
            expected = "VERIFIED_BOUNDED" if field == "k" else "COUNTEREXAMPLE"
            self.compare((before, after), expected, proved=False)
            wrong = replace(graph.edges[-1], hash_function="HashV2")
            broken = replace(after, stage_graph=replace(graph, edges=(*graph.edges[:-1], wrong)))
            self.compare((before, broken), "COUNTEREXAMPLE", proved=False)
        # A layout on the fetched table cannot substitute for the probe's.
        with self.assertRaisesRegex(SnapshotError, "uniform shard keys"):
            ValidatedPlan(replace(after, tables=(replace(probe, uniform_column_shard_keys=()),
                                                replace(target, uniform_column_shard_keys=("k",)), logical.tables[1])))

    def test_shard_layout_does_not_prove_a_recomputed_key_follows_the_scan(self):
        logical, staged = joined("inner", ("hash_shuffle", "map"), ("ColumnShardHashV1", None))
        probe, storage = logical.tables
        storage = replace(storage, unique_keys=(UniqueKey(("k",), False),), primary_key=("k",),
                          uniform_column_shard_keys=("k",))
        left, right, join = logical.plan.nodes
        output = "R.k"
        # A true alias carries the scan's hash. Even reusing the original
        # column name cannot establish that fact for a computed value.
        for key, expression, expected in (
                ("stored", Expr("column", column="stored"), "VERIFIED_BOUNDED"),
                (output, Expr("literal", result_type="Int64", value=0, nullable=False), "COUNTEREXAMPLE")):
            scan = replace(right, columns=(ScanColumn("k", key),))
            projected = Project("p", scan.id, (Projection(output, expression),), True)
            plan = replace(logical.plan, nodes=(left, scan, projected, replace(join, right="p")))
            before = replace(logical, plan=plan, tables=(probe, storage))
            graph = staged.stage_graph
            root = replace(graph.stages[-1], inputs=(left.id, projected.id))
            via = stage("via", ["p"], [scan.id])
            incoming = StageEdge("via", "b", "via", 0, 0, 0, "map")
            edge, mapped = graph.edges
            edges = (incoming, edge, replace(mapped, producer="via"))
            after = replace(before, stage_graph=replace(graph, stages=(*graph.stages[:-1], via, root), edges=edges))
            self.compare((before, after), expected, proved=expected == "VERIFIED_BOUNDED")
            # A second shuffle breaks the task-index lineage.
            shuffled = replace(incoming, kind="hash_shuffle", keys=(key,), hash_function="HashV2", use_spilling=False)
            with self.assertRaisesRegex(SnapshotError, "task-preserving path"):
                ValidatedPlan(replace(after, stage_graph=replace(after.stage_graph, edges=(shuffled, *edges[1:]))))

    def test_column_store_shuffle_uses_the_mapped_scans_ordered_catalog_keys(self):
        logical, staged = joined("inner", ("hash_shuffle", "map"), ("ColumnShardHashV1", None))
        pk = ("k", "v")
        probe, storage = logical.tables
        tables = (replace(probe, columns=(*probe.columns, Column("v", "Int64", False))),
                  replace(storage, columns=(*storage.columns, Column("v", "Int64", False)),
                          unique_keys=(UniqueKey(pk, False),), primary_key=pk, uniform_column_shard_keys=pk))
        left, right, join = logical.plan.nodes
        scans = tuple(replace(n, columns=(*n.columns, ScanColumn("v", n.id + ".v"))) for n in (left, right))
        joined_keys = (*join.keys, JoinKey("L.v", "R.v"))
        plan = replace(logical.plan, nodes=(*scans, replace(join, keys=joined_keys)))
        before = replace(logical, tables=tables, plan=plan)
        edge, mapped = staged.stage_graph.edges
        for keys, expected in ((("L.k", "L.v"), "VERIFIED_BOUNDED"), (("L.v", "L.k"), "COUNTEREXAMPLE")):
            graph = replace(staged.stage_graph, edges=(replace(edge, keys=keys), mapped))
            after = replace(before, stage_graph=graph)
            self.compare((before, after), expected, proved=expected == "VERIFIED_BOUNDED")
        with self.assertRaisesRegex(SnapshotError, "ordered storage keys"):
            ValidatedPlan(replace(before, stage_graph=staged.stage_graph))
        with self.assertRaisesRegex(SnapshotError, "catalog's uniform shard keys"):
            ValidatedPlan(replace(after, tables=(tables[0], replace(tables[1], uniform_column_shard_keys=()))))

    def test_passive_double_preserves_the_function_and_argument_positions(self):
        before = ValidatedPlan(passive_double_snapshot())
        calc = next(c.expression for n in before.snapshot.plan.nodes if isinstance(n, Project)
                    for c in n.columns if c.expression.kind == "opaque_double")
        arguments = tuple(a.column for a in calc.args)
        cases = ((calc.fingerprint, arguments, True), (calc.fingerprint + "changed", arguments, False),
                 (calc.fingerprint, ("a.x", "a.y", "a.k"), False))
        for fingerprint, columns, expected in cases:
            after = ValidatedPlan(passive_double_snapshot(fingerprint, argument_columns=columns, staged=True))
            self.assertEqual(physical_congruence.proves_endpoint(before, after, 10**9), expected)

    def test_map_after_group_preserves_the_ordered_shuffle_keys(self):
        logical, physical = joined("full", ("hash_shuffle", "hash_shuffle"))
        tables = tuple(replace(t, columns=(Column("k", "Int64", True), Column("v", "Int64", True))) for t in logical.tables)
        a, b = (replace(n, columns=(*n.columns, ScanColumn("v", n.id + ".v"))) for n in logical.plan.nodes[:2])
        keys = ("L.k", "L.v")
        group = Aggregate("g", a.id, keys, (), "undefined", False)
        join = replace(logical.plan.nodes[-1], left=group.id, keys=(JoinKey("L.k", "R.k"), JoinKey("L.v", "R.v")))
        before = replace(logical, tables=tables, plan=Plan((a, group, b, join), join.id, (*keys, "R.k", "R.v"), ()))
        partial = replace(group, id="p", phase="intermediate")
        final = replace(group, input=partial.id, phase="final")
        stages = (stage("a", [a.id, partial.id], storage="column"), stage("g", [final.id], [partial.id]),
                  stage("b", [b.id], storage="column"), stage("root", [join.id], [final.id, b.id]))
        left, right = physical.stage_graph.edges
        mapped = StageEdge("mapped", "g", "root", 0, 0, 0, "map")
        # Each receiver has just one shuffle. An optional HashV1 key may
        # use row encoding at one receiver and tagged blocks at the other.
        original, swapped = ("R.k", "R.v"), ("R.v", "R.k")
        for fields, lhs, rhs, optional, expected in (
            (original, "HashV1", "HashV1", False, True),
            (swapped, "HashV1", "HashV1", False, False),
            (original, "HashV1", "HashV1", True, False),
            (original, "HashV2", "HashV2", True, True),
            (swapped, "HashV2", "HashV2", True, False),
            (original, "HashV1", "HashV2", False, False),
        ):
            schema = tuple(replace(t, columns=tuple(replace(c, nullable=optional) for c in t.columns)) for t in tables)
            source = replace(before, tables=schema)
            shuffle = replace(left, consumer="g", keys=keys, hash_function=lhs)
            edges = (shuffle, mapped, replace(right, keys=fields, hash_function=rhs))
            after = replace(source, plan=replace(source.plan, nodes=(a, partial, final, b, join)),
                            stage_graph=StageGraph("root", stages, edges))
            with self.subTest(fields=fields, lhs=lhs, rhs=rhs, optional=optional):
                self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(source), ValidatedPlan(after), 1000), expected)
                problem = verify.build_problem(source, after, 1, 4000)
                self.assertEqual(verify.solve(problem, SOLVER, 1, 4000).status, "VERIFIED_BOUNDED" if expected else "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_second_probe_can_reuse_a_hash_only_on_the_original_key(self):
        for mark in (False, True):
            logical, physical = joined("left_semi", ("hash_shuffle", "hash_shuffle"))
            a, b, first = logical.plan.nodes
            tables = (*logical.tables, replace(logical.tables[1], name="T"))
            tables = (replace(tables[0], columns=(*tables[0].columns, Column("v", "Int64", True))), *tables[1:])
            a = replace(a, columns=(*a.columns, ScanColumn("v", "L.v")))
            third = Scan("T", "T", (ScanColumn("k", "T.k"),), None, None)
            probe = replace(first, id="second", left="carry", right=third.id, kind="left_anti",
                            keys=(JoinKey("alias", "T.k"),))
            if mark:
                first = MarkJoin(first.id, first.left, first.right, first.keys, (), "hit")
            stages = (*physical.stage_graph.stages[:2],
                      stage("first", [first.id, "carry"], [a.id, b.id]),
                      stage("third", [third.id], storage="column"), stage("root", [probe.id], ["carry", third.id]))
            edges = tuple(replace(e, consumer="first") for e in physical.stage_graph.edges)
            mapped = StageEdge("mapped", "first", "root", 0, 0, 0, "map")
            # The first stage has two HashV1 inputs and therefore uses
            # row hashing. A single later HashV1 may use tagged blocks.
            for key, version, nullable, expected in (("L.k", "HashV1", False, True), ("L.v", "HashV1", False, False),
                                                     ("L.k", "HashV2", False, False), ("L.k", "HashV1", True, False)):
                with self.subTest(mark=mark, key=key, version=version, nullable=nullable):
                    columns = (Projection("alias", Expr("column", column=key)),)
                    if mark:
                        columns += (Projection("seen", Expr("column", column="hit")),)
                    carry = Project("carry", first.id, columns, False)
                    plan = Plan((a, b, first, carry, third, probe), probe.id, tuple(c.output for c in columns), ())
                    t = replace(tables[2], columns=(Column("k", "Int64", nullable),))
                    before = Snapshot((*tables[:2], t), plan, unordered_result=True)
                    routed = replace(edges[1], id="last", producer="third", consumer="root", keys=("T.k",), hash_function=version)
                    after = replace(before, stage_graph=StageGraph("root", stages, (*edges, mapped, routed)))
                    self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18),
                                     expected)
                    problem = verify.build_problem(before, after, 1, 5000)
                    self.assertEqual(verify.solve(problem, SOLVER, 1, 5000).status,
                                     "VERIFIED_BOUNDED" if expected else "COUNTEREXAMPLE")

    def test_semijoin_needs_a_representative_for_every_probe_key(self):
        for numbered in (False, True):
            for kind in ("left_semi", "left_anti", "inner"):
                with self.subTest(kind=kind, numbered=numbered):
                    pair = reduced_probe(kind, numbered=numbered)
                    safe = kind != "inner"
                    self.assertEqual(physical_congruence.proves_endpoint(*map(ValidatedPlan, pair), 10**18), safe)
                    self.compare(pair, "VERIFIED_BOUNDED" if safe else "COUNTEREXAMPLE", proved=safe)
        for change in ({"count": 0}, {"partition": ()}):
            self.compare(reduced_probe("left_semi", numbered=True, **change), "COUNTEREXAMPLE", proved=False)

    def test_row_number_order_cannot_reach_a_limit_through_integer_grouping(self):
        _, staged = reduced_probe("left_semi", numbered=True)
        left, right, numbered, selected, join = staged.plan.nodes
        group = Aggregate("counts", selected.id, ("R.k",), (
            AggregateTrait("pos", "count", "n", "Uint64", False, False, False),
        ), "undefined", False)
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        prefix = Limit("take", group.id, one, None, "final")

        def plan(reduce):
            middle = (group, prefix) if reduce else (replace(prefix, input=selected.id),)
            nodes = (left, right, numbered, selected, *middle, replace(join, right=prefix.id))
            a, b, _, _ = staged.stage_graph.stages
            stages = (a, b, stage("reduce", [node.id for node in nodes[2:-1]], [right.id]),
                      stage("root", [join.id], [left.id, prefix.id]))
            return replace(staged, plan=replace(staged.plan, nodes=nodes),
                           stage_graph=replace(staged.stage_graph, stages=stages))

        ValidatedPlan(plan(True))
        with self.assertRaisesRegex(SnapshotError, "Window order"):
            ValidatedPlan(plan(False))

    def test_rank_requires_the_entire_partition_on_one_task(self):
        shuffle = {"kind": "hash_shuffle", "keys": ["id"], "hash_function": "HashV2", "use_spilling": False}
        for partition, route, expected in (([], {"kind": "union_all", "parallel": False}, "VERIFIED_BOUNDED"),
                                           (["id"], shuffle, "VERIFIED_BOUNDED"), ([], shuffle, "COUNTEREXAMPLE")):
            with self.subTest(partition=partition, route=route):
                initial, final = rank_spec(1), staged_rank_spec(route, rank_count=1)
                for snapshot, name in ((initial, "initial_rank"), (final, "physical_rank")):
                    rank = snapshot["plan"]["nodes"][-1]["columns"][-1]["expression"]
                    rank["partition_by"] = partition
                    rank["window_name"] = name
                self.compare((parse_snapshot(initial), parse_snapshot(final)), expected,
                             proved=expected == "VERIFIED_BOUNDED")

    def test_aggregate_merge_and_nullable_pushed_predicate(self):
        self.compare(aggregate_pair(), "VERIFIED_BOUNDED", proved=True)
        self.compare(aggregate_pair(final_function="max"), "COUNTEREXAMPLE", proved=False)
        # Including NULL changes filter membership, although SUM in this fixture ignores it.
        self.compare(aggregate_pair(missing=True), "VERIFIED_BOUNDED", proved=False)

    def test_nullable_filter_default_is_observable(self):
        logical, physical = aggregate_pair(missing=True)
        scan, where, _ = logical.plan.nodes
        before = replace(logical, plan=Plan((scan, where), where.id, ("L.k",), ()))
        pushed = physical.plan.nodes[0]
        after = replace(physical, plan=Plan((pushed,), pushed.id, ("L.k",), ()),
                        stage_graph=StageGraph("s", (stage("s", [pushed.id], storage="column"),), ()))
        self.compare((before, after), "COUNTEREXAMPLE", proved=False)

    def test_unordered_local_fetch_must_cover_the_global_skip_and_take(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        outer = Limit("global", scan.id, one, one, "undefined")
        before = replace(base, plan=Plan((scan, outer), outer.id, ("L.k",), ()))
        for pushed in (False, True):
            for cap in (1, 2, 3):
                size = replace(one, value=cap)
                local = ((replace(scan, pushed_limit=size),) if pushed else
                         (scan, Limit("local", scan.id, size, None, "intermediate")))
                end = replace(outer, input=local[-1].id, phase="final")
                graph = StageGraph("root", (stage("source", [n.id for n in local], storage="column"),
                                            stage("root", [end.id], [end.input])),
                                   (StageEdge("gather", "source", "root", 0, 0, 0, "union_all", parallel=False),))
                after = replace(before, plan=replace(before.plan, nodes=(*local, end)), stage_graph=graph)
                with self.subTest(pushed=pushed, cap=cap):
                    self.compare((before, after), "VERIFIED_BOUNDED" if cap >= 2 else "COUNTEREXAMPLE", proved=cap >= 2)

    def test_local_cap_after_filtered_mark_join_keeps_each_selected_occurrence(self):
        base, routed = joined("inner", ("map", "broadcast"))
        left, right, join = base.plan.nodes
        mark = MarkJoin(join.id, left.id, right.id, join.keys, (), "hit")
        keep = Filter("selected", mark.id, Expr("column", column="hit"))
        k = Expr("literal", result_type="Uint64", nullable=False, value=2)
        end = Limit("global", keep.id, k, None, "undefined")
        head = (left, right, mark)
        before = replace(base, plan=Plan((*head, keep, end), end.id, ("L.k",), ()))

        def physical(cap, *, above=True):
            take = Limit("take", keep.id if above else mark.id, replace(k, value=cap), None, "intermediate")
            local = (keep, take) if above else (take, replace(keep, input=take.id))
            final = replace(end, input=local[-1].id, phase="final")
            graph = routed.stage_graph
            stages = (*graph.stages[:-1], stage("root", [mark.id, *(q.id for q in local)], [left.id, right.id]),
                      stage("client", [final.id], [final.input]))
            edge = StageEdge("gather", "root", "client", 0, 0, 0, "union_all", parallel=False)
            plan = replace(before.plan, nodes=(*head, *local, final))
            return replace(before, plan=plan, stage_graph=StageGraph("client", stages, (*graph.edges, edge)))

        for cap in (1, 2):
            after = physical(cap)
            safe = cap == 2
            self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18), safe)
            self.compare((before, after), "VERIFIED_BOUNDED" if safe else "COUNTEREXAMPLE", proved=safe)
        # A filter above the cap can discard all the selected rows.
        flipped = physical(2, above=False)
        self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(flipped), 10**18))
        self.compare((before, physical(1, above=False)), "COUNTEREXAMPLE", proved=False)

    def test_closed_scalar_limit_keeps_one_shared_choice_and_all_eligible_values(self):
        def col(name):
            return Expr("column", column=name)

        table = Table("A", (Column("x", "Int64", True), Column("y", "Int64", True)), ())
        probe = Table("B", (Column("n", "Int64", False),), ())
        scan = Scan("read", "A", (ScanColumn("x", "x"), ScanColumn("y", "y")), None, None)
        left = Scan("probe", "B", (ScanColumn("n", "n"),), None, None)
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        limit = Limit("choose", scan.id, one, None, "undefined")
        use = Filter("selected", left.id, Expr("eq", (col("n"), col("value"))))
        scalar = ScalarSubplan("value", limit.id, SubplanOutput("x", "Int64", True), (use.id,), ())
        initial = Snapshot((table, probe), Plan((scan, limit, left, use), use.id, ("n",), (scalar,)))
        outputs = (Projection("x", col("x")), Projection("y", col("y")), Projection("one", one))
        fields = Project("fields", limit.id, outputs, True)
        count = AggregateTrait("one", "count", "c", "Uint64", False, False, False)
        minimum = AggregateTrait("x", "min", "m", "Int64", True, False, False)
        check = Projection("value", col("v"), require_at_most_one="count")
        total = Project("check", "final", (check,), True)
        join = Join("join", left.id, total.id, "inner", (JoinKey("n", "value"),),
                    Expr("literal", result_type="Bool", nullable=False, value=True))
        stages = (stage("read", [scan.id], storage="column"), stage("choose", [limit.id, fields.id, "partial"], [scan.id]),
                  stage("result", ["final", total.id], ["partial"]), stage("left", [left.id], storage="column"),
                  stage("root", [join.id], [left.id, total.id]))
        edges = (StageEdge("gather", "read", "choose", 0, 0, 0, "union_all", parallel=False),
                 StageEdge("finish", "choose", "result", 0, 0, 0, "union_all", parallel=False),
                 StageEdge("forward", "left", "root", 0, 0, 0, "map"),
                 StageEdge("share", "result", "root", 0, 0, 1, "broadcast"))

        def routed(field="x", *, offset=None, count_rows=1):
            partial = Aggregate("partial", fields.id, (), (count, replace(minimum, input=field)), "intermediate", False)
            final = Aggregate("final", partial.id, (), (replace(count, input="c", function="sum", output="count"),
                                                        replace(minimum, input="m", output="v")), "final", False)
            read = replace(scan, pushed_limit=one)
            selected = replace(limit, phase="final", count=replace(one, value=count_rows), offset=offset)
            plan = Plan((read, selected, fields, partial, final, total, left, join), join.id, ("n",), ())
            return Snapshot(initial.tables, plan, stage_graph=StageGraph("root", stages, edges))

        for after, same in ((routed(), True), (routed("y"), False), (routed(offset=one), False)):
            self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(initial), ValidatedPlan(after), 10**18), same)
            self.compare((initial, after), "VERIFIED_BOUNDED" if same else "COUNTEREXAMPLE", proved=same)
        self.assertFalse(physical_congruence.proves_endpoint(
            ValidatedPlan(initial), ValidatedPlan(routed(count_rows=2)), 10**18))

    def test_global_count_of_gathered_prefix_requires_enough_rows_per_shard(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        two = Expr("literal", result_type="Uint64", nullable=False, value=2)
        limit = Limit("take", scan.id, two, None, "undefined")
        values = Project("values", limit.id, (Projection("k", Expr("column", column="L.k")),
                                              Projection("unit", replace(two, value=1))), True)
        count = AggregateTrait("unit", "count", "n", "Uint64", False, False, False)
        total = Aggregate("total", values.id, (), (count,), "undefined", False)
        before = replace(base, plan=Plan((scan, limit, values, total), total.id, ("n",), ()))
        stages = (stage("read", [scan.id], storage="column"), stage("prefix", [limit.id, values.id], [scan.id]),
                  stage("root", [total.id], [values.id]))
        edges = (StageEdge("gather", "read", "prefix", 0, 0, 0, "union_all", parallel=False),
                 StageEdge("finish", "prefix", "root", 0, 0, 0, "union_all", parallel=False))
        for cap, field, safe in ((2, "unit", True), (2**32 + 1, "unit", True), (1, "unit", False), (2, "k", False)):
            read = replace(scan, pushed_limit=replace(two, value=cap))
            final = replace(total, phase="final", aggregates=(replace(count, input=field),))
            plan = replace(before.plan, nodes=(read, replace(limit, phase="final"), values, final))
            after = replace(before, plan=plan, stage_graph=StageGraph("root", stages, edges))
            self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18), safe)
            self.compare((before, after), "VERIFIED_BOUNDED" if safe else "COUNTEREXAMPLE", proved=safe)

    def test_count_after_merged_top_keeps_enough_occurrences_and_requires_nonnull_inputs(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        two = Expr("literal", result_type="Uint64", nullable=False, value=2)
        order = (SortOrder("L.k", True, True),)
        sort = Sort("sorted", scan.id, order, None, "undefined")
        project = Project("pass", sort.id, (Projection("k", Expr("column", column="L.k")),), True)
        take = Limit("take", project.id, two, None, "undefined")
        unit = Expr("void", result_type="Void", nullable=False)
        fields = Project("values", take.id, (Projection("k", Expr("column", column="k")), Projection("unit", unit)), True)
        count = AggregateTrait("unit", "count", "n", "Uint64", False, False, False)
        total = Aggregate("total", fields.id, (), (count,), "undefined", False)
        before = replace(base, plan=Plan((scan, sort, project, take, fields, total), total.id, ("n",), ()))
        final = replace(total, input="partial", aggregates=(replace(count, input="p", function="sum"),), phase="final")
        stages = (stage("read", [scan.id, sort.id], storage="column"),
                  stage("prefix", [project.id, take.id, fields.id, "partial"], [sort.id]),
                  stage("root", [final.id], ["partial"]))
        edges = (StageEdge("merge", "read", "prefix", 0, 0, 0, "merge", order=order),
                 StageEdge("finish", "prefix", "root", 0, 0, 0, "union_all", parallel=False))
        for cap, field, safe in ((2, "unit", True), (3, "unit", True), (1, "unit", False), (2, "k", False)):
            with self.subTest(cap=cap, field=field):
                local = replace(sort, phase="intermediate", limit=replace(two, value=cap))
                partial = replace(total, id="partial", aggregates=(replace(count, input=field, output="p"),), phase="intermediate")
                nodes = (scan, local, project, replace(take, phase="final"), fields, partial, final)
                after = replace(base, plan=replace(before.plan, nodes=nodes), stage_graph=StageGraph("root", stages, edges))
                self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18), safe)
                self.compare((before, after), "VERIFIED_BOUNDED" if safe else "COUNTEREXAMPLE", proved=safe)

    def test_task_items_limit_uses_the_shard_reader_width(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        for cap, effective in ((2**32 - 1, 2**32 - 1), (2**32, None), (2**32 + 1, None), (2**64 - 1, None)):
            k = Expr("literal", result_type="Uint64", nullable=False, value=cap)
            top = Limit("global", scan.id, k, None, "undefined")
            before = replace(base, plan=Plan((scan, top), top.id, ("L.k",), ()))
            read = replace(scan, pushed_limit=k)
            graph = StageGraph("root", (stage("source", [read.id], storage="column"), stage("root", [top.id], [read.id])),
                               (StageEdge("gather", "source", "root", 0, 0, 0, "union_all", parallel=False),))
            after = replace(before, plan=replace(before.plan, nodes=(read, replace(top, phase="final"))), stage_graph=graph)
            with self.subTest(cap=cap):
                self.assertEqual(read.task_items_limit.value if read.task_items_limit else None, effective)
                self.compare((before, after), "VERIFIED_BOUNDED", proved=True)
            if cap == 2**32 + 1:
                from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds

                # Inject the pre-63627 bug explicitly. A reader taking one
                # row is safe only when this table itself has at most one.
                truncated = replace(read, pushed_limit=replace(k, value=1))
                after = replace(after, plan=replace(after.plan, nodes=(truncated, replace(top, phase="final"))))
                self.compare((before, after), "COUNTEREXAMPLE", proved=False)
                limited = TableRowBounds(10**18, {scan.table: 1})
                self.assertTrue(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), limited))
                unrelated = TableRowBounds(10**18, {base.tables[1].name: 1})
                self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), unrelated))

    def test_nested_client_limit_checks_every_gather_and_storage_prefix(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        two = Expr("literal", result_type="Uint64", nullable=False, value=2)
        big = replace(two, value=2**32 + 1)
        for cap, intermediate, skip, equal in ((2**32, 2, None, True), (2**32 + 1, 2, None, True), (1, 2, None, False),
                                               (2, 1, None, False), (2, 2, 1, False)):
            sql = Limit("sql", scan.id, big, None, "undefined")
            client = Limit("client", sql.id, two, None, "undefined")
            before = replace(base, plan=Plan((scan, sql, client), client.id, ("L.k",), ()))
            local = Limit("local", sql.id, replace(two, value=intermediate),
                          replace(two, value=skip) if skip else None, "intermediate")
            stages = (stage("read", [scan.id], storage="column"), stage("mid", [sql.id, local.id], [scan.id]),
                      stage("out", [client.id], [local.id]))
            edges = (StageEdge("first", "read", "mid", 0, 0, 0, "union_all", parallel=False),
                     StageEdge("second", "mid", "out", 0, 0, 0, "union_all", parallel=False))
            nodes = (replace(scan, pushed_limit=replace(two, value=cap)), replace(sql, phase="final"), local,
                     replace(client, input=local.id, phase="final"))
            after = replace(before, plan=replace(before.plan, nodes=nodes), stage_graph=StageGraph("out", stages, edges))
            with self.subTest(cap=cap, intermediate=intermediate, skip=skip):
                self.compare((before, after), "VERIFIED_BOUNDED" if equal else "COUNTEREXAMPLE", proved=equal)
                self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18), equal)

    def test_merge_through_project_matches_alias_and_preserves_a_large_enough_prefix(self):
        base = _snapshot(unique=False)
        table = replace(base.tables[0], columns=(*base.tables[0].columns, Column("x", "Int64", False)))
        scan = replace(base.plan.nodes[0], columns=(*base.plan.nodes[0].columns, ScanColumn("x", "L.x")))
        order = (SortOrder("L.k", True, True),)
        count = Expr("literal", result_type="Uint64", nullable=False, value=1)
        prefix = replace(count, value=2)
        sort = Sort("sorted", scan.id, order, None, "undefined")
        columns = (Projection("alias", Expr("column", column="L.k")), Projection("result", Expr("column", column="L.x")))
        project = Project("map", sort.id, columns, True)
        end = Limit("end", project.id, count, count, "undefined", False)
        left = replace(base, tables=(table,), plan=Plan((scan, sort, project, end), end.id, ("result",), ()))
        alias_order = (replace(order[0], column="alias"),)
        global_prefix = Limit("prefix", project.id, prefix, None, "final", False)
        edge = StageEdge("merge", "source", "root", 0, 0, 0, "merge", order=alias_order)
        graph = StageGraph("root", (stage("source", [scan.id, sort.id, project.id], storage="column"),
                                    stage("root", [global_prefix.id, end.id], [project.id])), (edge,))

        def physical(local, outer_prefix, mapped_key="L.k"):
            mapped = replace(project, columns=(replace(project.columns[0], expression=Expr("column", column=mapped_key)),
                                               project.columns[1]))
            nodes = (scan, replace(sort, phase="intermediate", limit=local), mapped,
                     replace(global_prefix, count=outer_prefix), replace(end, input=global_prefix.id, phase="final"))
            return replace(left, plan=replace(left.plan, nodes=nodes), stage_graph=graph)

        self.compare((left, physical(prefix, prefix)), "VERIFIED_BOUNDED", proved=True)
        merge, = self.placement_checks((left, physical(prefix, prefix)), "merge_order")
        self.assertEqual((merge["order"], merge["directions"], merge["nulls"]), (("L.k",), ("ASC",), ("FIRST",)))
        self.compare((left, physical(count, count)), "COUNTEREXAMPLE", proved=False)
        wrong_key = physical(prefix, prefix, "L.x")
        self.assertIsNone(physical_congruence._logical_endpoint(wrong_key, ValidatedPlan(wrong_key).schemas))

        def mapped(snapshot, identity):
            expr = Expr("opaque", (columns[1].expression,), fingerprint=identity, result_type="Int64", nullable=False)
            mapped = replace(project, columns=(columns[0], Projection("result", expr)))
            nodes = tuple(mapped if n.id == project.id else n for n in snapshot.plan.nodes)
            return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))

        identity = "native-pure-udf-v1:example"
        a = mapped(left, identity)
        b = physical(prefix, prefix)
        self.compare((a, mapped(b, identity)), "VERIFIED_BOUNDED", proved=True)
        self.assertFalse(physical_congruence.proves_endpoint(
            ValidatedPlan(a), ValidatedPlan(mapped(b, identity + "_other")), 10**18))
        unreviewed = mapped(b, "unreviewed")
        self.assertIsNone(physical_congruence._logical_endpoint(unreviewed, ValidatedPlan(unreviewed).schemas))

    def test_merge_respects_tied_keys_and_local_limit(self):
        base = _snapshot()
        table = replace(base.tables[0], columns=(*base.tables[0].columns, Column("x", "Int64", False)))
        scan = base.plan.nodes[0]
        scan = replace(scan, columns=(*scan.columns, ScanColumn("x", "L.x")))
        k = Expr("literal", result_type="Uint64", nullable=False, value=2)
        order = (SortOrder("L.k", True, True),)
        sort = Sort("sorted", scan.id, order, None, "undefined")
        limit = Limit("limited", sort.id, k, None, "undefined", False)
        before = replace(base, tables=(table,), plan=Plan((scan, sort, limit), limit.id, ("L.x",), ()))
        graph = StageGraph("root", (stage("s", [scan.id, sort.id], storage="column"), stage("root", [limit.id], [sort.id])),
                           (StageEdge("merge", "s", "root", 0, 0, 0, "merge", order=order),))
        for local, status in ((2, "VERIFIED_BOUNDED"), (1, "COUNTEREXAMPLE")):
            nodes = (scan, replace(sort, phase="intermediate", limit=replace(k, value=local)), replace(limit, phase="final"))
            after = replace(before, plan=replace(before.plan, nodes=nodes), stage_graph=graph)
            self.compare((before, after), status, proved=local == 2)

    def test_single_stream_client_limit_after_merge_and_offset(self):
        base = _snapshot()
        scan = base.plan.nodes[0]
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        two = replace(one, value=2)
        order = (SortOrder("L.k", False, False),)
        sort = Sort("sorted", scan.id, order, None, "undefined")
        sql = Limit("sql", sort.id, one, one, "undefined")
        client = Limit("client", sql.id, two, None, "undefined")
        before = replace(base, plan=Plan((scan, sort, sql, client), client.id, ("L.k",), ()))
        prefix = Limit("prefix", sort.id, two, None, "final")
        intermediate = replace(client, id="intermediate", phase="intermediate")
        stages = (stage("read", [scan.id, sort.id], storage="column"),
                  stage("merged", [prefix.id, sql.id, intermediate.id], [sort.id]),
                  stage("root", [client.id], [intermediate.id]))
        edges = (StageEdge("merge", "read", "merged", 0, 0, 0, "merge", order=order),
                 StageEdge("gather", "merged", "root", 0, 0, 0, "union_all", parallel=False))
        for take, expected in ((two, "VERIFIED_BOUNDED"), (one, "COUNTEREXAMPLE")):
            nodes = (scan, replace(sort, limit=take, phase="intermediate"), replace(prefix, count=take),
                     replace(sql, input=prefix.id, phase="final"), intermediate,
                     replace(client, input=intermediate.id, phase="final"))
            after = replace(before, plan=replace(before.plan, nodes=nodes), stage_graph=StageGraph("root", stages, edges))
            self.compare((before, after), expected, proved=(take == two))
            self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18),
                             take == two)

    def test_union_arm_top_k_preserves_ties_and_column_order(self):
        base = _snapshot(unique=False)
        tables = tuple(replace(t, columns=(Column("k", "Int64", False), Column("x", "Int64", False))) for t in base.tables)
        scans = tuple(replace(n, columns=(*n.columns, ScanColumn("x", n.table + ".x"))) for n in base.plan.nodes[:2])
        arms = tuple(UnionInput(n.id, (n.table + ".k", n.table + ".x")) for n in scans)
        union = UnionAll("union", arms, ("key", "payload"), False)
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        order = (SortOrder("key", True, True),)
        top = Sort("sorted", union.id, order, None, "undefined")
        limit = Limit("last", top.id, one, None, "undefined", False)
        before = replace(base, tables=tables, plan=Plan((*scans, union, top, limit), limit.id, ("payload",), ()))
        for field in ("k", "x"):
            nodes, stages, edges, ports = [], [], [], []
            for index, (scan, arm) in enumerate(zip(scans, arms)):
                local_order = (replace(order[0], column=scan.table + "." + (field if index == 0 else "k")),)
                local = Sort(scan.id + "_sort", scan.id, local_order, one, "intermediate")
                take = replace(limit, id=scan.id + "_take", input=local.id, phase="final")
                nodes.extend((scan, local, take))
                stages.extend((stage(scan.id, [scan.id, local.id], storage="column"), stage(take.id, [take.id], [local.id])))
                edges.extend((StageEdge(local.id, scan.id, take.id, 0, 0, 0, "merge", order=local_order),
                              StageEdge(take.id, take.id, union.id, 0, 0, index, "union_all", parallel=False)))
                ports.append(replace(arm, node=take.id))
            nodes.extend((replace(union, inputs=tuple(ports)), replace(top, phase="intermediate", limit=one),
                          replace(limit, phase="final")))
            stages.extend((stage(union.id, [union.id, top.id], [p.node for p in ports]), stage(limit.id, [limit.id], [top.id])))
            edges.append(StageEdge(top.id, union.id, limit.id, 0, 0, 0, "merge", order=order))
            after = replace(before, plan=replace(before.plan, nodes=tuple(nodes)),
                            stage_graph=StageGraph(limit.id, tuple(stages), tuple(edges)))
            with self.subTest(field=field):
                proved = physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 1000)
                self.assertEqual(proved, field == "k")
                bound = 1 if proved else 2
                problem = verify.build_problem(before, after, bound, 4000)
                # The arms tie on k with distinct observable payloads.
                # In the mutation the lowest payload belongs to the higher k.
                for table, rows in problem.witness.items():
                    for i, row in enumerate(rows):
                        problem.script.assert_global(smt.eq(row.present, smt.bool_value(proved or table == "L")))
                        problem.script.assert_global(smt.eq(row.cells["k"].value, smt.int_value(i)))
                        payload = int(table == "L") if proved else 1 - i
                        problem.script.assert_global(smt.eq(row.cells["x"].value, smt.int_value(payload)))
                expected = "unsat" if field == "k" else "sat"
                self.assertEqual(verify.query_solver(problem, SOLVER, timeout_ms=4000).status, expected)

    def test_unordered_local_take_before_gather(self):
        base = _snapshot(unique=False)
        scan = base.plan.nodes[0]
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        take = Limit("take", scan.id, one, None, "undefined", False)
        before = replace(base, plan=Plan((scan, take), take.id, ("L.k",), ()))
        for count, offset, expected in ((1, None, "VERIFIED_BOUNDED"), (0, None, "COUNTEREXAMPLE"),
                                        (1, one, "COUNTEREXAMPLE")):
            local = replace(take, id="local", count=replace(one, value=count), offset=offset)
            final = replace(take, input=local.id)
            stages = (stage("src", [scan.id, local.id], storage="column"), stage("root", [final.id], [local.id]))
            edge = StageEdge("gather", "src", "root", 0, 0, 0, "union_all", parallel=False)
            after = replace(before, plan=replace(before.plan, nodes=(scan, local, final)), stage_graph=StageGraph("root", stages, (edge,)))
            with self.subTest(count=count, offset=offset):
                self.compare((before, after), expected, proved=expected == "VERIFIED_BOUNDED")

    def padded_lanes(self, statistic):
        base = _snapshot(unique=False)
        table = Table("L", (Column("k", "Int64", True), Column("v", "Int64", statistic.output_nullable)), ())
        scan = Scan("scan", table.name, (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None, storage="column")
        count = AggregateTrait("k", "count", "n", "Uint64", False, False, False)
        group = Aggregate("group", scan.id, ("k",), (count, statistic), "undefined", False)
        before = replace(base, tables=(table,), plan=Plan((scan, group), group.id, ("k", "n", "m"), ()))
        null_n = Expr("null", result_type="Uint64", nullable=True)
        null_m = Expr("null", result_type=statistic.output_type, nullable=True)
        true = Expr("literal", result_type="Bool", nullable=False, value=True)

        def padded(field, absent):
            return Expr("if", (true, Expr("column", column=field), absent), result_type=absent.result_type, nullable=True)

        key = Projection("k", Expr("column", column="k"))
        left = replace(group, id="partial_n", phase="intermediate", aggregates=(replace(count, output="c"),))
        right_scan = replace(scan, id="copy")
        right = replace(group, id="partial_m", phase="intermediate", input=right_scan.id, aggregates=(replace(statistic, output="v0"),))
        a = Project("a", left.id, (key, Projection("a1", padded("c", null_n)), Projection("a2", null_m)), True)
        value = Expr("column", column="v0") if statistic.output_nullable else padded("v0", null_m)
        b = Project("b", right.id, (key, Projection("b1", null_n), Projection("b2", value)), True)
        union = UnionAll("both", (UnionInput(a.id, ("k", "a1", "a2")), UnionInput(b.id, ("k", "b1", "b2"))),
                         ("k", "counts", "mins"), False)
        final = replace(group, id="merged", input=union.id, keys=("k",), phase="final", aggregates=(
            replace(count, function="sum", input="counts", output_nullable=True),
            replace(statistic, input="mins", output_nullable=True)))
        required = {t.output for t in group.aggregates if not t.output_nullable}
        checked = Project("checked", final.id, tuple(Projection(name, Expr("column", column=name),
                          error_on_null=name in required, require_total=name in required) for name in ("k", "n", "m")), True)
        stages = (stage("x", [scan.id, left.id, a.id], storage="column"), stage("y", [right_scan.id, right.id, b.id], storage="column"),
                  stage("root", [union.id, final.id, checked.id], [a.id, b.id]))
        edges = tuple(StageEdge(f"edge{i}", src, "root", 0, 0, i, "union_all", parallel=False) for i, src in enumerate(("x", "y")))
        graph = StageGraph("root", stages, edges)
        plan = Plan((scan, left, a, right_scan, right, b, union, final, checked), checked.id, ("k", "n", "m"), ())
        after = replace(before, plan=plan, stage_graph=graph)
        return before, after

    def test_grouped_padded_average_uses_the_bound_on_its_original_input(self):
        average = AggregateTrait("v", "avg", "m", "Double", False, False, False,
                                 AverageStateType("Double", "Uint64", False, "integral_double_v1", "Int64", 2))
        before, after = self.padded_lanes(average)
        before, after = (replace(s, semantic_mode=BINARY64_SEMANTIC_MODE) for s in (before, after))
        for cap, proved in ((None, False), (2, True), (3, False)):
            with self.subTest(cap=cap):
                self.assertEqual(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after),
                                                                     10**18, initial_group_limit=cap), proved)
        self.assertTrue(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after),
                                                            10**18, exact_avg_inputs=True))
        false = Expr("literal", result_type="Bool", nullable=False, value=False)
        nodes = tuple(replace(n, predicate=false) if n.id == "copy" else n for n in after.plan.nodes)
        missing_groups = replace(after, plan=replace(after.plan, nodes=nodes))
        self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(missing_groups),
                                                             10**18, initial_group_limit=2))
        self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(missing_groups),
                                                             10**18, exact_avg_inputs=True))

    def test_grouped_padded_lanes_prove_group_presence_before_unwrapping(self):
        before, after = self.padded_lanes(AggregateTrait("v", "min", "m", "Int64", False, False, False))
        plan = after.plan
        right_scan, right = plan.node_map()["copy"], plan.node_map()["partial_m"]
        false = Expr("literal", result_type="Bool", nullable=False, value=False)
        self.assertTrue(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18))
        self.compare((before, after), "VERIFIED_BOUNDED", proved=True)
        for changed in (replace(right_scan, predicate=false),
                        replace(right, aggregates=(replace(right.aggregates[0], function="max"),))):
            mutant = replace(after, plan=replace(plan, nodes=tuple(changed if n.id == changed.id else n for n in plan.nodes)))
            self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(mutant), 2))
        self.compare((before, mutant), "COUNTEREXAMPLE", proved=False)

    def test_padded_distinct_average_rechecks_arithmetic_after_routing(self):
        for grouped in (False, True):
            with self.subTest(grouped=grouped):
                before, after = staged_distinct_average(grouped, "Int64")
                pair = ValidatedPlan(before), ValidatedPlan(after)
                self.assertTrue(physical_congruence.proves_endpoint(*pair, 2))
                self.assertFalse(physical_congruence.proves_endpoint(*pair, 3))
                report, = bundle.verify_inputs(((before, after),), 10**18, Condition.AVERAGE)
                self.assertTrue(report["proved"])
                self.assertTrue(report["initial_average_inputs"][0]["distinct"])
                scan, group = before.plan.nodes
                avg, total = group.aggregates
                ordinary = replace(group, aggregates=(replace(avg, distinct=False), total))
                mutant = replace(before, plan=replace(before.plan, nodes=(scan, ordinary)))
                self.assertFalse(physical_congruence.proves_endpoint(ValidatedPlan(mutant), pair[1], 10**18,
                                                                     exact_avg_inputs=True))

    def test_padded_decimal_average_requires_accumulator_headroom(self):
        for dtype, safe in (("Decimal(12,2)", True), ("Decimal(30,2)", False)):
            endpoints = map(ValidatedPlan, staged_distinct_average(False, dtype))
            self.assertEqual(physical_congruence.proves_endpoint(*endpoints, 10**18), safe)

    def test_padded_nullable_sum_preserves_an_all_null_group(self):
        before, after = self.padded_lanes(AggregateTrait("v", "sum", "m", "Int64", True, False, False))
        self.assertTrue(physical_congruence.proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18))
        self.compare((before, after), "VERIFIED_BOUNDED", proved=True)

        # A group may have a count and no non-NULL input to SUM. Even if the
        # result is hidden, the unwrap still has to be proved total.
        checked = after.plan.nodes[-1]
        guard = replace(checked.columns[-1], error_on_null=True, require_total=True)
        bad = replace(checked, columns=(*checked.columns[:-1], guard))
        output = ("k", "n")
        observed = replace(before, plan=replace(before.plan, output=output))
        mutant = replace(after, plan=replace(after.plan, nodes=(*after.plan.nodes[:-1], bad), output=output))
        self.compare((observed, mutant), "UNKNOWN", proved=False)

        copy = after.plan.node_map()["copy"]
        missing = replace(copy, predicate=Expr("literal", result_type="Bool", nullable=False, value=False))
        nodes = tuple(missing if n == copy else n for n in after.plan.nodes)
        self.compare((before, replace(after, plan=replace(after.plan, nodes=nodes))), "COUNTEREXAMPLE", proved=False)

    def test_scalar_aggregate_split_across_null_padded_arms(self):
        before, after = split_scalar_pair("L")
        scan, partial, pad, copy, other, values, union, end = after.plan.nodes
        one = Expr("literal", value=1, result_type="Int64", nullable=False)
        true = Expr("literal", value=True, result_type="Bool", nullable=False)
        bad_padding = Projection("b", Expr("if", (true, one, pad.columns[1].expression), result_type="Int64", nullable=True))
        for project, source, status in (
            (pad, copy, "VERIFIED_BOUNDED"),
            (replace(pad, columns=(pad.columns[0], bad_padding)), copy, "COUNTEREXAMPLE"),
            (pad, replace(copy, predicate=replace(true, value=False)), "COUNTEREXAMPLE"),
        ):
            plan = replace(after.plan, nodes=(scan, partial, project, source, other, values, union, end))
            self.compare((before, replace(after, plan=plan)), status, proved=status == "VERIFIED_BOUNDED")

    def test_scalar_extrema_ignore_absent_union_lanes(self):
        before, after = split_scalar_pair("L")
        for func in ("min", "max"):
            def extrema(node):
                if not isinstance(node, Aggregate):
                    return node
                traits = tuple(replace(t, function=func) if t.output_type == "Int64" else t for t in node.aggregates)
                return replace(node, aggregates=traits)

            logical = replace(before, plan=replace(before.plan, nodes=tuple(map(extrema, before.plan.nodes))))
            physical = replace(after, plan=replace(after.plan, nodes=tuple(map(extrema, after.plan.nodes))))
            with self.subTest(func=func):
                self.compare((logical, physical), "VERIFIED_BOUNDED", proved=True)

    def test_cross_product_of_split_aggregates_preserves_output_positions(self):
        left, right = split_scalar_pair("L"), split_scalar_pair("R")
        true = Expr("literal", value=True, result_type="Bool", nullable=False)

        def product(a, b):
            join = Join("product", a.plan.root, b.plan.root, "cross", (), true)
            plan = Plan(a.plan.nodes + b.plan.nodes + (join,), join.id, a.plan.output + b.plan.output, ())
            if a.stage_graph is None:
                return replace(a, plan=plan)
            stages = a.stage_graph.stages + b.stage_graph.stages + (stage("j", [join.id], [join.left, join.right]),)
            edges = a.stage_graph.edges + b.stage_graph.edges + (
                StageEdge("left", a.stage_graph.root_stage, "j", 0, 0, 0, "map"),
                StageEdge("right", b.stage_graph.root_stage, "j", 0, 0, 1, "broadcast"))
            return replace(a, plan=plan, stage_graph=StageGraph("j", stages, edges))

        before, after = (product(a, b) for a, b in zip(left, right))
        self.compare((before, after), "VERIFIED_BOUNDED", proved=True)
        switched = right[1].plan.output + left[1].plan.output
        columns = tuple(Projection(name, Expr("column", column=value)) for name, value in zip(after.plan.output, switched))
        alias = Project("result", after.plan.root, columns, True)
        changed = replace(after.plan, nodes=after.plan.nodes + (alias,), root=alias.id)
        graph = after.stage_graph
        stages = graph.stages[:-1] + (stage("j", ["product", alias.id], graph.stages[-1].inputs),)
        self.compare((before, replace(after, plan=changed, stage_graph=replace(graph, stages=stages))), "COUNTEREXAMPLE", proved=False)

    def test_limit_above_a_single_aggregate_row(self):
        logical, physical = aggregate_pair()
        scan, partial, final = physical.plan.nodes
        one = Expr("literal", result_type="Uint64", nullable=False, value=1)
        logical_limit = Limit("last", logical.plan.root, one, None, "undefined", False)
        before = replace(logical, plan=replace(logical.plan, nodes=(*logical.plan.nodes, logical_limit), root="last"))
        for count, expected in ((1, "VERIFIED_BOUNDED"), (0, "COUNTEREXAMPLE")):
            local = Limit("local", final.id, replace(one, value=count), None, "intermediate", False)
            last = replace(logical_limit, input=local.id, phase="final")
            source, gathered = physical.stage_graph.stages
            gathered = stage(gathered.id, [final.id, local.id], [partial.id])
            edge = StageEdge("gather", gathered.id, "last_stage", 0, 0, 0, "union_all", parallel=False)
            stages = (source, gathered, stage("last_stage", [last.id], [local.id]))
            after = replace(physical, plan=replace(physical.plan, nodes=(scan, partial, final, local, last), root=last.id),
                            stage_graph=StageGraph("last_stage", stages, (*physical.stage_graph.edges, edge)))
            with self.subTest(count=count):
                self.compare((before, after), expected, proved=count == 1)

    def test_partition_summary_requires_the_same_input_and_null_safe_keys(self):
        before = parse_snapshot(window_sum_spec())
        scan, group, project = before.plan.nodes
        right_scan = replace(scan, id="r_scan", columns=tuple(
            replace(c, output="r_" + c.output) for c in scan.columns))
        partial = replace(group, id="r_group", input=right_scan.id, keys=("r_class", "r_item"),
                          aggregates=(replace(group.aggregates[0], input="r_amount", output="r_total"),))
        summary = replace(partial, id="summary", input=partial.id, keys=("r_class",),
                          aggregates=(replace(partial.aggregates[0], input="r_total", output="total"),))
        true = Expr("literal", result_type="Bool", nullable=False, value=True)
        for equal_nulls, same_rows in ((True, True), (False, True), (True, False)):
            with self.subTest(equal_nulls=equal_nulls, same_rows=same_rows):
                keep = Filter("selected", right_scan.id, replace(true, value=same_rows))
                joined = Join("join", group.id, summary.id, "inner", (JoinKey("class", "r_class", equal_nulls),), true)

                def substitute(expr):
                    if expr.kind == "window_sum":
                        return Expr("column", column="total")
                    return replace(expr, args=tuple(substitute(a) for a in expr.args))

                output = replace(project, input=joined.id, columns=tuple(
                    replace(c, expression=substitute(c.expression)) for c in project.columns))
                after = replace(before, plan=replace(before.plan, nodes=(
                    scan, group, right_scan, keep, replace(partial, input=keep.id), summary, joined, output)))
                schemas = ValidatedPlan(after).schemas
                window = physical_congruence._window_endpoint(after, schemas, 2)
                self.assertEqual(window is not None, same_rows and equal_nulls)
                if window is not None:
                    self.assertEqual(proven_observation(before, window, before_evaluation=True,
                                                        schemas=(ValidatedPlan(before).schemas, ValidatedPlan(window).schemas),
                                                        row_bound=2, preserve_scan_order=False), "bag")
                problem = verify.build_logical_kernel_problem_for_tests(before, after, 1, 4000)
                status = verify.solve(problem, SOLVER, 1, 4000).status
                self.assertEqual(status, "VERIFIED_BOUNDED" if same_rows and equal_nulls else "COUNTEREXAMPLE")

    def test_checked_membership_preserves_only_positive_filter_membership(self):
        before, staged = aggregate_pair()
        scan, where, _ = before.plan.nodes
        value = Expr("column", column="L.k")
        literal = Expr("literal", result_type="Int32", nullable=False, value=1)
        two = replace(literal, value=2)
        candidates = (literal, Expr("add", args=(literal, literal), result_type="Int32", nullable=False))
        membership = Expr("in", args=(value, *candidates))
        cast = Expr("cast_integral", args=(value,), result_type="Int32", nullable=True)
        bound = Expr("in", args=(Expr("bound", depth=0), literal, two))
        missing = Expr("literal", result_type="Bool", nullable=False, value=False)
        graph = StageGraph("s", (stage("s", [scan.id], storage="column"),), ())
        for negated in (False, True):
            def condition(expr):
                return Expr("not", args=(expr,)) if negated else expr
            for optional in (value, cast):
                guarded = Expr("if_present", args=(optional, bound, missing), result_type="Bool", nullable=False)
                checked = Expr("if", args=(Expr("exists", args=(value,)), guarded, missing), result_type="Bool", nullable=False)
                logical = replace(before, plan=Plan((scan, replace(where, predicate=condition(membership))), where.id, ("L.k",), ()))
                physical = replace(staged, plan=Plan((replace(scan, predicate=condition(checked)),), scan.id, ("L.k",), ()),
                                   stage_graph=graph)
                with self.subTest(negated=negated, optional=optional.kind):
                    self.compare((logical, physical), "COUNTEREXAMPLE" if negated else "VERIFIED_BOUNDED", proved=not negated)
