"""Cross-check scalar invocation counts, values and producer coverage separately."""

from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
import io
from itertools import combinations, permutations, product
import json
import os
import subprocess
import unittest
from unittest import mock

from native_adapter.cli import main
from native_adapter.scalar_demand import _search, find_demand_input
from native_adapter.scalar_timing import explain_timing, verify_timing
from rbo_verifier import decimal, guard_probe, smt, verify
from rbo_verifier.analysis import ValidatedPlan
from rbo_verifier.outcomes import GuardKind, ScalarGuard
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Filter, Join, JoinKey, OuterBind, Plan, Project, Projection,
    NativeContextBoundary, RequiredGroupBound, ScalarSubplan, Scan, ScanColumn, Snapshot, Sort, SortOrder,
    Limit, SnapshotError, Stage, StageEdge, StageGraph, StageOutput, SubplanOutput, Table, UniqueKey, WINDOW_RANK_FRAME,
)
from rbo_verifier.keyed_scalar import guard_reduction, keyed_scalar_equivalent, unprobed_key_bound
from rbo_verifier.logical_congruence import input_cardinality_bound
from rbo_verifier.relation import Database
from rbo_verifier.scalar import Encoder
from rbo_verifier.evaluation import Evaluation


SOLVER = os.environ.get("RBO_Z3")
TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
ONE = Expr("literal", result_type="Uint64", nullable=False, value=1)


def col(name):
    return Expr("column", column=name)


def pair(*, domain=True, nullable=False, null_safe=False, gate=None, output=False,
         key_type="Int64", payload="Int64"):
    """p -> scalar(v where k = p), against a checked lookup by key."""
    tables = (Table("P", (Column("p", key_type, nullable), Column("z", "Int64", False)), ()),
              Table("T", (Column("k", key_type, nullable), Column("v", payload, True)), ()))
    probe = Scan("probe", "P", (ScanColumn("p", "p"), ScanColumn("z", "z")), None, None)
    lookup = Scan("lookup", "T", (ScanColumn("k", "k"), ScanColumn("v", "v")), None, None)
    bind = OuterBind("bind", lookup.id, "p", key_type, nullable, "arg")
    match = Expr("eq", (col("arg"), col("k")), null_safe=null_safe)
    body = Filter("body", bind.id, match)
    result = Project("result", body.id, (Projection("v", col("v")),), False)
    call = ScalarSubplan("s", result.id, SubplanOutput("v", payload, True), ("use",), ("p",))
    comparison = Expr("gt", (col("z"), col("s")))
    use = Filter("use", probe.id, comparison)
    if output:
        use = Project("use", probe.id, (Projection("answer", col("s")),), False)
    columns = ("answer",) if output else ("p",)
    original = replace(use, predicate=Expr("and", (gate, comparison))) if gate else use
    before = Plan((probe, lookup, bind, body, result, original), original.id, columns, (call,))

    nodes = [probe, lookup]
    left = probe
    if gate:
        left = Filter("gate", probe.id, gate)
        nodes.append(left)
    if domain:
        params = Project("params", left.id, (Projection("arg", col("p")),), False)
        keys = Aggregate("keys", params.id, ("arg",), (), "undefined", False)
        cross = Join("cross", keys.id, lookup.id, "cross", (), TRUE)
        nodes.extend((params, keys, cross, replace(body, input=cross.id)))
        key = "arg"
    else:
        key = "k"
        nodes.append(Filter("body", lookup.id, Expr("eq", (col("k"), col("k")), null_safe=null_safe)))
    marked = Project("marked", body.id, (Projection(key, col(key)), Projection("v", col("v")),
                                         Projection("one", ONE)), False)
    group = Aggregate("group", marked.id, (key,), (
        AggregateTrait("one", "count", "n", "Uint64", False, False, False),
        AggregateTrait("v", "min", "m", payload, True, False, False),
    ), "undefined", False)
    checked = Project("checked", group.id, (Projection(key, col(key)), Projection("n", col("n")),
                                             Projection("s", col("m"), require_at_most_one="n")), False)
    attach = Join("attach", left.id, checked.id, "left", (JoinKey("p", key, nullable),), TRUE)
    after = Plan((*nodes, marked, group, checked, attach, replace(use, input=attach.id)), use.id, columns, ())
    return tuple(Snapshot(tables, plan, unordered_result=True) for plan in (before, after))


def change(snapshot, ident, **fields):
    nodes = tuple(replace(n, **fields) if n.id == ident else n for n in snapshot.plan.nodes)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes))


def self_lookup(*, cutoff=1, unique=True, output=True, nullable=False, joined=False):
    """Use one table for the probe and the decorrelated scalar."""
    def test(name, op, value):
        return Expr(op, (col(name), Expr("literal", result_type="Int64", nullable=False, value=value)))

    for snapshot in pair(domain=False, output=output, nullable=nullable):
        table = snapshot.tables[0]
        columns = (*table.columns, Column("v", "Int64", True), Column("ref", "Int64", False))
        table = replace(table, columns=columns, unique_keys=(UniqueKey(("z",), False),) if unique else ())
        probe, lookup, *rest = snapshot.plan.nodes
        lookup = replace(lookup, table=table.name, columns=(
            ScanColumn("p", "k"), ScanColumn("v", "v"), ScanColumn("z", "w"), ScanColumn("ref", "target")))
        if joined:
            # Each negative id points at a positive id that points back.
            # Two occurrences require four rows, none with the probe id 0.
            probe = replace(probe, predicate=test("z", "eq", 0))
            negative = replace(lookup, id="negative", predicate=test("w", "lt", 0))
            positive = Scan("positive", table.name, (ScanColumn("z", "r"), ScanColumn("ref", "partner")),
                            test("r", "gt", 0), None)
            both = Join(lookup.id, negative.id, positive.id, "inner",
                        (JoinKey("w", "partner"), JoinKey("target", "r")), TRUE)
            nodes = (probe, negative, positive, both, *rest)
        else:
            nodes = (replace(probe, predicate=test("z", "gt", cutoff)),
                     replace(lookup, predicate=test("w", "gt", 0)), *rest)
        yield replace(snapshot, tables=(table,), plan=replace(snapshot.plan, nodes=nodes))


def filtered_pair(*, domain):
    """Push a scalar BETWEEN into the lookup and replace its left join."""
    low = Expr("literal", result_type="Int64", nullable=False, value=8)
    high = replace(low, value=23)
    test = Expr("and", (Expr("gte", (col("s"), low)), Expr("lte", (col("s"), high))))
    a, b = (change(q, "use", predicate=test) for q in pair(domain=domain))
    b = change(b, "attach", kind="inner", right="use")
    b = change(b, "use", input="checked")
    return a, replace(b, plan=replace(b.plan, root="attach"))


def value_key_pair(*, domain=False, payload="Int64", nullable=False):
    """Absorb z = scalar into an additional key of an inner join."""
    a, b = pair(domain=domain, payload=payload)
    p, t = a.tables
    z = replace(p.columns[1], type=payload, nullable=nullable)
    tables = (replace(p, columns=(p.columns[0], z)), t)
    a = change(a, "use", predicate=Expr("eq", (col("z"), col("s"))))
    match = b.plan.node_map()["attach"]
    b = change(b, "attach", kind="inner", keys=(JoinKey("z", "s"), *match.keys))
    plan = replace(b.plan, nodes=tuple(n for n in b.plan.nodes if n.id != "use"), root=match.id)
    return replace(a, tables=tables), replace(b, tables=tables, plan=plan)


def deduplicate_lookup(before):
    group = before.plan.node_map()["group"]
    dedup = Aggregate("dedup", group.input, (*group.keys, "v", "one"), (), "undefined", False)
    after = change(before, "group", input=dedup.id)
    return replace(after, plan=replace(after.plan, nodes=(*after.plan.nodes, dedup)))


def sorted_prefix(snapshot, *, top, count=ONE):
    plan = snapshot.plan
    order = (SortOrder(plan.output[0], True, True),)
    sort = Sort("sorted", plan.root, order, count if top else None, "undefined")
    suffix = (sort,) if top else (sort, Limit("take", sort.id, count, None, "undefined"))
    return replace(snapshot, unordered_result=False,
                   plan=replace(plan, nodes=(*plan.nodes, *suffix), root=suffix[-1].id))


def take(snapshot, size, *, skip=None, name="take"):
    page = Limit(name, snapshot.plan.root, replace(ONE, value=size),
                 replace(ONE, value=skip) if skip is not None else None, "undefined")
    return replace(snapshot, plan=replace(snapshot.plan, nodes=(*snapshot.plan.nodes, page), root=name))


def hidden_key_page(s, *, top, unique):
    if unique:
        p, t = s.tables
        s = replace(s, tables=(p, replace(t, unique_keys=(UniqueKey(("k",), False),))))
    order = Sort("order", s.plan.root, (SortOrder("z", True, True),), ONE if top else None, "undefined")
    s = replace(s, unordered_result=False, plan=replace(s.plan, nodes=(*s.plan.nodes, order), root=order.id))
    if not top:
        s = take(s, 1)
    project = Project("visible", s.plan.root, (Projection("p", col("p")),), True)
    return replace(s, plan=replace(s.plan, nodes=(*s.plan.nodes, project), root=project.id))


def self_lookup_page(cutoff, skip, *, cap=None, count=1):
    """Only ids 1 and 2 can contribute to the lookup. Earlier ids can hide them."""
    for snapshot in self_lookup(cutoff=cutoff):
        nodes = snapshot.plan.node_map()
        high = Expr("lt", (col("w"), Expr("literal", result_type="Int64", nullable=False, value=3)))
        snapshot = change(snapshot, "lookup", predicate=Expr("and", (nodes["lookup"].predicate, high)))
        snapshot = change(snapshot, "use", columns=(*nodes["use"].columns, Projection("id", col("z"))))
        snapshot = replace(snapshot, plan=replace(snapshot.plan, output=("id", "answer")))
        snapshot = sorted_prefix(snapshot, top=False, count=replace(ONE, value=count))
        if not snapshot.plan.subplans:
            snapshot = change(snapshot, "sorted", limit=replace(ONE, value=skip + count if cap is None else cap))
        yield change(snapshot, "take", offset=replace(ONE, value=skip))


def proves(left, right, bound=10**18, timing=None):
    return keyed_scalar_equivalent(ValidatedPlan(left), ValidatedPlan(right), bound, (left, right), timing=timing)


def expected_failures(tables, *, domain, null_safe, gated, output, inline=False):
    """Count matching pairs of base rows directly, without joins or aggregates."""
    def equal(a, b):
        present_equal = smt.and_(smt.not_(a.is_null), smt.not_(b.is_null), smt.eq(a.value, b.value))
        return smt.or_(present_equal, smt.and_(a.is_null, b.is_null)) if null_safe else present_equal

    def passes(row):
        z = row.cells["z"]
        return smt.and_(smt.not_(z.is_null), smt.lt(z.value, smt.int_value(3)))

    produced, demanded = [], []
    for first, second in combinations(tables["T"], 2):
        key = first.cells["k"]
        duplicate = smt.and_(first.present, second.present, equal(key, second.cells["k"]))
        requests = []
        for row in tables["P"]:
            match = smt.and_(row.present, equal(key, row.cells["p"]))
            # A gate still inside the comparison cannot restrict the
            # domain which has already supplied the lookup's keys.
            eligible = smt.and_(match, passes(row)) if gated else match
            requests.append(match if inline else eligible)
            use = smt.TRUE if output else smt.not_(row.cells["z"].is_null)
            demanded.append(smt.and_(duplicate, eligible, use))
        produced.append(smt.and_(duplicate, smt.or_(*requests)) if domain else duplicate)

    error = smt.or_(*demanded)
    return error, smt.and_(smt.or_(*produced), smt.not_(error))


def copy_before_filter(snapshot, *, swap=False):
    *inputs, test = snapshot.plan.nodes
    z, s = ("s", "z") if swap else ("z", "s")
    copied = Project("copy", test.input, (Projection(z, col("z")), Projection(s, col("s")),
                                          Projection("p", col("p"))), False)
    if swap:
        test = replace(test, predicate=replace(test.predicate, args=(col(z), col(s))))
    return replace(snapshot, plan=replace(snapshot.plan, nodes=(*inputs, copied, replace(test, input=copied.id))))


def physical_lookup(*, output=False, block=True, broadcast=True):
    """Split the lookup across two tasks, then broadcast each checked group."""
    initial, final = pair(domain=False, output=output)
    probe, lookup, body, marked, group, checked, join, use = final.plan.nodes
    partial = replace(group, id="partial", phase="intermediate",
                      aggregates=tuple(replace(t, output=t.output + "1") for t in group.aggregates))
    group = replace(group, input=partial.id, phase="final", aggregates=(
        replace(group.aggregates[0], input="n1", function="sum"),
        replace(group.aggregates[1], input="m1")))
    root = use if output else Project("out", use.id, (Projection("p", col("p")),), False)
    last = (join, use) if output else (join, use, root)
    stages = (
        Stage("left", ("probe",), (), (StageOutput(0, "probe"),), "column"),
        Stage("right", ("lookup", "body", "marked", "partial"), (), (StageOutput(0, "partial"),), "column"),
        Stage("groups", ("group", "checked"), ("partial",), (StageOutput(0, "checked"),), None),
        Stage("root", tuple(n.id for n in last), ("probe", "checked"), (StageOutput(0, root.id),), None),
    )
    edges = (
        StageEdge("g", "right", "groups", 0, 0, 0, "hash_shuffle", ("k",), "HashV2", False),
        StageEdge("a", "left", "root", 0, 0, 0, "map") if broadcast else
        StageEdge("a", "left", "root", 0, 0, 0, "hash_shuffle", ("p",), "HashV2", False),
        StageEdge("b", "groups", "root", 0, 0, 1, "broadcast") if broadcast else
        StageEdge("b", "groups", "root", 0, 0, 1, "hash_shuffle", ("k",), "HashV2", False),
    )
    graph = StageGraph("root", stages, edges, frozenset({"attach"}) if block else frozenset())
    plan = replace(final.plan, nodes=(probe, lookup, body, marked, partial, group, checked, *last), root=root.id)
    return initial, replace(final, plan=plan, stage_graph=graph)


def limited_lookup(*, ordered, output, offset, count=1, **options):
    """Local Take or TopSort, then a single result task with the final slice."""
    initial, final = physical_lookup(output=output, **options)
    *inputs, out = final.plan.nodes
    *sources, join = final.stage_graph.stages
    skip = ONE if offset else None
    prefix = replace(ONE, value=count + int(offset))
    take = Limit("take", initial.plan.root, replace(ONE, value=count), skip, "undefined")
    before = initial.plan
    extra = []
    if ordered:
        key = "answer" if output else "p"
        sort = Sort("sorted", before.root, (SortOrder(key, True, True),), None, "undefined")
        before = replace(before, nodes=(*before.nodes, sort))
        take = replace(take, input=sort.id)
        order = (SortOrder("s" if output else "p", True, True),)
        local = Sort("local", out.input, order, prefix, "intermediate")
        edge = StageEdge("gather", join.id, "result", 0, 0, 0, "merge", order=order)
        copy = Project("copy", local.id, (Projection("alias", col(order[0].column)),), True)
        extra.append(copy)
        out = replace(out, columns=(Projection(out.columns[0].output, col("alias")),), ordered=True)
        if offset:
            extra.append(Limit("prefix", copy.id, prefix, None, "final"))
    else:
        local = Limit("local", out.input, prefix, None, "intermediate")
        edge = StageEdge("gather", join.id, "result", 0, 0, 0, "union_all", parallel=False)
    before = replace(before, nodes=(*before.nodes, take), root=take.id)
    result = (*extra, replace(take, input=extra[-1].id if extra else local.id, phase="final"),
              replace(out, input=take.id))
    join = replace(join, nodes=(*join.nodes[:-1], local.id), outputs=(StageOutput(0, local.id),))
    root = Stage("result", tuple(n.id for n in result), (local.id,), (StageOutput(0, out.id),), None)
    graph = replace(final.stage_graph, root_stage=root.id, stages=(*sources, join, root),
                    edges=(*final.stage_graph.edges, edge))
    after = replace(final.plan, nodes=(*inputs, local, *result))
    return (replace(initial, plan=before, unordered_result=not ordered),
            replace(final, plan=after, stage_graph=graph, unordered_result=not ordered))


def global_scalar_lookup(*, block=True):
    """Compare the uncorrelated scalar with a keyless block join filter."""
    initial, final = physical_lookup(block=block)
    probe, lookup, body, marked, partial, group, checked, join, test, out = final.plan.nodes
    call, = initial.plan.subplans
    call = replace(call, dependencies=(), root=lookup.id)
    before = replace(initial.plan, nodes=(probe, lookup, replace(test, input=probe.id)), subplans=(call,))
    checked = replace(checked, columns=checked.columns[1:])
    cross = replace(join, kind="inner", keys=(), predicate=test.predicate)
    nodes = (probe, lookup, replace(marked, input=lookup.id), replace(partial, keys=()),
             replace(group, keys=()), checked, cross, replace(out, input=cross.id))
    a, b, groups, root = final.stage_graph.stages
    stages = (a, replace(b, nodes=(lookup.id, marked.id, partial.id)), groups,
              replace(root, nodes=(cross.id, out.id)))
    gather, left, right = final.stage_graph.edges
    edges = (StageEdge(gather.id, "right", "groups", 0, 0, 0, "union_all", parallel=False), left, right)
    graph = replace(final.stage_graph, stages=stages, edges=edges)
    return replace(initial, plan=before), replace(final, plan=replace(final.plan, nodes=nodes), stage_graph=graph)


def sorted_scalar_lookup(*, checked_left=False, block=True, count=ONE):
    """A positive take above a merge of local TopSorts on a block join."""
    initial, final = global_scalar_lookup(block=block)
    *inputs, join, out = final.plan.nodes
    *sources, stage = final.stage_graph.stages
    gather, left, right = final.stage_graph.edges
    if checked_left:
        join = replace(join, left=join.right, right=join.left)
        stage = replace(stage, inputs=(join.left, join.right))
        left, right = replace(left, producer=right.producer), replace(right, producer=left.producer)
    order = (SortOrder("p", True, True),)
    top = Sort("sorted", join.id, order, count, "intermediate")
    take = Limit("take", top.id, count, None, "final")
    stage = replace(stage, nodes=(join.id, top.id), outputs=(StageOutput(0, top.id),))
    root = Stage("result", (take.id, out.id), (top.id,), (StageOutput(0, out.id),), None)
    merge = StageEdge("merge", stage.id, root.id, 0, 0, 0, "merge", order=order)
    graph = replace(final.stage_graph, stages=(*sources, stage, root), edges=(gather, left, right, merge), root_stage=root.id)
    after = replace(final.plan, nodes=(*inputs, join, top, take, replace(out, input=take.id, ordered=True)))
    original = replace(top, input=initial.plan.root, phase="undefined")
    before = replace(initial.plan, nodes=(*initial.plan.nodes, original), root=original.id)
    return (replace(initial, plan=before, unordered_result=False),
            replace(final, plan=after, unordered_result=False, stage_graph=graph))


def numbered_lookup(*, ascending=True, offset=False, reverse=False, route="k"):
    """Compare a correlated sorted slice to its shuffled ROW_NUMBER implementation."""
    initial, final = physical_lookup(output=True)
    left, right = initial.tables
    right = replace(right, columns=(*right.columns, Column("id", "Int64", False)),
                    unique_keys=(UniqueKey(("id",), False),))
    tables = left, right
    probe, lookup, bind, body, result, use = initial.plan.nodes
    lookup = replace(lookup, columns=(*lookup.columns, ScanColumn("id", "id")))
    order = (SortOrder("id", ascending, ascending),)
    sort = Sort("sort", body.id, order, None, "undefined")
    result = replace(result, input=sort.id, ordered=True)
    limit = Limit("take", result.id, ONE, ONE if offset else None, "undefined")
    sub, = initial.plan.subplans
    before = replace(initial.plan, nodes=(probe, lookup, bind, body, sort, result, limit, use),
                     subplans=(replace(sub, root=limit.id),))

    _, _, local, marked, *rest = final.plan.nodes
    if reverse:
        order = (SortOrder("id", not ascending, not ascending),)
    number = Expr("window_row_number", result_type="Uint64", nullable=False, partition_by=("k",), order_by=order,
                  window_name="w", execution_order=0, window_frame=WINDOW_RANK_FRAME)
    copies = tuple(Projection(c.output, col(c.output)) for c in lookup.columns)
    window = Project("window", local.id, (*copies, Projection("rn", number)), False, logical_window=True)
    if offset:
        relative = Expr("sub", (col("rn"), ONE), result_type="Uint64", nullable=False)
        test = Expr("and", (Expr("gt", (col("rn"), ONE)), Expr("lte", (relative, ONE))))
    else:
        test = Expr("lte", (col("rn"), ONE))
    selected = Filter("selected", window.id, test)
    after = replace(final.plan, nodes=(probe, lookup, local, window, selected, replace(marked, input=selected.id), *rest))
    lhs, rhs, groups, root = final.stage_graph.stages
    partial, *edges = final.stage_graph.edges
    source = replace(rhs, nodes=("lookup", "body"), outputs=(StageOutput(0, "body"),))
    numbered = Stage("numbered", ("window", "selected", "marked", "partial"), ("body",), rhs.outputs, None)
    shuffle = replace(partial, consumer=numbered.id, keys=(route,))
    forward = StageEdge("forward", numbered.id, groups.id, 0, 0, 0, "map")
    graph = replace(final.stage_graph, stages=(lhs, source, numbered, groups, root), edges=(shuffle, forward, *edges))
    return replace(initial, tables=tables, plan=before), replace(final, tables=tables, plan=after, stage_graph=graph)


@unittest.skipUnless(SOLVER, "requires Z3")
class BroadcastScalarTest(unittest.TestCase):
    def test_zero_limit_reports_execution_risk_and_rechecks_only_the_restricted_domain(self):
        def verify_pair(a, b, *args):
            stream = io.StringIO()
            with (mock.patch("native_adapter.cli.load_for_verification", side_effect=[(a, "a"), (b, "b")]),
                  redirect_stdout(stream), redirect_stderr(stream)):
                main(["verify-endpoint", "before", "after", "--solver", SOLVER, *args])
            return json.loads(stream.getvalue())

        for ordered, offset in product((False, True), repeat=2):
            a, b = limited_lookup(ordered=ordered, output=True, offset=offset, count=0)
            report = verify_pair(a, b, "--row-bounds", "1", "2", str(10**18), "--table-rows", "P=1")
            one, small, large = report["results"]
            self.assertEqual(one["status"], "VERIFIED_BOUNDED")
            self.assertNotIn("restricted_proofs", one)
            for result in report["results"]:
                warning, = result["runtime_warnings"]
                self.assertEqual(warning["code"], "LIMIT_ZERO_ITERATOR")
                self.assertEqual(warning["sides"], ["before", "after"])
            for result in (small, large):
                self.assertEqual(result["status"], "UNKNOWN")
                self.assertNotIn("key_row_bounds", result)
                proof = result["restricted_proofs"]["scalar_lookups"]
                self.assertEqual(proof["table_row_bounds"], {"P": 1})
                self.assertEqual(proof["key_row_bounds"], [{"table": "T", "columns": ["k"], "max": 1}])
                replay = verify_pair(a, b, *proof["replay_bounds"])
                self.assertEqual(replay["status"], "VERIFIED_BOUNDED")
                self.assertEqual(replay["runtime_warnings"], result["runtime_warnings"])
            explicit = verify_pair(a, b, "--rows", "2", "--explicit-rows")
            self.assertEqual(explicit["status"], "UNKNOWN")
            self.assertNotIn("restricted_proofs", explicit)
            self.assertIn("runtime_warnings", explicit)

    def test_lookup_restriction_requires_every_original_result_slot(self):
        from rbo_verifier.endpoint_probe import restricted_lookup_proof

        a, b = limited_lookup(ordered=True, output=False, offset=False, count=0)
        c, d = limited_lookup(ordered=False, output=False, offset=False)
        proof = restricted_lookup_proof(((c, d), (a, b)), 10**18)
        self.assertEqual(proof["results"], [{"result_ordinal": i, "proved": True} for i in range(2)])
        different = change(c, "take", offset=ONE)
        self.assertIsNone(restricted_lookup_proof(((different, d), (a, b)), 10**18))

        stream = io.StringIO()
        hashes = {"native_capture_sha256": "capture", "native_structure_sha256": [
            {"before": "c", "after": "d"}, {"before": "a", "after": "b"}]}
        with (mock.patch("native_adapter.endpoints.load_capture", return_value=(((c, d), (a, b)), hashes)),
              redirect_stdout(stream), redirect_stderr(stream)):
            main(["verify-endpoint", "--capture", "attempt.json", "--rows", str(10**18),
                  "--max-key-rows=T:k=1", "--solver", SOLVER])
        report = json.loads(stream.getvalue())
        self.assertEqual(report["status"], "VERIFIED_BOUNDED")
        warning, = report["runtime_warnings"]
        self.assertEqual(warning["result_ordinal"], 1)

    def test_sliced_singleton_lookup_requires_the_same_complete_slice(self):
        from rbo_verifier.physical_congruence import proves_endpoint

        for ordered, output, offset in product((False, True), repeat=3):
            with self.subTest(ordered=ordered, output=output, offset=offset):
                a, b = limited_lookup(ordered=ordered, output=output, offset=offset)
                self.assertFalse(proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), 10**18))
                p, t = a.tables
                tables = p, replace(t, unique_keys=(UniqueKey(("k",), False),))
                a, b = (replace(s, tables=tables) for s in (a, b))
                self.assertTrue(proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), 10**18))
                self.assertEqual(verify.solve(verify.build_problem(a, b, 2, 5000, explicit_rows=True),
                                              SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")
                changed = change(a, "take", offset=None if offset else ONE)
                self.assertFalse(proves_endpoint(ValidatedPlan(changed), ValidatedPlan(b), 10**18))
                if ordered:
                    key, = a.plan.node_map()["sorted"].order
                    changed = change(a, "sorted", order=(replace(key, ascending=False),))
                    self.assertFalse(proves_endpoint(ValidatedPlan(changed), ValidatedPlan(b), 10**18))

    def test_one_fetch_of_a_positive_slice_needs_the_entire_broadcast_build(self):
        from rbo_verifier.bounds import TableRowBounds
        from rbo_verifier.physical_scalar import broadcast_guard, drained_join_guards, lookup_source_bound, witness_bound

        empty = TableRowBounds(2, {"P": 0})
        for ordered, output, offset in product((False, True), repeat=3):
            with self.subTest(ordered=ordered, output=output, offset=offset):
                a, b = limited_lookup(ordered=ordered, output=output, offset=offset)
                self.assertEqual(broadcast_guard(b, b.plan.node_map()), "checked")
                # The check is not a join key or a join predicate.
                self.assertFalse(drained_join_guards(b, b.plan.node_map()))
                self.assertEqual(lookup_source_bound(((a, b),), 10**18), empty)
                self.assertEqual(witness_bound(((a, b),), TableRowBounds(10**18, {"P": 0})), empty)
                hit = verify.solve(verify.build_problem(a, b, empty, 5000), SOLVER, empty, 5000)
                self.assertEqual((hit.status, hit.witness_error_side), ("COUNTEREXAMPLE", "after"))
                self.assertFalse(hit.witness["P"])
                self.assertEqual(len(hit.witness["T"]), 2)

    def test_cancelled_or_unmatched_prefix_cannot_certify_a_broadcast_error(self):
        from rbo_verifier.bounds import TableRowBounds
        from rbo_verifier.physical_scalar import broadcast_guard, witness_bound

        for ordered, offset in product((False, True), repeat=2):
            def lookup(**options):
                return limited_lookup(ordered=ordered, output=True, offset=offset, **options)

            a, b = lookup()
            z, zero = lookup(count=0)
            empty = TableRowBounds(2, {"P": 0})
            check = verify.solve(verify.build_problem(z, zero, empty, 5000), SOLVER, empty, 5000)
            self.assertEqual(check.status, "UNKNOWN")
            _, shuffled = lookup(broadcast=False)
            _, missing = lookup(block=False)
            mismatch = {"limit" if ordered else "count": replace(ONE, value=3)}
            cases = [zero, shuffled, missing, change(b, "local", **mismatch),
                     change(b, "take", ensure_at_most_one=True),
                     change(b, "take", offset=ONE, count=replace(ONE, value=2**64 - 1))]
            if ordered:
                cases.append(change(b, "copy", columns=(Projection("alias", col("p")),)))
                if offset:
                    cases.append(change(b, "prefix", count=ONE))
            else:
                cases.append(change(b, "local", offset=ONE))
                *edges, gather = b.stage_graph.edges
                graph = replace(b.stage_graph, edges=(*edges, replace(gather, parallel=True)))
                cases.append(replace(b, stage_graph=graph))
            for other in cases:
                self.assertIsNone(broadcast_guard(other, other.plan.node_map()))
                self.assertIsNone(witness_bound(((a, other),), 10**18))

    def test_merge_needs_both_join_inputs_even_when_the_other_is_empty(self):
        from rbo_verifier.bounds import TableRowBounds
        from rbo_verifier.physical_scalar import drained_join_guards, lookup_source_bound

        for checked_left in (True, False):
            a, b = sorted_scalar_lookup(checked_left=checked_left)
            self.assertEqual(drained_join_guards(b, b.plan.node_map()), {"checked"})
            sample = lookup_source_bound(((a, b),), 10**18)
            self.assertEqual(sample, TableRowBounds(2, {"P": 0}))
            hit = verify.solve(verify.build_problem(a, b, sample, 5000), SOLVER, sample, 5000)
            self.assertEqual((hit.status, hit.witness_error_side), ("COUNTEREXAMPLE", "after"))
            self.assertFalse(hit.witness["P"])
            self.assertEqual(len(hit.witness["T"]), 2)

        # A guard that may be lazy must remain an exclusion.
        _, missing = sorted_scalar_lookup(block=False)
        _, zero = sorted_scalar_lookup(count=replace(ONE, value=0))
        dead = change(b, "attach", predicate=Expr("gt", (col("p"), col("z"))))
        for other in (missing, zero, dead, change(b, "take", offset=ONE),
                      change(b, "sorted", limit=replace(ONE, value=2))):
            self.assertFalse(drained_join_guards(other, other.plan.node_map()))
            self.assertIsNone(lookup_source_bound(((a, other),), 10**18))
        uncertain = verify.solve(verify.build_problem(a, missing, sample, 5000), SOLVER, sample, 5000)
        self.assertEqual(uncertain.status, "UNKNOWN")

    def test_lookup_sample_reports_its_own_caps_and_cannot_prove_the_requested_bound(self):
        a, b = sorted_scalar_lookup()

        def compare(*args):
            stream = io.StringIO()
            with (mock.patch("native_adapter.cli.load_for_verification", side_effect=[(a, "a"), (b, "b")]),
                  redirect_stdout(stream), redirect_stderr(stream)):
                main(["verify-endpoint", "before", "after", "--rows", "3", "--solver", SOLVER, *args])
            return json.loads(stream.getvalue())

        hit = compare()
        self.assertEqual((hit["status"], hit["witness_error_side"]), ("COUNTEREXAMPLE", "after"))
        self.assertEqual((hit["row_bound"], hit["witness_row_bound"]), (3, 2))
        self.assertNotIn("table_row_bounds", hit)
        self.assertEqual(hit["witness_table_row_bounds"], {"P": 0, "T": 2})
        restricted = compare("--table-rows", "T=1")
        self.assertEqual(restricted["status"], "VERIFIED_BOUNDED")
        self.assertEqual(restricted["table_row_bounds"], {"T": 1})
        self.assertNotIn("witness_row_bound", restricted)
        with mock.patch("rbo_verifier.driver._lookup_witness", return_value=None):
            full = compare()
        self.assertEqual(full["status"], "COUNTEREXAMPLE")
        self.assertNotIn("witness_row_bound", full)

    def test_partitioned_slice_matches_explicit_rows(self):
        from rbo_verifier.physical_congruence import proves_endpoint

        for ascending, offset in product((False, True), repeat=2):
            a, b = numbered_lookup(ascending=ascending, offset=offset)
            self.assertTrue(proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), 10**18))
            self.assertFalse(proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), 1 << 64))
            explicit = verify.build_problem(a, b, 2, 5000)
            self.assertIsNone(explicit.proof_method)
            self.assertEqual(verify.solve(explicit, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")

    def test_shuffled_row_number_eliminates_only_impossible_ties(self):
        for key, ties in ((("id",), False), (("k", "id"), False), (("id", "v"), True)):
            before, after = numbered_lookup()
            probe, lookup = before.tables
            tables = (probe, replace(lookup, unique_keys=(UniqueKey(key, False),)))
            observed = []

            def observe(scope, node, family):
                if node == "window":
                    observed.extend(bool(o.choices) for o in family.outcomes)

            # ROW_NUMBER partitions by k, orders by id and never sees v as
            # a tiebreaker. Distinct v can therefore leave two legal orders.
            with self.subTest(key=key):
                verify.build_problem(replace(before, tables=tables), replace(after, tables=tables),
                                     2, 5000, explicit_rows=True, after_node_observer=observe)
                self.assertEqual(observed, [ties, ties])

    def test_wrong_order_or_split_partition_keeps_the_physical_tasks(self):
        from rbo_verifier.physical_congruence import proves_endpoint

        for mutation in ({"reverse": True}, {"route": "id"}):
            a, b = numbered_lookup(**mutation)
            self.assertFalse(proves_endpoint(ValidatedPlan(a), ValidatedPlan(b), 10**18))
            explicit = verify.build_problem(a, b, 2, 5000, use_physical_congruence=True)
            self.assertEqual(verify.solve(explicit, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")

    def test_window_does_not_export_its_sort_order(self):
        a, b = numbered_lookup()
        # The downstream COUNT and MIN publish a fresh bag on both tasks.
        # Neither the grouped lookup nor the result inherits the ROW_NUMBER order.
        sequences = {}

        def observe(scope, node, family):
            if node in {"partial", "group", "use"}:
                sequences.setdefault(node, []).append(family.sequence)

        problem = verify.build_problem(replace(a, unordered_result=False), replace(b, unordered_result=False),
                                       2, 5000, explicit_rows=True, after_node_observer=observe)
        self.assertEqual(sequences, {n: [False, False] for n in ("partial", "group", "use")})
        self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")

        # Exposing the same window directly still needs a fresh result sort.
        nodes = b.plan.node_map()
        window = nodes["window"]
        source, stage = b.stage_graph.stages[1:3]
        output = replace(stage, nodes=(window.id,), outputs=(StageOutput(0, window.id),))
        graph = StageGraph(stage.id, (source, output), b.stage_graph.edges[:1])
        plan = Plan((nodes["lookup"], nodes["body"], window), window.id, ("rn",), ())
        direct = replace(b, plan=plan, stage_graph=graph)
        ValidatedPlan(direct)
        with self.assertRaisesRegex(SnapshotError, "fresh result sort or bag observation"):
            ValidatedPlan(replace(direct, unordered_result=False))
        *copies, number = window.columns
        tied = replace(number.expression, order_by=())
        ValidatedPlan(change(b, window.id, columns=(*copies, replace(number, expression=tied))))
        with self.assertRaisesRegex(SnapshotError, "partition or order keys"):
            no_keys = replace(number, expression=replace(tied, partition_by=()))
            ValidatedPlan(change(b, window.id, columns=(*copies, no_keys)))

    def test_merge_drains_the_complete_sort_but_a_top_needs_separate_proof(self):
        from rbo_verifier.physical_scalar import broadcast_guard

        a, b = physical_lookup()
        *base, out = b.plan.nodes
        order = (SortOrder("p", True, True),)
        sort = Sort("sorted", out.input, order, None, "intermediate")
        *sources, join = b.stage_graph.stages
        join = replace(join, nodes=(*join.nodes[:-1], sort.id), outputs=(StageOutput(0, sort.id),))
        root = Stage("result", (out.id,), (sort.id,), (StageOutput(0, out.id),), None)
        merge = StageEdge("merge", join.id, root.id, 0, 0, 0, "merge", order=order)
        graph = replace(b.stage_graph, stages=(*sources, join, root), edges=(*b.stage_graph.edges, merge), root_stage=root.id)
        final = replace(b, stage_graph=graph, unordered_result=False,
                        plan=replace(b.plan, nodes=(*base, sort, replace(out, input=sort.id, ordered=True))))
        before = replace(a, unordered_result=False, plan=replace(a.plan, root=sort.id,
                         nodes=(*a.plan.nodes, replace(sort, phase="undefined"))))
        verdict = verify.solve(verify.build_problem(before, final, 2, 5000), SOLVER, 2, 5000)
        self.assertEqual(verdict.status, "COUNTEREXAMPLE")
        top = change(final, sort.id, limit=ONE)
        self.assertIsNone(broadcast_guard(top, top.plan.node_map()))

    def test_endpoint_lifts_only_an_actual_witness(self):
        def compare(a, b, *args):
            out = io.StringIO()
            with (mock.patch("native_adapter.cli.load_for_verification", side_effect=[(a, "a"), (b, "b")]),
                  redirect_stdout(out), redirect_stderr(out)):
                main(["verify-endpoint", "before", "after", "--rows", str(10**18), "--solver", SOLVER, *args])
            return json.loads(out.getvalue())

        hit = compare(*physical_lookup(), "--table-rows", "P=0")
        self.assertEqual((hit["status"], hit["witness_error_side"]), ("COUNTEREXAMPLE", "after"))
        self.assertEqual(hit["row_bound"], 10**18)
        self.assertEqual(hit["witness_row_bound"], 2)
        self.assertEqual(hit["table_row_bounds"], {"P": 0})
        self.assertEqual(hit["witness"]["P"], [])
        # A proof under an extra scalar cardinality premise must not hide
        # a counterexample to the unrestricted comparison.
        hit = compare(*global_scalar_lookup())
        self.assertEqual((hit["status"], hit.get("witness_row_bound")), ("COUNTEREXAMPLE", 2))
        self.assertEqual(hit["witness"]["P"], [])
        with mock.patch("rbo_verifier.driver.solve", return_value=verify.Result("VERIFIED_BOUNDED", 2)):
            diagnostic = compare(*global_scalar_lookup())
        self.assertEqual(diagnostic["status"], "UNKNOWN")
        self.assertEqual(diagnostic["conditional_proof"]["max_initial_scalar_rows"], 1)
        self.assertNotIn("witness_row_bound", diagnostic)
        # A reversed sort with an offset of two agrees for every two-row table.
        a, b = numbered_lookup(reverse=True, offset=True)
        two = replace(ONE, value=2)
        a = change(a, "take", offset=two)
        relative = Expr("sub", (col("rn"), two), result_type="Uint64", nullable=False)
        b = change(b, "selected", predicate=Expr("and", (Expr("gt", (col("rn"), two)), Expr("lte", (relative, ONE)))))
        self.assertEqual(compare(a, b)["status"], "UNSUPPORTED")
        different = verify.build_problem(a, b, 3, 5000)
        self.assertEqual(verify.solve(different, SOLVER, 3, 5000).status, "COUNTEREXAMPLE")

    def test_keyless_block_join_fetches_the_checked_side_before_probing(self):
        from rbo_verifier.bounds import TableRowBounds
        from rbo_verifier.physical_scalar import broadcast_guard

        empty = TableRowBounds(2, {"P": 0})
        a, b = global_scalar_lookup()
        self.assertEqual(broadcast_guard(b, b.plan.node_map()), "checked")
        hit = verify.solve(verify.build_problem(a, b, empty, 5000), SOLVER, empty, 5000)
        self.assertEqual((hit.status, hit.witness_error_side), ("COUNTEREXAMPLE", "after"))
        self.assertEqual(len(hit.witness["T"]), 2)
        safe = TableRowBounds(2, {"T": 1})
        self.assertEqual(verify.solve(verify.build_problem(a, b, safe, 5000), SOLVER, safe, 5000).status,
                         "VERIFIED_BOUNDED")
        _, unknown = global_scalar_lookup(block=False)
        dead = change(b, "attach", predicate=Expr("gt", (col("p"), col("z"))))
        gather, left, right = b.stage_graph.edges
        shuffle = replace(left, kind="hash_shuffle", keys=("p",), hash_function="HashV2", use_spilling=False)
        rerouted = replace(b, stage_graph=replace(b.stage_graph, edges=(gather, shuffle, right)))
        for plan in (unknown, dead, rerouted):
            self.assertIsNone(broadcast_guard(plan, plan.plan.node_map()))
            result = verify.solve(verify.build_problem(a, plan, empty, 5000), SOLVER, empty, 5000)
            self.assertEqual(result.status, "UNKNOWN")

    def test_build_must_finish_even_on_an_empty_probe(self):
        from rbo_verifier.bounds import TableRowBounds
        from rbo_verifier.bundle import build_bundle_problem, build_scalar_guard_search

        for output in (True, False):
            a, b = physical_lookup(output=output)
            bound = TableRowBounds(2, {"P": 0})
            result = verify.solve(verify.build_problem(a, b, bound, 5000), SOLVER, bound, 5000)
            self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "after"))
            self.assertFalse(result.witness["P"])
            x, y = result.witness["T"]
            self.assertEqual(x["k"], y["k"])
            bundle = build_bundle_problem(((a, b),), bound, 5000, use_physical_congruence=True)
            buffered = verify.solve(bundle, SOLVER, bound, 5000)
            self.assertEqual((buffered.status, buffered.witness_error_side), ("COUNTEREXAMPLE", "after"))
            search = build_scalar_guard_search(((a, b),), bound, 5000)
            q, = verify.query_diagnostic_obligations(search, (search.semantic_mismatch,), SOLVER, 5000)
            self.assertEqual(q.status, "sat")
            safe = TableRowBounds(2, {"T": 1})
            proof = verify.solve(verify.build_problem(a, b, safe, 5000), SOLVER, safe, 5000)
            self.assertEqual(proof.status, "VERIFIED_BOUNDED")

    def test_demand_needs_the_build_implementation_and_route(self):
        from rbo_verifier.bounds import TableRowBounds

        for options in ({"block": False}, {"broadcast": False}):
            a, b = physical_lookup(**options)
            bound = TableRowBounds(2, {"P": 0})
            check = verify.solve(verify.build_problem(a, b, bound, 5000), SOLVER, bound, 5000)
            self.assertEqual(check.status, "UNKNOWN")
            self.assertIn("scalar subquery cardinality", check.reason)

    def test_a_dead_checked_column_is_not_evidence_of_an_error(self):
        from rbo_verifier.physical_scalar import broadcast_guard

        _, plan = physical_lookup(output=True)
        other = change(plan, "use", columns=(Projection("answer", col("p")),))
        self.assertIsNone(broadcast_guard(other, other.plan.node_map()))


class GroupedScalarTests(unittest.TestCase):
    @staticmethod
    def grouped_pair(nullable=True):
        # SELECT v WHERE k = p GROUP BY v, versus a single lookup that
        # first groups by (k, v) and checks the number of groups per k.
        def grouped(snapshot, keys):
            distinct = Aggregate("dedup", "body", keys, (), "undefined", False)
            nodes = []
            for node in snapshot.plan.nodes:
                if isinstance(node, Project) and node.input == "body":
                    nodes.append(distinct)
                    node = replace(node, input=distinct.id)
                nodes.append(node)
            return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes)))

        before, after = pair(domain=False, nullable=nullable)
        return grouped(before, ("v",)), grouped(after, ("k", "v"))

    def test_group_before_count_must_keep_values_per_invocation(self):
        from rbo_verifier.bounds import resolve_table_bounds
        from rbo_verifier.physical_congruence import bounded_scalar_guards, proves_endpoint

        before, _ = self.grouped_pair(nullable=False)
        _, after = physical_lookup()
        local = Aggregate("local", "body", ("k", "v"), (), "intermediate", False)
        merged = Aggregate("merged", local.id, local.keys, (), "final", False)
        probe, lookup, body, marked, *rest = after.plan.nodes
        nodes = (probe, lookup, body, local, merged, replace(marked, input=merged.id), *rest)
        left, right, groups, root = after.stage_graph.stages
        first = replace(right, nodes=("lookup", "body", "local"), outputs=(StageOutput(0, "local"),))
        second = Stage("dedup", ("merged", "marked", "partial"), ("local",), right.outputs, None)
        shuffle, *edges = after.stage_graph.edges
        by_value = replace(shuffle, id="values", consumer="dedup", keys=local.keys)
        by_key = replace(shuffle, producer="dedup")
        graph = replace(after.stage_graph, stages=(left, first, second, groups, root), edges=(by_value, by_key, *edges))
        staged = replace(after, plan=replace(after.plan, nodes=nodes), stage_graph=graph)
        checked = staged.plan.node_map()["checked"]
        for condition, expected in (({"key_row_bounds": ["T:k=1"]}, True), ({"dependencies": ["T:k=v"]}, True),
                                    ({"dependencies": ["T:v=k"]}, False), ({"key_row_bounds": ["T:k=2"]}, False)):
            with self.subTest(condition=condition):
                bound = resolve_table_bounds(10**18, [], before.tables, **condition)
                self.assertEqual(bounded_scalar_guards(staged, [(checked, checked.columns[-1])], bound), expected)
                self.assertEqual(proves_endpoint(ValidatedPlan(before), ValidatedPlan(staged), bound), expected)

    def test_suggest_value_dependency_before_raw_row_cap(self):
        before, after = self.grouped_pair()
        bound = 10**18
        proof = guard_probe.restricted_proof(before, after, before, bound, 5000, "unused", ())
        self.assertEqual(proof["replay_bounds"], [f"--rows={bound}", "--determines=T:k=v"])
        self.assertNotIn("key_row_bounds", proof)

        # A separate obligation on the raw input cannot rely on grouping.
        limit = RequiredGroupBound("lookup", ("k",), 1, "raw", guard_project="checked")
        choice = NativeContextBoundary(after, "join", (limit,))
        proof = guard_probe.restricted_proof(before, after, before, bound, 5000, "unused", (choice,))
        self.assertEqual(proof["replay_bounds"], [f"--rows={bound}", "--max-key-rows=T:k=1"])
        wrong = change(after, "attach", keys=(JoinKey("z", "k"),))
        self.assertIsNone(guard_probe.restricted_proof(before, wrong, before, bound, 5000, "unused", ()))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_repeated_values_can_break_a_scalar_when_grouping_is_removed(self):
        from rbo_verifier.bounds import resolve_table_bounds

        before, after = self.grouped_pair()
        raw_before, raw_after = pair(domain=False, nullable=True)
        bound = resolve_table_bounds(10**18, [], before.tables, dependencies=["T:k=v"])
        tiny = replace(bound, default=2)
        for lhs, rhs, grouped in ((before, after, True), (raw_before, after, False), (before, raw_after, False)):
            with self.subTest(raw_left=lhs is raw_before, raw_right=rhs is raw_after):
                proof = verify.build_transformation_pair_problem(
                    lhs, rhs, bound, observation_snapshot=before, structural_only=True)
                self.assertEqual(proof is not None, grouped)
                problem = verify.build_transformation_pair_problem(
                    lhs, rhs, tiny, observation_snapshot=before, explicit_rows=True)
                result = verify.solve(problem, SOLVER, tiny, 5000)
                self.assertEqual(result.status, "VERIFIED_BOUNDED" if grouped else "COUNTEREXAMPLE")
                if not grouped:
                    first, second = result.witness["T"]
                    self.assertEqual(first, second)


class AssignedScalarTests(unittest.TestCase):
    def setUp(self):
        self.anchor, self.after = pair(domain=False)
        self.before = copy_before_filter(self.after)
        self.guard = RequiredGroupBound("marked", ("k",), 1, "scalar count", guard_project="checked")

    def compare(self, *args, extra=(), after=None):
        choice = NativeContextBoundary(after or self.after, "count", (self.guard, *extra))
        loads = [(self.before, "a"), (choice, "b"), (self.anchor, "c")]
        command = "verify-scalar-timing" if "--timing" in args else "verify"
        out = io.StringIO()
        with (mock.patch("native_adapter.cli.load_for_verification", side_effect=loads),
              mock.patch("native_adapter.constant_context.check_files", return_value=None),
              redirect_stdout(out), redirect_stderr(out)):
            main([command, "before", "after", "--observation", "anchor", "--solver", SOLVER or "unused", *args])
        return json.loads(out.getvalue())

    def test_check_timing_crosses_only_plain_copies(self):
        for timing in ("producer", "consumer"):
            result = self.compare("--rows", str(10**18), "--timing", timing)
            self.assertEqual(result["status"], "VERIFIED_BOUNDED_CONDITIONAL")
            self.assertEqual(result["proof_method"], "keyed_scalar_demand_congruence")
            self.assertEqual(result["timing"], timing)
            self.assertEqual(result["native_structure_sha256"]["after"], "b")
            tie = RequiredGroupBound("attach", ("p",), 1, "visible sort tie")
            blocked = self.compare("--timing", timing, extra=(tie,))
            self.assertEqual(blocked["status"], "UNKNOWN")
            self.assertIn("visible sort tie", blocked["reason"])
        # A same-typed substitution can change which field is consumed.
        original = self.before.plan.node_map()["copy"].columns
        edited = change(self.before, "copy", columns=(original[0], Projection("s", col("p")), original[2]))
        self.assertFalse(proves(edited, self.after, timing="consumer"))
        with self.assertRaisesRegex(ValueError, "cannot trace"):
            verify_timing(edited, self.after, self.anchor, 2, None, 5000, 5000, "consumer")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_substituting_the_probe_column_still_changes_the_comparison(self):
        original = self.before.plan.node_map()["copy"].columns
        edited = change(self.before, "copy", columns=(Projection("z", col("p")), *original[1:]))
        self.assertFalse(proves(edited, self.after, timing="consumer"))
        report = verify_timing(edited, self.after, self.anchor, 2, SOLVER, 5000, 5000, "consumer")
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertEqual(report["outcomes"], {"before": "success", "after": "success"})

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_assigned_join_reports_unused_group_without_deciding_its_timing(self):
        for cap in (2, 10**18):
            report = self.compare("--rows", str(cap))
            self.assertEqual(report["status"], "UNKNOWN")
            self.assertEqual(report["in_domain_proof_method"], "logical_guarded_congruence")
            self.assertNotIn("proof_method", report)
            sample = report["guard_example"]
            self.assertEqual(sample["witness"]["P"], [])
            self.assertEqual(len(sample["witness"]["T"]), 2)
            self.assertEqual(sample["failed_guards"], [
                {"side": side, "node": "checked", "condition": "unprobed_group"} for side in ("before", "after")])
            proof = report["restricted_proofs"]["scalar_lookups"]
            self.assertEqual(proof["replay_bounds"], [f"--rows={cap}", "--max-key-rows=T:k=1"])
            replay = self.compare(*proof["replay_bounds"])
            self.assertEqual(replay["status"], "VERIFIED_BOUNDED")
            for field in ("row_bound", "key_row_bounds", "proof_method", "observation_kind"):
                self.assertEqual(replay[field], proof[field])
            self.assertNotIn("key_row_bounds", report)
        self.assertEqual(self.compare("--rows", "1")["status"], "VERIFIED_BOUNDED")
        self.assertEqual(self.compare("--rows", "2", "--explicit-rows")["status"], "UNSUPPORTED")
        self.assertEqual(self.compare("--rows", str(2**64))["status"], "UNSUPPORTED")
        self.assertEqual(self.compare("--rows", "2", extra=(replace(self.guard, guard_project="other"),))["status"],
                         "UNSUPPORTED")
        changed = change(self.after, "attach", keys=(JoinKey("z", "k"),))
        self.assertEqual(self.compare("--rows", "2", after=changed)["status"], "UNSUPPORTED")

    def test_lookup_recheck_cannot_ignore_changed_join_or_another_native_obligation(self):
        unknown_tie = RequiredGroupBound("attach", ("p",), 1, "tie")
        blocked = NativeContextBoundary(self.after, "join", (self.guard, unknown_tie))
        proof = guard_probe.restricted_proof(
            self.before, self.after, self.anchor, 2, 5000, "unused", (blocked,))
        self.assertIsNone(proof)
        changed = change(self.after, "attach", keys=(JoinKey("z", "k"),))
        proof = guard_probe.restricted_proof(self.before, changed, self.anchor, 2, 5000, "unused", ())
        self.assertIsNone(proof)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_changed_attachment_can_change_results_without_changing_producer_errors(self):
        changed = change(self.after, "attach", keys=(JoinKey("z", "k"),))
        report = self.compare("--rows", str(10**18), "--timing", "producer", after=changed)
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertEqual(report["outcomes"], {"before": "success", "after": "success"})
        self.assertEqual(report["sample_bounds"]["row_bound"], 2)
        self.assertTrue(report["witness"]["P"])
        self.assertTrue(report["witness"]["T"])


class KeyedScalarTests(unittest.TestCase):
    @staticmethod
    def self_read(snapshot, source="p"):
        probe, lookup, *rest = snapshot.plan.nodes
        outer, inner = snapshot.tables
        table = replace(outer, columns=(*outer.columns, inner.columns[1]))
        lookup = replace(lookup, table=table.name, columns=(ScanColumn(source, "k"), ScanColumn("v", "v")))
        return replace(snapshot, plan=replace(snapshot.plan, nodes=(probe, lookup, *rest)), tables=(table,))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_eager_counts_can_use_a_covering_probe_before_the_gate(self):
        from native_adapter.scalar_demand import _sites
        from native_adapter.scalar_timing import _problem

        gate = Expr("lt", (col("z"), Expr("literal", result_type="Int64", nullable=False, value=3)))
        a, b = map(self.self_read, pair(domain=False, gate=gate))
        for left, right, side in ((a, b, "before"), (b, a, "after")):
            proof = verify_timing(left, right, a, 10**18, SOLVER, 5000, 5000, "producer", structural_only=True)
            self.assertEqual(proof["proof_method"], "keyed_scalar_demand_congruence")
            for mode in ("consumer", "independent"):
                hit = verify_timing(left, right, a, 2, SOLVER, 5000, 5000, mode)
                self.assertEqual(hit["witness_error_side"], side)
            plans = {"before": ValidatedPlan(left), "after": ValidatedPlan(right)}
            sites = {k: _sites(v) for k, v in plans.items()}
            problem, branches, _ = _problem(plans, sites, 2, "producer", 5000, errors_only=False)
            checks = verify.query_diagnostic_obligations(problem, branches, SOLVER, 5000)
            self.assertEqual([q.status for q in checks], ["unsat", "unsat"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_a_second_column_on_the_same_scan_does_not_cover_the_keys(self):
        for source in ("p", "z"):
            a, b = (self.self_read(s, source) for s in pair(domain=False))
            for mode in ("independent", "producer"):
                result = verify_timing(a, b, a, 10**18, SOLVER, 5000, 5000, mode)
                if source == "p":
                    self.assertEqual(result["status"], "VERIFIED_BOUNDED_CONDITIONAL")
                else:
                    self.assertEqual(result["witness_error_side"], "after")
                    self.assertEqual(len(result["witness"]["P"]), 2)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_limit_zero_requires_total_inputs_even_with_an_empty_result(self):
        for unique, ordered in product((False, True), repeat=2):
            before, _ = pair(domain=False)
            if unique:
                p, t = before.tables
                before = replace(before, tables=(p, replace(t, unique_keys=(UniqueKey(("k",), False),))))
            a = (sorted_prefix(before, top=False, count=replace(ONE, value=0)) if ordered else take(before, 0))
            scan = a.plan.node_map()["probe"]
            empty = Filter("empty", scan.id, replace(TRUE, value=False))
            b = replace(a, plan=Plan((scan, empty), empty.id, ("p",), ()), unordered_result=True)
            for left, right in ((a, b), (b, a)):
                proof = verify.build_transformation_pair_problem(
                    left, right, 10**18, observation_snapshot=a, structural_only=True)
                self.assertEqual(proof is not None, unique)
                if unique:
                    self.assertEqual(proof.observation_kind, "sequence" if ordered else "bag")
                for explicit in (True, False):
                    p = verify.build_transformation_pair_problem(
                        left, right, 2, 5000, observation_snapshot=a, explicit_rows=explicit)
                    result = verify.solve(p, SOLVER, 2, 5000)
                    self.assertEqual(result.status, "VERIFIED_BOUNDED" if unique else "COUNTEREXAMPLE")
                    if not unique:
                        self.assertEqual(result.witness_error_side, "before" if left is a else "after")
            populated = change(b, "empty", predicate=TRUE)
            self.assertIsNone(verify.build_transformation_pair_problem(
                a, populated, 10**18, observation_snapshot=a, structural_only=True))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_hidden_sort_key_keeps_demand_and_is_private_to_the_proof(self):
        from rbo_verifier.terminal_order import logical_terminal
        before, after = pair(domain=False)
        for unique in (False, True):
            a = hidden_key_page(before, top=False, unique=unique)
            b = hidden_key_page(after, top=True, unique=unique)
            # The public terminal comparison still cannot observe z.
            self.assertIsNone(logical_terminal(ValidatedPlan(a)))
            for left, right in ((a, b), (b, a)):
                proof = verify.build_transformation_pair_problem(
                    left, right, 10**18, observation_snapshot=a, structural_only=True)
                if unique:
                    self.assertEqual((proof.proof_method, proof.observation_kind), ("logical_bag_congruence", "sequence"))
                else:
                    self.assertIsNone(proof)
                    self.assertIsNotNone(guard_probe.prepare(left, right, a, 10**18, 5000))
                for explicit in (True, False):
                    problem = verify.build_transformation_pair_problem(
                        left, right, 2, 5000, observation_snapshot=a, explicit_rows=explicit)
                    self.assertEqual(problem.observation_kind, "sequence")
                    self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status,
                                     "VERIFIED_BOUNDED" if unique else "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_hidden_order_mutations_need_a_public_counterexample(self):
        before, after = pair(domain=False)
        a = hidden_key_page(before, top=False, unique=True)
        b = hidden_key_page(after, top=True, unique=True)
        for changes in (dict(order=(SortOrder("z", False, True),)), dict(order=(SortOrder("p", True, True),)),
                        dict(limit=replace(ONE, value=2))):
            wrong = change(b, "order", **changes)
            self.assertIsNone(verify.build_transformation_pair_problem(
                a, wrong, 10**18, observation_snapshot=a, structural_only=True))
            for explicit in (True, False):
                problem = verify.build_transformation_pair_problem(
                    a, wrong, 2, 5000, observation_snapshot=a, explicit_rows=explicit)
                self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, "COUNTEREXAMPLE")
                if "order" in changes:
                    # The hidden ranks can differ while both pages still return p=1.
                    rows = {"P": [dict(p=1, z=2), dict(p=1, z=3)], "T": [dict(k=1, v=0)]}
                    result = verify.replay_input(problem, SOLVER, rows, timeout_ms=5000)
                    self.assertEqual(result.status, "WITNESS_NOT_REPRODUCED")

    def test_unordered_pages_keep_the_actual_interval_and_the_input_order(self):
        from rbo_verifier.terminal_order import unordered_page
        a, b = pair(domain=False, output=True)
        first = take(a, 4, skip=2)
        for size, skip, span in ((1, 1, (3, 4)), (20, 1, (3, 6)), (1, 6, (6, 6))):
            page = unordered_page(ValidatedPlan(take(first, size, skip=skip, name="cap")))
            self.assertEqual(page.interval, span)
            self.assertFalse(any(isinstance(n, Limit) for n in page.bag.snapshot.plan.nodes))
        ordered = replace(sorted_prefix(b, top=False), unordered_result=True)
        self.assertIsNone(unordered_page(ValidatedPlan(ordered)))
        self.assertIsNone(unordered_page(ValidatedPlan(take(a, 0))))
        self.assertIsNone(unordered_page(ValidatedPlan(change(first, "take", ensure_at_most_one=True))))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_guarded_unordered_slice_does_not_make_an_unused_lookup_total(self):
        for output in (True, False):
            a, b = (take(take(s, 1, skip=1), 1001, name="client") for s in pair(output=output, domain=False))
            for left, right in ((a, b), (b, a)):
                for explicit in (True, False):
                    problem = verify.build_transformation_pair_problem(
                        left, right, 2, 5000, observation_snapshot=a, explicit_rows=explicit)
                    if not explicit:
                        self.assertEqual(problem.proof_method, "logical_guarded_congruence")
                    self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, "UNKNOWN")
                self.assertIsNotNone(guard_probe.prepare(left, right, a, 10**18, 5000))
            # A different interval or a changed producer cannot reuse the proof.
            self.assertIsNone(guard_probe.prepare(a, change(b, "take", offset=None), a, 10**18, 5000))
            self.assertIsNone(guard_probe.prepare(a, deduplicate_lookup(b), a, 10**18, 5000))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_timing_uses_a_client_take_only_with_strict_headroom(self):
        for output in (True, False):
            # The left join has a conservative bound of four output rows.
            a, b = (take(s, 5) for s in pair(domain=False, output=output))
            result = find_demand_input(a, b, a, 2, SOLVER, 5000, 5000)
            self.assertEqual(result["status"], "CANDIDATE")
            for mode, status in (("producer", "COUNTEREXAMPLE_CONDITIONAL"),
                                 ("consumer", "VERIFIED_BOUNDED_CONDITIONAL")):
                check = verify_timing(a, b, a, 2, SOLVER, 5000, 5000, mode)
                self.assertEqual(check["status"], status)
                with self.assertRaisesRegex(ValueError, "streaming"):
                    verify_timing(a, b, a, 10**18, SOLVER, 5000, 5000, mode)
            for changed in (change(b, "take", count=replace(ONE, value=4)), change(b, "take", offset=ONE)):
                with self.assertRaisesRegex(ValueError, "streaming"):
                    find_demand_input(a, changed, a, 2, SOLVER, 5000, 5000)
            # Failure to drain at the largest requested bound says nothing
            # about a proof under the smaller cap.
            example, proof = explain_timing(a, b, a, 10**18, (2, 10**18), SOLVER, 5000, 5000)
            self.assertEqual(example["conflict"], "producer")
            self.assertEqual((proof["timing"], proof["row_bound"]), ("consumer", 2))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_streaming_timing_example_is_only_a_lookup_only_sample(self):
        for output, skip in product((False, True), (None, 1)):
            a, b = (take(s, 1, skip=skip) for s in pair(domain=False, output=output))
            example, proof = explain_timing(a, b, a, 10**18, (2, 10**18), SOLVER, 5000, 5000)
            self.assertIsNone(proof)
            self.assertEqual(example["conflict"], "producer")
            self.assertEqual(example["table_row_bounds"], {"P": 0})
            probes = example["candidate"]["witness"]
            self.assertEqual(probes["P"], [])
            self.assertEqual(len(probes["T"]), 2)
            # Preserve the restriction in a direct replay. At the original
            # bound an early Take can still leave a failing probe unread.
            from rbo_verifier.bounds import TableRowBounds
            tiny = TableRowBounds(2, {"P": 0})
            report = verify_timing(a, b, a, tiny, SOLVER, 5000, 5000, "producer")
            self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
            with self.assertRaisesRegex(ValueError, "streaming"):
                find_demand_input(a, b, a, 2, SOLVER, 5000, 5000)
            zero = change(b, "take", count=replace(ONE, value=0))
            self.assertEqual(explain_timing(a, zero, a, 2, (2,), SOLVER, 5000, 5000), (None, None))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_timing_below_a_sorted_page_keeps_hidden_keys_private(self):
        a, b = (hidden_key_page(s, top=i == 1, unique=False) for i, s in enumerate(pair(domain=False)))
        page = tuple(change(sorted_prefix(s, top=False), "take", offset=ONE) for s in pair(domain=False))
        for left, right in ((a, b), page):
            example, proof = explain_timing(left, right, left, 10**18, (2, 10**18), SOLVER, 5000, 5000)
            self.assertEqual(example["conflict"], "producer")
            self.assertEqual((proof["timing"], proof["row_bound"]), ("consumer", 10**18))
            self.assertIn("skipped rows", proof["assumption"])
            self.assertEqual(proof["observation_kind"], "sequence")
        # A change in the private field alone cannot witness a visible
        # difference. The associated producer error remains observable.
        zero = Expr("literal", result_type="Int64", nullable=False, value=0)
        keys = Project("keys", "use", (Projection("p", col("p")), Projection("z", zero)), False)
        other = change(b, "order", input=keys.id)
        other = replace(other, plan=replace(other.plan, nodes=(*other.plan.nodes, keys)))
        result = verify_timing(a, other, a, 2, SOLVER, 5000, 5000, "consumer")
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertNotIn("witness", result)
        result = verify_timing(a, other, a, 2, SOLVER, 5000, 5000, "producer")
        self.assertEqual(result["witness_error_side"], "after")
        # Different offsets or too small a top cannot be matched.
        left, right = page
        with self.assertRaisesRegex(ValueError, "matching terminal"):
            verify_timing(left, change(right, "take", offset=None), left, 2, SOLVER, 5000, 5000, "consumer")
        with self.assertRaisesRegex(ValueError, "streaming"):
            verify_timing(left, change(right, "sorted", limit=ONE), left, 2, SOLVER, 5000, 5000, "consumer")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_boolean_lookup_needs_a_read_in_each_failing_group(self):
        for domain in (True, False):
            for predicate in (col("s"), Expr("not", (col("s"),))):
                a, b = (change(s, "use", predicate=predicate) for s in pair(domain=domain, payload="Bool"))
                for left, right in ((a, b), (b, a)):
                    self.assertEqual(proves(left, right), domain)
                    problem = verify.build_transformation_pair_problem(
                        left, right, 2, 5000, observation_snapshot=a, explicit_rows=True)
                    expected = "VERIFIED_BOUNDED" if domain else "UNKNOWN"
                    self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_returned_page_preserves_the_skipped_and_visible_probes(self):
        # A duplicate needs ids 1 and 2. At offset 1 the page must see
        # one of them until BOTH -1 and 0 can precede them.
        timeout_ms = 15_000
        for cutoff, skip, first_hidden in ((0, 0, None), (-1, 0, 3), (-1, 1, None), (-2, 1, 4), (0, 2, 2)):
            before, after = self_lookup_page(cutoff, skip)
            for bound in (2, 3, 4, 10**18):
                expected = "UNKNOWN" if first_hidden and bound >= first_hidden else "VERIFIED_BOUNDED"
                for a, b in ((before, after), (after, before)):
                    with self.subTest(cutoff=cutoff, skip=skip, bound=bound, reverse=a is after):
                        problem = verify.build_transformation_pair_problem(
                            a, b, bound, timeout_ms, observation_snapshot=before, explicit_rows=bound <= 4)
                        if bound > 4:
                            self.assertEqual(problem.solver_row_bound, 3 + skip)
                            self.assertEqual(problem.proof_method, "logical_guarded_congruence")
                        result = verify.solve(problem, SOLVER, bound, timeout_ms)
                        self.assertEqual(result.status, expected, result.reason)
                        if expected == "UNKNOWN":
                            self.assertIn("the result slice may omit a failing scalar group", result.reason)

    def test_page_reduction_rejects_weaker_guards_and_other_slices(self):
        from rbo_verifier.logical_proofs import LogicalComparison
        from rbo_verifier.logical_scalar import returned_page

        a, b = self_lookup_page(-2, 1)
        reduction = LogicalComparison((ValidatedPlan(a), ValidatedPlan(b)), 10**18, True).guard_reduction()
        self.assertEqual(reduction.sites, {ScalarGuard("after", "checked", GuardKind.UNREAD_PAGE)})
        problem = verify.build_transformation_pair_problem(a, b, 10**18, 5000, observation_snapshot=a)
        guard, = problem.soundness_exclusions
        self.assertTrue(reduction.covers([guard]))
        for other in (ScalarGuard("after", "checked", GuardKind.UNPROBED), ScalarGuard("after", "checked"), None):
            self.assertFalse(reduction.covers([replace(guard, scalar_guard=other)]))
        for cap in (1, 2, 3, 4):
            _, trimmed = self_lookup_page(-2, 1, cap=cap, count=2)
            page = returned_page(trimmed)
            self.assertEqual(page and (page.skip, page.count), None if cap == 1 else (1, min(2, cap - 1)))
        another = Limit("again", "take", ONE, None, "undefined")
        nested = replace(b, plan=replace(b.plan, root="again", nodes=(*b.plan.nodes, another)))
        self.assertEqual(returned_page(nested), returned_page(b))
        self.assertIsNone(returned_page(change(nested, "again", offset=ONE)))
        self.assertIsNone(returned_page(change(nested, "again", count=replace(ONE, value=0))))
        self.assertIsNone(returned_page(change(nested, "take", count=replace(ONE, value=2))))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_outer_take_retains_the_original_returned_page(self):
        def client_cap(s):
            aliases = Project("aliases", s.plan.root, tuple(Projection(k, col(k)) for k in s.plan.output), True)
            cap = Limit("client", aliases.id, replace(ONE, value=1001), None, "undefined")
            return replace(s, plan=replace(s.plan, root=cap.id, nodes=(*s.plan.nodes, aliases, cap)))

        # A mandatory read at offset one still needs the skipped probe
        # and the first returned probe, even with an extra client cap.
        for cutoff, expected in ((-1, "VERIFIED_BOUNDED"), (-2, "UNKNOWN")):
            a, b = map(client_cap, self_lookup_page(cutoff, 1))
            for bound in (4, 10**18):
                p = verify.build_transformation_pair_problem(
                    a, b, bound, 15000, observation_snapshot=a, explicit_rows=bound == 4)
                self.assertEqual(verify.solve(p, SOLVER, bound, 15000).status, expected, (cutoff, bound))
                if bound == 10**18:
                    self.assertEqual(p.solver_row_bound, 4)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_page_example_keeps_rows_that_hide_a_failing_lookup(self):
        a, b = self_lookup_page(-2, 1)
        probe = guard_probe.prepare(a, b, a, 10**18, 5000)
        report = guard_probe.check(probe, SOLVER, 10**18, 5000)
        example = report["guard_example"]
        self.assertEqual(example["failed_guards"], [{"side": "after", "node": "checked", "condition": "unread_page"}])
        self.assertEqual(sorted(r["z"] for r in example["witness"]["P"]), [-1, 0, 1, 2])
        # The join key still matches both duplicate rows. Grouping by
        # payload before COUNT can incorrectly discard a failing copy.
        self.assertIsNone(guard_probe.prepare(a, deduplicate_lookup(b), a, 10**18, 5000))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_unprobed_failure_depends_on_shared_unique_key_and_cutoff(self):
        bound = 10**18
        for options, status in (
            ({}, "VERIFIED_BOUNDED"),
            (dict(output=False, nullable=True), "VERIFIED_BOUNDED"),
            (dict(cutoff=2), "UNKNOWN"),
            (dict(unique=False), "UNKNOWN"),
        ):
            before, after = self_lookup(**options)
            for a, b in ((before, after), (after, before)):
                with self.subTest(options=options, reverse=a is after):
                    problem = verify.build_transformation_pair_problem(a, b, bound, 5000, observation_snapshot=before)
                    self.assertEqual(problem.solver_row_bound, 2)
                    self.assertEqual(problem.proof_method, "logical_guarded_congruence")
                    self.assertEqual(verify.solve(problem, SOLVER, bound, 5000).status, status)
                    explicit = verify.build_transformation_pair_problem(
                        a, b, 2, 5000, observation_snapshot=before, explicit_rows=True)
                    self.assertIsNone(explicit.solver_row_bound)
                    self.assertEqual(verify.solve(explicit, SOLVER, 2, 5000).status, status)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_one_parameter_row_can_supply_two_lookup_matches(self):
        def form(s):
            # The positive row supplies the domain, two negative rows
            # supply the duplicate match. A gate can hide the only probe.
            table, lookup = s.tables
            table = replace(table, columns=(*table.columns, lookup.columns[1]))
            probe, source, *middle, test = s.plan.nodes
            zero = Expr("literal", result_type="Int64", nullable=False, value=0)
            probe = replace(probe, predicate=Expr("gt", (col("z"), zero)))
            source = replace(source, table="P", predicate=Expr("lt", (col("w"), zero)),
                             columns=(ScanColumn("p", "k"), ScanColumn("z", "w"), ScanColumn("v", "v")))
            gate = Expr("lt", (col("z"), replace(zero, value=3)))
            test = replace(test, predicate=Expr("and", (test.predicate, gate)))
            return replace(s, tables=(table,), plan=replace(s.plan, nodes=(probe, source, *middle, test)))

        a, b = map(form, pair())
        self.assertEqual(unprobed_key_bound(ValidatedPlan(b)), ("checked", 3))
        for bound, status in ((2, "VERIFIED_BOUNDED"), (3, "UNKNOWN"), (10**18, "UNKNOWN")):
            problem = verify.build_transformation_pair_problem(
                a, b, bound, 5000, observation_snapshot=a, explicit_rows=bound <= 3)
            self.assertEqual(problem.solver_row_bound, 3 if bound > 3 else None)
            self.assertEqual(verify.solve(problem, SOLVER, bound, 5000).status, status)

        # A partial key allows two different parameter tuples to
        # contribute to the same group. Keep both derivations.
        params = b.plan.node_map()["params"]
        wider = change(b, "params", columns=(*params.columns, Projection("extra", col("z"))))
        wider = change(wider, "keys", keys=("arg", "extra"))
        self.assertEqual(unprobed_key_bound(ValidatedPlan(wider)), ("checked", 4))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_unprobed_self_join_needs_two_complete_derivations(self):
        a, b = self_lookup(joined=True)
        for bound, status in ((3, "VERIFIED_BOUNDED"), (4, "UNKNOWN"), (10**18, "UNKNOWN")):
            problem = verify.build_transformation_pair_problem(
                a, b, bound, 5000, observation_snapshot=a, explicit_rows=bound <= 4)
            self.assertEqual(problem.solver_row_bound, 4 if bound > 4 else None)
            self.assertEqual(verify.solve(problem, SOLVER, bound, 5000).status, status)
        probe = guard_probe.prepare(a, b, a, 10**18, 5000)
        example = guard_probe.check(probe, SOLVER, 10**18, 5000)["guard_example"]
        self.assertEqual(example["sample_bounds"]["row_bound"], 4)
        self.assertEqual(len(example["witness"]["P"]), 4)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_timing_search_rechecks_the_four_row_self_join(self):
        from native_adapter.cli import check_pair

        a, b = self_lookup(joined=True)
        def load(path, **kwargs):
            return (a, "a") if str(path) == "left" else (b, "b")

        code, report = check_pair(["left", "right", "--observation", "left", "--solver", SOLVER,
                                   "--row-bounds", "2", "3", str(10**18), "--search-scalar-witness"], load)
        self.assertEqual(code, 2)
        two, three, large = report["results"]
        for r in (two, three):
            self.assertEqual(r["status"], "VERIFIED_BOUNDED")
            self.assertNotIn("scalar_timing_example", r)
        self.assertEqual(large["status"], "UNKNOWN")
        example = large["scalar_timing_example"]
        self.assertEqual((example["conflict"], example["row_bound"]), ("producer", 4))
        self.assertEqual(len(example["candidate"]["witness"]["P"]), 4)
        proof = large["scalar_timing_proof"]
        self.assertEqual((proof["timing"], proof["row_bound"]), ("consumer", 10**18))

    def test_reduction_requires_stable_group_keys_and_full_count_headroom(self):
        a, b = self_lookup(unique=False)
        checked = b.plan.node_map()["checked"]
        self.assertEqual(unprobed_key_bound(ValidatedPlan(b)), ("checked", 2))
        self.assertIsNone(guard_reduction(ValidatedPlan(a), ValidatedPlan(b), 2**64, (a, b)))
        # MIN can change after deletion, creating a new match.
        changed = change(b, "checked", columns=(*checked.columns, Projection("m", col("m"))))
        changed = change(changed, "attach", keys=(JoinKey("p", "m"),))
        self.assertIsNone(unprobed_key_bound(ValidatedPlan(changed)))
        limit = Limit("first", "probe", ONE, None, "undefined")
        limited = change(b, "attach", left=limit.id)
        limited = replace(limited, plan=replace(limited.plan, nodes=(*limited.plan.nodes, limit)))
        self.assertIsNone(unprobed_key_bound(ValidatedPlan(limited)))

    def test_only_a_complete_parameter_tuple_fixes_the_group(self):
        for dtype in ("Bool", "Date", "Utf8", "Decimal(12,2)"):
            _, snapshot = pair(key_type=dtype, nullable=True)
            probe, lookup = snapshot.plan.nodes[:2]
            keys = Aggregate("keys", probe.id, ("p", "z"), (), "undefined", False)
            cross = Join("cross", keys.id, lookup.id, "cross", (), TRUE)
            plan = Plan((probe, lookup, keys, cross), cross.id, ("p", "z"), ())
            snapshot = replace(snapshot, plan=plan)
            schemas = ValidatedPlan(snapshot).schemas
            for fixed, limit in ((("p", "z"), 7), (("p",), 49)):
                # Seven rows with the same p but different z can all
                # contribute to that one p, once for each lookup row.
                self.assertEqual(input_cardinality_bound(snapshot, cross.id, 7, schemas, group_columns=fixed),
                                 limit, (dtype, fixed))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_keyed_scalar_reattaches_decimal_nan_even_for_required_keys(self):
        rows = {"P": [dict(p=decimal.NAN, z=0)], "T": [dict(k=decimal.NAN, v=42)]}
        for nullable in (False, True):
            before, after = pair(key_type="Decimal(12,2)", output=True, nullable=nullable, null_safe=True)
            exact = change(after, "attach", keys=(JoinKey("p", "arg", equal_nulls=True),))
            lost = change(after, "attach", keys=(JoinKey("p", "arg"),))
            self.assertTrue(proves(before, exact))
            self.assertFalse(proves(before, lost))
            for other, expected in ((exact, "WITNESS_NOT_REPRODUCED"), (lost, "COUNTEREXAMPLE")):
                p = verify.build_transformation_pair_problem(
                    before, other, 2, 5000, observation_snapshot=before, explicit_rows=True)
                self.assertEqual(verify.replay_input(p, SOLVER, rows, timeout_ms=5000).status, expected)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_keyed_singleton_keeps_the_complete_payload_type(self):
        for dtype in ("Bool", "Date", "Timestamp", "Utf8", "String", "Decimal(12,2)"):
            with self.subTest(dtype=dtype):
                a, b = pair(output=True, payload=dtype)
                self.assertTrue(proves(a, b))
                self.assertTrue(proves(b, a))
                self.assertFalse(proves(a, deduplicate_lookup(b)))
                p = verify.build_transformation_pair_problem(
                    a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
                self.assertEqual(verify.solve(p, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_error_and_exclusion_match_duplicate_base_rows(self):
        # Three slots allow a bad group and an unrelated good group to coexist.
        for domain, optional, gated, output in product((False, True), repeat=4):
            if gated and output:
                continue  # The test plan places the gate on a comparison.
            for nullable, null_safe in ((False, False), (True, False), (True, True)):
                with self.subTest(domain=domain, optional=optional, gated=gated, output=output,
                                  nullable=nullable, null_safe=null_safe):
                    self._check_guard(domain, optional, gated, output, nullable, null_safe)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_intermediate_copies_preserve_the_duplicate_row_error_condition(self):
        for optional, gated, swap in product((False, True), repeat=3):
            for nullable, null_safe in ((False, False), (True, False), (True, True)):
                with self.subTest(optional=optional, gated=gated, nullable=nullable, null_safe=null_safe, swap=swap):
                    self._check_guard(False, optional, gated, False, nullable, null_safe, copied=True, swap=swap)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_inline_gate_and_failing_group_must_match_the_same_probe(self):
        for domain, optional, swap in product((False, True), repeat=3):
            for nullable, null_safe in ((False, False), (True, False), (True, True)):
                with self.subTest(domain=domain, optional=optional, swap=swap, nullable=nullable, null_safe=null_safe):
                    self._check_guard(domain, optional, True, False, nullable, null_safe,
                                      copied=swap, swap=swap, inline="and")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_disjunction_must_read_the_scalar_for_the_failing_key(self):
        for domain, optional, swap in product((False, True), repeat=3):
            with self.subTest(domain=domain, optional=optional, swap=swap):
                self._check_guard(domain, optional, True, False, True, True,
                                  copied=swap, swap=swap, inline="or")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_selected_branch_and_failing_group_must_match_the_same_probe(self):
        for port in ("then", "else", "condition"):
            for domain, optional, swap in product((False, True), repeat=3):
                with self.subTest(port=port, domain=domain, optional=optional, swap=swap):
                    self._check_guard(domain, optional, True, False, True, True,
                                      copied=swap, swap=swap, inline=port)

    def _check_guard(self, domain, optional, gated, output, nullable, null_safe, *, copied=False, swap=False,
                     inline=None):
        three = Expr("literal", result_type="Int64", nullable=False, value=3)
        gate = Expr("lt", (col("z"), three))
        _, plan = pair(domain=domain, nullable=nullable, null_safe=null_safe,
                       gate=gate if gated and not inline else None, output=output)
        if copied:
            plan = copy_before_filter(plan, swap=swap)
        if inline:
            comparison = plan.plan.node_map()["use"].predicate
            gate = Expr("lt", (col("s" if swap else "z"), three))
            if inline == "or":
                # Only the bypass reads z. A NULL z must fail the read
                # proof even though the comparison has a present operand.
                bypass = replace(gate, kind="gte")
                comparison = replace(comparison, args=(three, comparison.args[1]))
                predicate = Expr("or", (bypass, Expr("not", (comparison,))))
            elif inline == "and":
                predicate = Expr("and", (comparison, gate))
            else:
                # All three tests need the lookup exactly when z < 3.
                # NULL z selects neither arm of a nullable MiniKQL If.
                branches = {
                    "then": (gate, comparison, TRUE),
                    "else": (replace(gate, kind="gte"), TRUE, comparison),
                    "condition": (comparison, gate, replace(TRUE, value=False)),
                }
                predicate = Expr("if", branches[inline], result_type="Bool", nullable=True)
            plan = change(plan, "use", predicate=predicate)
        if optional:
            probe, lookup = plan.tables
            p, z = probe.columns
            probe = replace(probe, columns=(p, replace(z, nullable=True)))
            plan = replace(plan, tables=(probe, lookup))
        script = smt.Script(10000)
        db = Database(plan, 3, script, logical_key_compaction=True)
        guards = []
        result = Evaluation(db, Encoder(script), guards).boundary(
            ValidatedPlan(plan), "after", model_scalar_demand=True)
        outcome, = result.outcomes
        exclusion, = guards
        self.assertEqual(outcome.enabled, smt.TRUE)
        self.assertFalse(outcome.choices)
        error, excluded = expected_failures(
            db.witness, domain=domain, null_safe=null_safe, gated=gated, output=output, inline=bool(inline))
        script.assert_obligation(smt.or_(
            smt.not_(smt.eq(outcome.error, error)),
            smt.not_(smt.eq(exclusion.predicate, excluded)),
        ))

        def check(formula, expected):
            answer = subprocess.run([SOLVER, "-in"], input=formula, text=True,
                                    capture_output=True, timeout=15, check=True)
            self.assertEqual(answer.stdout.strip(), expected, answer.stderr)

        check(script.render(), "unsat")
        # A proof from contradictory input constraints would pass the
        # first check. Require an actual failing group in the same model.
        check(script.render_branch(smt.or_(error, excluded)), "sat")

    def test_domain_reaches_every_group_including_null_keys(self):
        for options in ({}, {"output": True}, {"nullable": True}, {"nullable": True, "null_safe": True}):
            with self.subTest(**options):
                left, right = pair(**options)
                self.assertTrue(proves(left, right))
                problem = verify.build_transformation_pair_problem(
                    left, right, 10**18, 5000, observation_snapshot=left, structural_only=True)
                self.assertEqual(problem.proof_method, "logical_keyed_scalar_congruence")
                report = find_demand_input(left, right, left, 10**18, None, 5000, 5000)
                self.assertEqual(report["status"], "NO_CANDIDATE")

    def test_both_obligations_and_count_capacity_are_required(self):
        left, right = pair()
        nodes = right.plan.node_map()
        self.assertFalse(proves(left, right, 2**64))
        changed = change(right, "use", predicate=Expr("lt", (col("z"), col("s"))))
        self.assertFalse(proves(left, changed))
        count, minimum = nodes["group"].aggregates
        # Counting payloads would lose NULL occurrences and therefore errors.
        self.assertFalse(proves(left, change(right, "group", aggregates=(replace(count, input="v"), minimum))))
        self.assertFalse(proves(left, change(right, "checked", columns=nodes["checked"].columns[::2])))
        self.assertFalse(proves(left, change(right, "attach", keys=(JoinKey("z", "arg"),))))
        self.assertFalse(proves(left, change(right, "body", predicate=TRUE)))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_explicit_rows_confirm_returned_values_and_aliased_comparisons(self):
        for nullable, null_safe in ((False, False), (True, False), (True, True)):
            for output in (True, False):
                a, b = pair(nullable=nullable, null_safe=null_safe, output=output)
                if not output:
                    b = copy_before_filter(b, swap=True)
                self.assertTrue(proves(a, b))
                problem = verify.build_transformation_pair_problem(
                    a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
                self.assertEqual(verify.solve(problem, SOLVER, 2, 5000).status, "VERIFIED_BOUNDED")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_duplicate_elimination_changes_a_returned_error_but_a_slice_can_hide_it(self):
        _, before = pair(output=True)
        # Return the key as well, so sorting never has to read the scalar.
        use = before.plan.nodes[-1]
        before = change(before, "use", columns=(*use.columns, Projection("p", col("p"))))
        before = replace(before, plan=replace(before.plan, output=("p", "answer")))
        after = deduplicate_lookup(before)

        def sort(s, cap):
            node = Sort("sorted", s.plan.root, (SortOrder("p", True, True),), cap, "undefined")
            return replace(s, unordered_result=False, plan=replace(s.plan, nodes=(*s.plan.nodes, node), root=node.id))

        def check(a, b, explicit):
            problem = verify.build_transformation_pair_problem(
                a, b, 2, 5000, observation_snapshot=a, explicit_rows=explicit)
            return verify.solve(problem, SOLVER, 2, 5000)

        for explicit in (True, False):
            for a, b in ((before, after), (sort(before, None), sort(after, None))):
                result = check(a, b, explicit)
                self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))
                first, second = result.witness["T"]
                self.assertEqual(first, second)
                self.assertIn(first["k"], {row["p"] for row in result.witness["P"]})
            limited = check(sort(before, ONE), sort(after, ONE), explicit)
            self.assertEqual((limited.status, limited.witness_error_side), ("COUNTEREXAMPLE", "before"))
            self.assertTrue(limited.witness["P"])
            self.assertEqual(min(row["p"] for row in limited.witness["P"]), limited.witness["T"][0]["k"])
            dead = [replace(s, plan=replace(s.plan, output=("p",))) for s in (before, after)]
            self.assertEqual(check(*dead, explicit).status, "UNKNOWN")
            self.assertEqual(check(*(sort(s, ONE) for s in dead), explicit).status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_returned_page_can_skip_a_failing_lookup(self):
        _, lookup = pair(output=True, domain=False)
        use = lookup.plan.nodes[-1]
        lookup = change(lookup, "use", columns=(*use.columns, Projection("p", col("p"))))
        lookup = replace(lookup, plan=replace(lookup.plan, output=("p", "answer")))
        for explicit in (True, False):
            for probes, skip, count, status in (
                    ((2,), 0, 0, "UNKNOWN"), ((2,), 1, 1, "UNKNOWN"),
                    ((1, 2), 0, 1, "UNKNOWN"), ((2, 2), 1, 1, "COUNTEREXAMPLE"),
                    ((1, 2), 1, 1, "COUNTEREXAMPLE"), ((2, 3), 0, 1, "COUNTEREXAMPLE"),
                    ((1, 2), 0, 2, "COUNTEREXAMPLE")):
                # The unmatched key 1 gives a padded row. Both matched
                # rows have NULL payloads, so MIN alone hides the change.
                rows = {"P": [dict(p=p, z=0) for p in probes], "T": [dict(k=2, v=None)] * 2}
                def sliced(s):
                    return change(sorted_prefix(s, top=False, count=replace(ONE, value=count)),
                                  "take", offset=ONE if skip else None)
                a, b = sliced(lookup), sliced(deduplicate_lookup(lookup))
                problem = verify.build_transformation_pair_problem(
                    a, b, 2, 5000, observation_snapshot=a, explicit_rows=explicit)
                result = verify.replay_input(problem, SOLVER, rows, timeout_ms=5000)
                self.assertEqual(result.status, status, (probes, skip, count, explicit))
                if status == "COUNTEREXAMPLE":
                    self.assertEqual(result.witness_error_side, "before")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_page_demand_matches_every_permutation_of_three_probes(self):
        # Compare with an independent reference on the base table slots.
        # Keyed grouping, join padding and absent rows are all symbolic.
        for ordered, (skip, count) in product((False, True), ((0, 1), (0, 2), (1, 1), (1, 2), (2, 1))):
            _, lookup = pair(output=True, domain=False)
            if ordered:
                root = lookup.plan.nodes[-1]
                lookup = change(lookup, "use", columns=(*root.columns, Projection("sort_key", col("z"))))
                lookup = replace(lookup, plan=replace(lookup.plan, output=("sort_key", "answer")))
            script = smt.Script(10000)
            db = Database(lookup, 3, script, logical_key_compaction=True)
            guards = []
            page = change(sorted_prefix(lookup, top=False, count=replace(ONE, value=count)),
                          "take", offset=replace(ONE, value=skip))
            result = Evaluation(db, Encoder(script), guards).boundary(
                ValidatedPlan(lookup), "after", model_scalar_demand=True, complete_output=False, page_source=page)
            outcome, = result.outcomes
            exclusion, = guards
            self.assertEqual(exclusion.scalar_guard, ScalarGuard("after", "checked", GuardKind.UNREAD_PAGE))
            probes = db.witness["P"]
            failures = [[] for _ in probes]
            produced = []
            for a, b in combinations(db.witness["T"], 2):
                key = a.cells["k"].value
                duplicate = smt.and_(a.present, b.present, smt.eq(key, b.cells["k"].value))
                produced.append(duplicate)
                for bad, p in zip(failures, probes):
                    bad.append(smt.and_(duplicate, smt.eq(key, p.cells["p"].value)))
            orders = []
            for order in permutations(range(len(probes))):
                rank, read = smt.ZERO, []
                # Sorting on the checked value cannot locate a failed
                # lookup. For an independent key reject only inversions.
                if ordered:
                    for i, j in combinations(order, 2):
                        read.append(smt.and_(probes[i].present, probes[j].present,
                                             smt.lt(probes[j].cells["z"].value, probes[i].cells["z"].value)))
                for i in order:
                    selected = smt.and_(probes[i].present, smt.not_(smt.lt(rank, smt.int_value(skip))),
                                        smt.lt(rank, smt.int_value(skip + count)))
                    read.append(smt.and_(selected, smt.or_(*failures[i])))
                    rank = smt.add(rank, smt.ite(probes[i].present, smt.ONE, smt.ZERO))
                orders.append(smt.or_(*read))
            forced = smt.and_(*orders)
            uncertain = smt.and_(smt.or_(*produced), smt.not_(forced))
            script.assert_obligation(smt.or_(smt.not_(smt.eq(outcome.error, forced)),
                                             smt.not_(smt.eq(exclusion.predicate, uncertain))))
            answer = subprocess.run([SOLVER, "-in"], input=script.render(), text=True,
                                    capture_output=True, timeout=15, check=True)
            self.assertEqual(answer.stdout.strip(), "unsat", (ordered, skip, count, answer.stderr))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_returned_copy_next_to_a_conditional_read(self):
        _, before = pair(output=True)
        # Only the copy needs s. The other output mentions it in a dead arm.
        use = before.plan.nodes[-1]
        other = Projection("other", Expr("if", (TRUE, col("p"), col("s")), result_type="Int64", nullable=True))
        before = change(before, "use", columns=(*use.columns, other))
        after = deduplicate_lookup(before)
        for explicit in (True, False):
            for output, expected in ((("answer", "other"), "COUNTEREXAMPLE"), (("other",), "UNKNOWN")):
                left, right = (replace(s, plan=replace(s.plan, output=output)) for s in (before, after))
                problem = verify.build_transformation_pair_problem(
                    left, right, 2, 5000, observation_snapshot=left, explicit_rows=explicit)
                result = verify.solve(problem, SOLVER, 2, 5000)
                self.assertEqual(result.status, expected)
                if expected == "COUNTEREXAMPLE":
                    self.assertEqual(result.witness_error_side, "before")

    def test_null_rejection_must_be_proved(self):
        left, right = pair(nullable=True, null_safe=True)
        self.assertFalse(proves(left, change(right, "attach", keys=(JoinKey("p", "arg"),))))
        gate = Expr("exists", (col("p"),))
        self.assertTrue(proves(*pair(nullable=True, gate=gate)))
        self.assertFalse(proves(*pair(nullable=True, gate=gate, null_safe=True)))

    def test_presence_filter_can_stay_beside_the_scalar_or_move_to_the_probe(self):
        present = Expr("exists", (col("p"),))
        gate = Expr("not", (Expr("not", (present,)),))
        for safe in (False, True):
            before, pushed = pair(nullable=True, null_safe=safe, gate=gate)
            _, checked = pair(nullable=True, null_safe=safe)
            inline = change(checked, "use", predicate=before.plan.node_map()["use"].predicate)
            # Only ordinary equality rules out a failing group on NULL.
            for other in (inline, pushed):
                self.assertEqual(proves(before, other), not safe)
                self.assertEqual(proves(other, before), not safe)

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_checked_scalar_reads_through_negation_literals_and_presence_tests(self):
        zero = Expr("literal", result_type="Int64", value=0, nullable=False)
        ne = Expr("not", (Expr("eq", (col("z"), col("s"))),))
        present = Expr("exists", (col("s"),))
        same = Expr("eq", (col("p"), col("s")), null_safe=True)
        rows = {"P": [dict(p=None, z=1)], "T": [dict(k=None, v=None)] * 2}
        swap = {"z": "s", "s": "z", "p": "p"}
        aliases = Project("aliases", "attach", tuple(Projection(dst, col(src)) for src, dst in swap.items()), False)

        def rename(e):
            return col(swap[e.column]) if e.kind == "column" else replace(e, args=tuple(map(rename, e.args)))

        for test in (ne, Expr("gt", (col("s"), zero)), Expr("not", (Expr("eq", (zero, col("s"))),)),
                     present, Expr("not", (present,)), same, Expr("not", (same,))):
            left, right = (change(s, "use", predicate=test) for s in pair(nullable=True, null_safe=True))
            changed = deduplicate_lookup(right)
            self.assertTrue(proves(left, right), test)
            self.assertFalse(proves(left, changed), test)
            for other, expected in ((right, "VERIFIED_BOUNDED"), (changed, "COUNTEREXAMPLE")):
                other = change(other, "use", input=aliases.id, predicate=rename(test))
                other = replace(other, plan=replace(other.plan, nodes=(*other.plan.nodes, aliases)))
                p = verify.build_transformation_pair_problem(
                    left, other, 2, 5000, observation_snapshot=left, explicit_rows=True)
                if expected == "COUNTEREXAMPLE":
                    result = verify.replay_input(p, SOLVER, rows, timeout_ms=5000)
                else:
                    result = verify.solve(p, SOLVER, 2, 5000)
                self.assertEqual(result.status, expected, test)
                if expected == "COUNTEREXAMPLE":
                    self.assertEqual(result.witness_error_side, "before")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_checked_scalar_reads_through_join_padding_are_not_mandatory(self):
        # A matched nonnullable MIN is always present. With a NULL probe,
        # these tests only need the join match flag, even for a duplicate key.
        _, checked = pair(nullable=True, null_safe=True)
        probe, lookup = checked.tables
        key, value = lookup.columns
        lookup = replace(lookup, columns=(key, replace(value, nullable=False)))
        count, minimum = checked.plan.node_map()["group"].aggregates
        checked = change(replace(checked, tables=(probe, lookup)), "group",
                         aggregates=(count, replace(minimum, output_nullable=False)))
        rows = {"P": [dict(p=None, z=1)], "T": [dict(k=None, v=0)] * 2}
        for test in (Expr("exists", (col("s"),)), Expr("eq", (col("p"), col("s")), null_safe=True)):
            left = change(checked, "use", predicate=test)
            right = deduplicate_lookup(left)
            p = verify.build_transformation_pair_problem(
                left, right, 2, 5000, observation_snapshot=left, explicit_rows=True)
            self.assertEqual(verify.replay_input(p, SOLVER, rows, timeout_ms=5000).status, "UNKNOWN", test)

    def test_nullable_operand_is_required_on_every_failing_key(self):
        test = Expr("gt", (col("p"), col("s")))
        left, right = (change(s, "use", predicate=test) for s in pair(nullable=True))
        # A nonempty lookup implies arg = k was true, hence p is present.
        # Swapping the two attachment policies makes no difference on those keys.
        for checked in (right, change(right, "attach", keys=(JoinKey("p", "arg"),))):
            self.assertTrue(proves(left, checked))
            self.assertTrue(proves(checked, left))
            self.assertFalse(proves(left, deduplicate_lookup(checked)))
        self.assertFalse(proves(left, change(right, "attach", keys=(JoinKey("z", "arg"),))))

    def test_presence_must_follow_the_domain_alias_not_the_payload(self):
        test = Expr("gt", (col("p"), col("s")))
        pair_with_nulls = [change(s, "use", predicate=test) for s in pair(nullable=True, null_safe=True)]
        eq = pair_with_nulls[0].plan.node_map()["body"].predicate
        present = Expr("exists", (col("arg"),))
        double_not = Expr("not", (Expr("not", (present,)),))
        for extra, expected in ((present, True), (double_not, True), (Expr("exists", (col("v"),)), False),
                                (Expr("not", (present,)), False), (Expr("or", (present, TRUE)), False)):
            body = Expr("and", (eq, extra))
            before, after = (change(s, "body", predicate=body) for s in pair_with_nulls)
            self.assertEqual(proves(before, after), expected, extra)
        self.assertFalse(proves(*pair_with_nulls))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_missing_operand_can_still_hide_a_null_safe_failure(self):
        test = Expr("gt", (col("p"), col("s")))
        for safe, expected in ((False, "VERIFIED_BOUNDED"), (True, "UNKNOWN")):
            a, b = (change(s, "use", predicate=test) for s in pair(nullable=True, null_safe=safe))
            p = verify.build_transformation_pair_problem(a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
            self.assertEqual(verify.solve(p, SOLVER, 2, 5000).status, expected)

    def test_returned_prefix_does_not_demand_every_output_value(self):
        left, right = pair(output=True)
        originals = tuple(sorted_prefix(s, top=True) for s in (left, right))
        self.assertFalse(keyed_scalar_equivalent(ValidatedPlan(left), ValidatedPlan(right), 2, originals))

    def test_returned_prefix_covering_every_probe_preserves_demand(self):
        from rbo_verifier.bounds import TableRowBounds

        bound = TableRowBounds(10**18, {"P": 2})

        def proof(a, b):
            return verify.build_transformation_pair_problem(
                a, b, bound, 5000, observation_snapshot=a, structural_only=True)

        before, after = pair(output=True)
        for size in (1, 2, 3):
            count = replace(ONE, value=size)
            a = sorted_prefix(before, top=True, count=count)
            b = sorted_prefix(after, top=False, count=count)
            if size == 1:
                self.assertIsNone(proof(a, b))
                continue
            for left, right in ((a, b), (b, a)):
                self.assertEqual(proof(left, right).proof_method, "logical_keyed_scalar_congruence")
            self.assertIsNone(proof(a, sorted_prefix(pair(output=True, domain=False)[1], top=True, count=count)))
            self.assertIsNone(proof(a, sorted_prefix(deduplicate_lookup(after), top=True, count=count)))
            self.assertIsNone(proof(a, change(b, "take", offset=ONE)))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_reduced_page_requires_the_producer_exclusion(self):
        from rbo_verifier.logical_proofs import LogicalComparison
        a, b = (sorted_prefix(s, top=True) for s in pair(output=True))
        for bound in (3, 10**18):
            comparison = LogicalComparison((ValidatedPlan(a), ValidatedPlan(b)), bound, True)
            reduction = comparison.guard_reduction()
            self.assertEqual(reduction.rows, 2)
            self.assertEqual(reduction.sites, {ScalarGuard("after", "checked")})
            p = verify.build_transformation_pair_problem(a, b, bound, 5000, observation_snapshot=a)
            self.assertEqual(p.solver_row_bound, 2)
            guard, = p.soundness_exclusions
            self.assertTrue(reduction.covers([guard]))
            self.assertFalse(reduction.covers([guard, guard]))
            matched = ScalarGuard("after", "checked", GuardKind.UNPROBED)
            self.assertFalse(reduction.covers([replace(guard, scalar_guard=matched)]))
            # Even a matched duplicate that would force a read with one
            # probe must stay excluded in a database shrunk for this proof.
            rows = {"P": [dict(p=1, z=0)], "T": [dict(k=1, v=0)] * 2}
            self.assertEqual(verify.replay_input(p, SOLVER, rows, timeout_ms=5000).status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_returned_page_rechecks_the_restriction_at_the_requested_bound(self):
        def run(a, b, *args):
            stream = io.StringIO()
            with (mock.patch("native_adapter.cli.load_for_verification", side_effect=[(a, "a"), (b, "b")]),
                  redirect_stdout(stream), redirect_stderr(stream)):
                main(["verify", "left", "right", "--observation", "left", "--solver", SOLVER, *args])
            return json.loads(stream.getvalue())

        for domain, offset in product((False, True), repeat=2):
            a, b = (sorted_prefix(s, top=False) for s in pair(domain=domain, output=True))
            if offset:
                a, b = (change(s, "take", offset=ONE) for s in (a, b))
            reports = run(a, b, "--row-bounds", "2", "3", str(10**18))["results"]
            for bound, report in zip((2, 3, 10**18), reports, strict=True):
                self.assertEqual((report["status"], report["row_bound"]), ("UNKNOWN", bound))
                self.assertNotIn("witness", report)
                proof = report["restricted_proofs"]["scalar_lookups"]
                self.assertEqual(proof["replay_bounds"], [f"--rows={bound}", "--max-key-rows=T:k=1"])
                self.assertEqual(run(a, b, *proof["replay_bounds"])["status"], "VERIFIED_BOUNDED")
            other = change(b, "take", count=replace(ONE, value=2))
            self.assertNotIn("restricted_proofs", run(a, other, "--rows", str(10**18)))

    def test_positive_top_reads_every_keyed_filter_input(self):
        def proof(a, b):
            return verify.build_transformation_pair_problem(
                a, b, 10**18, 5000, observation_snapshot=a, structural_only=True)

        for nullable, null_safe in ((False, False), (True, False), (True, True)):
            before, after = pair(nullable=nullable, null_safe=null_safe)
            for top in (False, True):
                a = sorted_prefix(before, top=top)
                b = sorted_prefix(after, top=not top)
                for left, right in ((a, b), (b, a)):
                    result = proof(left, right)
                    self.assertIsNotNone(result)
                    self.assertEqual(result.proof_method, "logical_keyed_scalar_congruence")
                    self.assertEqual(result.observation_kind, "sequence")
                self.assertIsNone(proof(a, sorted_prefix(deduplicate_lookup(after), top=top)))
        for options in ({"domain": False}, {"output": True}):
            self.assertIsNone(proof(*(sorted_prefix(s, top=True) for s in pair(**options))))
        self.assertIsNone(proof(*(sorted_prefix(s, top=True, count=replace(ONE, value=0)) for s in pair())))

    def test_strict_demand_needs_a_blocking_sort_and_nonnull_comparison(self):
        a, b = pair()
        for left, right in ((a, b), (b, a)):
            ordered = sorted_prefix(left, top=False)
            take = replace(ordered.plan.nodes[-1], input=left.plan.root)
            streaming = replace(left, plan=replace(left.plan, nodes=(*left.plan.nodes, take), root=take.id))
            capped = change(ordered, "sorted", limit=ONE)
            for original in (streaming, change(capped, "take", offset=ONE),
                             change(ordered, "take", offset=replace(ONE, value=2**64 - 1)),
                             change(ordered, "take", ensure_at_most_one=True)):
                self.assertFalse(keyed_scalar_equivalent(
                    ValidatedPlan(left), ValidatedPlan(right), 2, (original, sorted_prefix(right, top=True))))
        table, lookup = a.tables
        nullable = replace(table, columns=(table.columns[0], replace(table.columns[1], nullable=True)))
        a, b = (replace(s, tables=(nullable, lookup)) for s in (a, b))
        originals = tuple(sorted_prefix(s, top=True) for s in (a, b))
        self.assertFalse(keyed_scalar_equivalent(ValidatedPlan(a), ValidatedPlan(b), 2, originals))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_filter_must_check_a_key_outside_the_returned_prefix(self):
        # Key 1 is the first result either way. Only key 2 has a bad scalar.
        rows = {"P": [dict(p=1, z=1), dict(p=2, z=1)],
                "T": [dict(k=1, v=0), dict(k=2, v=0), dict(k=2, v=0)]}
        _, lookup = pair()
        for top in (False, True):
            left, right = (sorted_prefix(s, top=top) for s in (lookup, deduplicate_lookup(lookup)))
            problem = verify.build_transformation_pair_problem(
                left, right, 3, 5000, observation_snapshot=left, explicit_rows=True)
            result = verify.replay_input(problem, SOLVER, rows, timeout_ms=5000)
            self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_skip_after_full_sort_requires_the_filter_even_on_an_empty_page(self):
        def page(s):
            return change(sorted_prefix(s, top=False), "take", offset=ONE)

        def prove(a, b):
            return verify.build_transformation_pair_problem(
                a, b, 10**18, 5000, observation_snapshot=a, structural_only=True)

        def explicit(a, b, rows=None):
            p = verify.build_transformation_pair_problem(a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
            if rows is not None:
                return verify.replay_input(p, SOLVER, rows, timeout_ms=5000)
            return verify.solve(p, SOLVER, 2, 5000)

        before, lookup = pair()
        a, b = page(before), page(lookup)
        self.assertEqual(prove(a, b).proof_method, "logical_keyed_scalar_congruence")
        self.assertEqual(explicit(a, b).status, "VERIFIED_BOUNDED")
        capped = change(b, "sorted", limit=replace(ONE, value=2))
        self.assertEqual(prove(a, capped).proof_method, "logical_keyed_scalar_congruence")
        self.assertEqual(explicit(a, capped).status, "VERIFIED_BOUNDED")
        self.assertIsNone(prove(a, change(b, "sorted", limit=ONE)))
        self.assertIsNone(prove(a, change(b, "take", offset=None)))
        self.assertIsNone(prove(a, page(pair(domain=False)[1])))
        rows = {"P": [dict(p=1, z=1)], "T": [dict(k=1, v=0), dict(k=1, v=0)]}
        changed = page(deduplicate_lookup(lookup))
        self.assertIsNone(prove(b, changed))
        result = explicit(b, changed, rows)
        self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))

        # A projected scalar on the single skipped row may be left unread.
        _, returned = pair(output=True)
        output = (Projection("p", col("p")), *returned.plan.nodes[-1].columns)
        returned = change(returned, "use", columns=output)
        returned = replace(returned, plan=replace(returned.plan, output=("p", "answer")))
        left, right = page(returned), page(deduplicate_lookup(returned))
        self.assertIsNone(prove(left, right))
        self.assertEqual(explicit(left, right, rows).status, "UNKNOWN")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_guard_diagnostic_requires_the_same_page(self):
        bound = 10**18
        a, b = (change(sorted_prefix(s, top=False), "take", offset=ONE) for s in pair(domain=False))
        probe = guard_probe.prepare(a, b, a, bound, 5000)
        self.assertIsNotNone(probe)
        report = guard_probe.check(probe, SOLVER, bound, 5000)
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertEqual(report["guard_example"]["failed_guards"],
                         [{"side": "after", "node": "checked", "condition": "unprobed_group"}])
        # Both intervals end at two. Their first positions differ.
        changed = change(b, "take", offset=None, count=replace(ONE, value=2))
        self.assertIsNone(guard_probe.prepare(a, changed, a, bound, 5000))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_explicit_keyed_filter_errors_below_top(self):
        def check(a, b):
            problem = verify.build_transformation_pair_problem(a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
            return verify.solve(problem, SOLVER, 2, 5000)

        for top in (False, True):
            before, after = pair()
            a, b = (sorted_prefix(s, top=top) for s in (before, after))
            self.assertEqual(check(a, b).status, "VERIFIED_BOUNDED")
            changed = sorted_prefix(deduplicate_lookup(after), top=top)
            result = check(b, changed)
            self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))
            self.assertEqual(len(result.witness["T"]), 2)
            without_domain = sorted_prefix(pair(domain=False)[1], top=top)
            self.assertEqual(check(a, without_domain).status, "UNKNOWN")
            zero = replace(ONE, value=0)
            self.assertEqual(check(*(sorted_prefix(s, top=top, count=zero) for s in (before, after))).status, "UNKNOWN")

    def test_independent_gate_requires_matching_key_and_threshold(self):
        three = Expr("literal", result_type="Int64", nullable=False, value=3)
        gate = Expr("lt", (col("p"), three))

        def restrict(plan, value):
            pred = plan.plan.node_map()["body"].predicate
            fallback = Expr("if_present", (col("k"), Expr("bound", depth=0), three), result_type="Int64", nullable=False)
            check = Expr("lt", (fallback, replace(three, value=value)))
            return change(plan, "body", predicate=Expr("and", (pred, check)))

        left, right = pair(gate=gate, nullable=True)
        self.assertTrue(proves(restrict(left, 3), restrict(right, 3)))
        self.assertFalse(proves(restrict(left, 4), restrict(right, 4)))

    def test_unrelated_groups_require_explicit_timing(self):
        for output in (True, False):
            left, right = pair(domain=False, output=output)
            self.assertFalse(proves(left, right))
            self.assertFalse(proves(left, right, timing="producer"))
            report = verify_timing(left, right, left, 10**18, None, 5000, 5000, "consumer")
            self.assertEqual(report["status"], "VERIFIED_BOUNDED_CONDITIONAL")
            self.assertEqual(report["proof_method"], "keyed_scalar_demand_congruence")

    def test_moving_a_lookup_filter_requires_a_private_strict_keyed_match(self):
        from rbo_verifier.logical_scalar import filtered_lookup

        _, lookup = filtered_pair(domain=False)
        checked = lookup.plan.node_map()["checked"]
        schemas = ValidatedPlan(lookup).schemas
        self.assertIsNotNone(filtered_lookup(lookup, checked, "s", schemas))
        missing = Expr("not", (Expr("exists", (col("s"),)),))
        either = Expr("or", (missing, lookup.plan.node_map()["use"].predicate))
        null_safe = Expr("eq", (col("s"), col("s")), null_safe=True)
        for altered in (
            change(lookup, "use", predicate=either),
            change(lookup, "use", predicate=null_safe),
            change(lookup, "use", predicate=Expr("not", (null_safe,))),
            change(lookup, "use", predicate=Expr("not", (either,))),
            change(lookup, "attach", predicate=Expr("exists", (col("s"),))),
            change(lookup, "attach", keys=(JoinKey("p", "s", False),)),
            replace(lookup, plan=replace(lookup.plan, output=("p", "s"))),
            replace(lookup, unordered_result=False),
        ):
            self.assertIsNone(filtered_lookup(altered, checked, "s", schemas))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_strict_negation_and_value_key_both_check_before_rejecting_the_minimum(self):
        test = Expr("not", (Expr("eq", (col("s"), replace(ONE, result_type="Int64", value=0))),))
        negated = tuple(change(q, "use", predicate=test) for q in filtered_pair(domain=False))
        for a, b in (negated, value_key_pair()):
            for left, right in ((a, b), (b, a)):
                problem = verify.build_transformation_pair_problem(left, right, 10**18, 5000, observation_snapshot=a)
                self.assertEqual(problem.solver_row_bound, 2)
                self.assertEqual(verify.solve(problem, SOLVER, 10**18, 5000).status, "UNKNOWN")
                report = verify_timing(left, right, a, 10**18, None, 5000, 5000, "consumer")
                self.assertEqual(report["status"], "VERIFIED_BOUNDED_CONDITIONAL")
                self.assertEqual(report["proof_method"], "keyed_scalar_demand_congruence")
            # Both comparisons reject MIN(0, 0). The duplicate must
            # still raise for a probe of this group.
            problem = verify.build_transformation_pair_problem(
                b, deduplicate_lookup(b), 2, 5000, observation_snapshot=a, explicit_rows=True)
            rows = {"P": [dict(p=1, z=1)], "T": [dict(k=1, v=0)] * 2}
            result = verify.replay_input(problem, SOLVER, rows, timeout_ms=5000)
            self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_value_key_demand_needs_a_possible_equality_match(self):
        a, b = value_key_pair(payload="Decimal(12,2)", nullable=True)
        for z, status in ((None, "UNKNOWN"), (decimal.NAN, "UNKNOWN"), (42, "COUNTEREXAMPLE")):
            problem = verify.build_transformation_pair_problem(
                b, deduplicate_lookup(b), 2, 5000, observation_snapshot=a, explicit_rows=True)
            rows = {"P": [dict(p=1, z=z)], "T": [dict(k=1, v=0)] * 2}
            self.assertEqual(verify.replay_input(problem, SOLVER, rows, timeout_ms=5000).status, status)
        for dtype in ("Bool", "Date", "Utf8", "Decimal(12,2)"):
            a, b = value_key_pair(payload=dtype, nullable=True)
            probe = guard_probe.prepare(a, b, a, 10**18, 5000)
            self.assertIsNotNone(probe)
            self.assertEqual(guard_probe.check(probe, SOLVER, 10**18, 5000)["in_domain_proof_method"],
                             "logical_guarded_congruence")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_value_key_keeps_the_complete_parameter_match_and_sql_equality(self):
        a, b = value_key_pair(domain=True, nullable=True)
        match = b.plan.node_map()["attach"]
        value, key = match.keys
        for keys in ((value,), (value, value, key), (replace(value, equal_nulls=True), key)):
            altered = change(b, "attach", keys=keys)
            self.assertIsNone(unprobed_key_bound(ValidatedPlan(altered)))
        # A null-safe test can admit two NULLs and must never be treated
        # as an ordinary equality on this attachment.
        bad = change(b, "attach", keys=(replace(value, equal_nulls=True), key))
        self.assertIsNone(guard_probe.prepare(a, bad, a, 10**18, 5000))
        problem = verify.build_transformation_pair_problem(a, bad, 2, 5000, observation_snapshot=a, explicit_rows=True)
        rows = {"P": [dict(p=1, z=None)], "T": [dict(k=1, v=None)]}
        self.assertEqual(verify.replay_input(problem, SOLVER, rows, timeout_ms=5000).status, "COUNTEREXAMPLE")

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_duplicate_group_must_be_checked_before_filtering_the_minimum(self):
        for domain, expected in ((True, "VERIFIED_BOUNDED"), (False, "UNKNOWN")):
            a, b = filtered_pair(domain=domain)
            for left, right in ((a, b), (b, a)):
                problem = verify.build_transformation_pair_problem(left, right, 10**18, 5000, observation_snapshot=a)
                self.assertEqual(problem.solver_row_bound, 2)
                self.assertEqual(verify.solve(problem, SOLVER, 10**18, 5000).status, expected)

            # MIN(0, 0) fails BETWEEN. Silently deduplicating the lookup
            # changes the mandatory error into a successful empty result.
            problem = verify.build_transformation_pair_problem(
                b, deduplicate_lookup(b), 2, 5000, observation_snapshot=a, explicit_rows=True)
            rows = {"P": [dict(p=1, z=0)], "T": [dict(k=1, v=0)] * 2}
            result = verify.replay_input(problem, SOLVER, rows, timeout_ms=5000)
            self.assertEqual((result.status, result.witness_error_side), ("COUNTEREXAMPLE", "before"))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_masked_filter_only_proves_the_domain_without_producer_failures(self):
        bound = 10**18
        direct = Expr("gt", (col("z"), col("s")))
        masked = Expr("if", (TRUE, TRUE, direct), result_type="Bool", nullable=True)
        before, after = (change(s, "use", predicate=masked) for s in pair())
        for a, b, side in ((before, after, "after"), (after, before, "before")):
            self.assertFalse(proves(a, b))
            self.assertFalse(proves(a, b, timing="consumer"))
            probe = guard_probe.prepare(a, b, before, bound, 5000)
            self.assertIsNotNone(probe)
            report = guard_probe.check(probe, SOLVER, bound, 5000)
            self.assertEqual(report["status"], "UNKNOWN")
            self.assertEqual(report["in_domain_proof_method"], "logical_guarded_congruence")
            self.assertEqual(report["guard_example"]["failed_guards"],
                             [{"side": side, "node": "checked", "condition": "producer_count"}])
            rows = report["guard_example"]["witness"]
            self.assertEqual(len(rows["T"]), 2)
            self.assertTrue(any(all(t["k"] == p["p"] for t in rows["T"]) for p in rows["P"]))
        # Neither the complete predicate nor the attached counts may be lost.
        wrong = change(after, "use", predicate=replace(masked, args=(TRUE, replace(TRUE, value=False), direct)))
        self.assertIsNone(guard_probe.prepare(before, wrong, before, bound, 5000))
        self.assertIsNone(guard_probe.prepare(before, deduplicate_lookup(after), before, bound, 5000))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_removed_domain_still_checks_the_unprobed_failure(self):
        bound = 10**18
        _, before = pair()
        _, after = pair(domain=False)
        probe = guard_probe.prepare(before, after, before, bound, 5000)
        self.assertIsNotNone(probe)
        for branch in probe.problem.soundness_exclusions:
            self.assertEqual(branch.scalar_guard.kind, GuardKind.UNPROBED)
            self.assertEqual(branch.scalar_guard.node, "checked")
        report = guard_probe.check(probe, SOLVER, bound, 5000)
        self.assertEqual(report["status"], "UNKNOWN")
        self.assertNotIn("proof_method", report)
        self.assertEqual(report["in_domain_proof_method"], "logical_guarded_congruence")
        self.assertEqual(report["guard_example"]["failed_guards"],
                         [{"side": "after", "node": "checked", "condition": "unprobed_group"}])
        witness = report["guard_example"]["witness"]
        self.assertEqual(len(witness["T"]), 2)
        key, other = (r["k"] for r in witness["T"])
        self.assertEqual(key, other)
        self.assertEqual(witness["P"], [])
        self.assertIsNone(guard_probe.prepare(before, after, before, 2**64, 5000))

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_wider_probe_keeps_the_producer_and_unconsumed_failure_exclusion(self):
        gate = Expr("exists", (col("z"),))
        before, after = pair(domain=False, gate=gate)
        tables = before.tables
        p, z = tables[0].columns
        nullable = (replace(tables[0], columns=(p, replace(z, nullable=True))), tables[1])
        left, right = (replace(s, tables=nullable) for s in (before, after))
        probe = guard_probe.prepare(left, right, left, 10**18, 5000)
        self.assertIsNotNone(probe)
        branch, = probe.problem.soundness_exclusions
        self.assertEqual(branch.scalar_guard, ScalarGuard("after", "checked", GuardKind.UNPROBED))
        self.assertEqual(guard_probe.check(probe, SOLVER, 10**18, 5000)["status"], "UNKNOWN")

        # A missing failing key can only affect the wider comparison
        # when no kept failure is demanded. That case stays excluded.
        gate = Expr("lt", (col("z"), Expr("literal", result_type="Int64", nullable=False, value=3)))
        before, after = pair(domain=False, gate=gate)
        probe = guard_probe.prepare(before, after, before, 10**18, 5000)
        self.assertIsNotNone(probe)
        self.assertEqual(guard_probe.check(probe, SOLVER, 10**18, 5000)["status"], "UNKNOWN")
        changed = change(right, "attach", keys=(JoinKey("z", "k"),))
        self.assertIsNone(guard_probe.prepare(left, changed, left, 10**18, 5000))

        # Independently compare every admitted row outcome with no bag
        # proof. A difference is reachable only outside the admitted domain.
        for a, b in ((before, after), (left, right)):
            problem = verify.build_transformation_pair_problem(
                a, b, 2, 5000, observation_snapshot=a, explicit_rows=True)
            mismatch = problem.semantic_mismatch
            allowed = smt.not_(problem.soundness_exclusion.predicate)
            branches = (replace(mismatch, predicate=smt.and_(allowed, mismatch.predicate)), mismatch)
            answers = verify.query_diagnostic_obligations(problem, branches, SOLVER, 5000, include_inputs=False)
            self.assertEqual([a.status for a in answers], ["unsat", "sat"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_good_group_cannot_demand_an_unrelated_bad_group(self):
        left, right = pair(domain=False)
        problem, sites, flags, branches, _ = _search(ValidatedPlan(left), ValidatedPlan(right), 3, 5000)
        self.assertEqual(set(sites["after"]), {"checked"})
        problem.script.assert_global(flags["after", "checked", "demanded"])
        query, = verify.query_diagnostic_obligations(
            problem, [branches[-1]], SOLVER, 5000, include_inputs=True, extra_values=tuple(flags.values()))
        self.assertEqual(query.status, "sat")
        values = {k: verify.term_value(v, query.values) for k, v in flags.items()}
        self.assertTrue(values["after", "checked", "failed"])
        self.assertFalse(values["after", "checked", "matched_failure"])
        self.assertTrue(values["after", "producer"])
        self.assertFalse(values["after", "consumer"])
        self.assertFalse(values["before", "consumer"])

    @unittest.skipUnless(SOLVER, "requires RBO_Z3")
    def test_failing_group_must_be_matched_at_comparison(self):
        left, right = pair(domain=False)
        right = change(right, "attach", keys=(JoinKey("z", "k"),))
        report = verify_timing(left, right, left, 2, SOLVER, 5000, 5000, "consumer")
        self.assertEqual(report["status"], "COUNTEREXAMPLE_CONDITIONAL")
        self.assertIn(report["witness_error_side"], ("before", "after"))
        self.assertEqual(report["guards"][0]["failing_group_consumed"], report["witness_error_side"] == "after")
