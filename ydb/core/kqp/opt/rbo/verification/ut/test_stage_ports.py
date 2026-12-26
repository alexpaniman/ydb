"""Passive stage ports preserve one producer, including its local choices."""
import copy
import unittest
from dataclasses import replace

from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import SnapshotError, parse_snapshot
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_congruence import proves_endpoint
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import build_problem, query_solver
if __package__:
    from .test_verify import SOLVER
else:
    from test_verify import SOLVER


def _column(name):
    return {"kind": "column", "column": name}


def _stage(name, nodes, inputs, outputs, storage=None):
    return {"id": name, "nodes": nodes, "inputs": inputs, "source_storage": storage,
            "outputs": [{"index": index, "node": node} for index, node in enumerate(outputs)]}


def _snapshot(*, staged=False, storage="row", shared_limit=False, wrong_hash=False):
    nodes = [{"id": "scan", "op": "scan", "table": "T", "columns": [
        {"source": name, "output": name} for name in ("k", "x")]}]
    producer = "scan"
    if shared_limit:
        nodes.append({"id": "limit", "op": "limit", "input": producer,
                      "count": {"kind": "literal", "type": "Uint64", "value": 1}, "offset": None, "phase": "undefined"})
        producer = "limit"
    nodes += [{"id": port, "op": "project", "input": producer, "ordered": True,
               "columns": [{"output": prefix + name, "expression": _column(name)} for name in ("k", "x")]}
              for port, prefix in (("p0", "l."), ("p1", "r."))]
    nodes.append({"id": "join", "op": "join", "kind": "inner", "left": "p0", "right": "p1",
                  "keys": [{"left": "l.k", "right": "r.k"}], "predicate": {"kind": "literal", "type": "Bool", "value": True}})
    graph = None
    if staged:
        stages = [_stage("source", ["scan"], [], ["scan"], storage)] if shared_limit else []
        stages += [_stage("ports", (["limit"] if shared_limit else ["scan"]) + ["p0", "p1"],
                          ["scan"] if shared_limit else [], ["p0", "p1"], None if shared_limit else storage),
                   _stage("root", ["join"], ["p0", "p1"], ["join"])]
        edges = [{"id": "source", "producer": "source", "consumer": "ports", "occurrence": 0,
                  "producer_output": 0, "consumer_input": 0, "kind": "union_all", "parallel": False}] if shared_limit else []
        for index, name in enumerate(("l.k", "r.x" if wrong_hash else "r.k")):
            connection = ({"kind": "union_all", "parallel": False} if shared_limit else
                          {"kind": "hash_shuffle", "keys": [name], "hash_function": "HashV2", "use_spilling": True})
            edges.append({"id": f"port{index}", "producer": "ports", "consumer": "root", "occurrence": index,
                          "producer_output": index, "consumer_input": index, **connection})
        graph = {"root_stage": "root", "stages": stages, "edges": edges, "assumptions": []}
    return {"format": "ydb-rbo-semantic-snapshot", "version": 1,
            "schema": {"tables": [{"name": "T", "columns": [
                {"name": name, "type": "Int32", "nullable": False} for name in ("k", "x")], "unique_keys": []}]},
            "plan": {"nodes": nodes, "root": "join", "output": ["l.k", "l.x", "r.x"], "subplans": []},
            "stage_graph": graph}


class StagePortValidationTest(unittest.TestCase):
    def test_typed_graph_cannot_bypass_storage_hash_and_port_checks(self):
        logical = parse_snapshot(_snapshot())
        staged = parse_snapshot(_snapshot(staged=True))
        graph = staged.stage_graph
        ports, root = graph.stages
        edge, other = graph.edges
        cases = (
            (replace(graph, stages=(replace(ports, source_storage="future"), root)), "source_storage"),
            (replace(graph, native_block_joins=frozenset({"scan"})), "join IDs"),
            (replace(graph, native_block_joins={"join"}), "frozen set"),
            (replace(graph, stages=(ports, replace(root, outputs=(replace(root.outputs[0], index=False),)))), "index"),
        )
        for changed, error in cases:
            with self.subTest(error=error), self.assertRaisesRegex(SnapshotError, error):
                build_problem(logical, replace(staged, stage_graph=changed), 2)

        for changes, error in (
            ({"hash_function": "future"}, "unsupported hash"),
            ({"keys": ()}, "must not be empty"),
            ({"use_spilling": "1"}, "expected a Boolean"),
            ({"kind": "future"}, "unsupported connection"),
            ({"kind": "map"}, "cannot carry hash settings"),
            ({"parallel": True}, "parallel union"),
            ({"consumer_input": -1}, "non-negative integer"),
            ({"producer_output": False}, "non-negative integer"),
            ({"occurrence": 0.0}, "non-negative integer"),
        ):
            changed = replace(graph, edges=(replace(edge, **changes), other))
            with self.subTest(changes=changes), self.assertRaisesRegex(SnapshotError, error):
                build_problem(logical, replace(staged, stage_graph=changed), 2)

    def test_connection_settings_are_required_on_both_input_paths(self):
        staged = parse_snapshot(_snapshot(staged=True, shared_limit=True))
        graph = staged.stage_graph
        edge, *other = graph.edges
        for changes, error in (
            ({"parallel": 1}, "expected a Boolean"),
            ({"kind": "merge", "parallel": None}, "nonempty order"),
        ):
            changed = replace(graph, edges=(replace(edge, **changes), *other))
            with self.subTest(changes=changes), self.assertRaisesRegex(SnapshotError, error):
                ValidatedPlan(replace(staged, stage_graph=changed))
        raw = _snapshot(staged=True)
        raw["stage_graph"]["edges"][0]["hash_function"] = "future"
        with self.assertRaisesRegex(SnapshotError, "unsupported hash"):
            parse_snapshot(raw)

    def test_row_column_and_compute_stages_accept_complete_passive_ports(self):
        for storage, limited in (("row", False), ("column", False), ("row", True)):
            with self.subTest(storage=storage, limited=limited):
                parse_snapshot(_snapshot(staged=True, storage=storage, shared_limit=limited))

    def test_ports_reject_branch_work_and_incomplete_column_correspondences(self):
        changes = ({"ordered": False}, {"columns": [
            {"output": "r.k", "expression": _column("k")},
            {"output": "r.x", "expression": _column("k")}]}, {"columns": [
                {"output": "r.k", "expression": _column("k")},
                {"output": "r.x", "expression": {"kind": "literal", "type": "Int32", "value": 0}}]})
        for change in changes:
            with self.subTest(change=change):
                raw = _snapshot(staged=True)
                raw["plan"]["nodes"][2].update(change)
                with self.assertRaisesRegex(SnapshotError, "local output sink or passive ports"):
                    parse_snapshot(raw)

    def test_ports_must_share_one_local_input(self):
        raw = _snapshot(staged=True)
        other = copy.deepcopy(raw["plan"]["nodes"][0])
        other["id"] = "other_scan"
        raw["plan"]["nodes"].insert(1, other)
        raw["plan"]["nodes"][3]["input"] = "other_scan"
        raw["stage_graph"]["stages"][0]["nodes"].insert(1, "other_scan")
        with self.assertRaisesRegex(SnapshotError, "local output sink or passive ports"):
            parse_snapshot(raw)

    def test_every_port_must_be_exported_once_and_wired_to_its_actual_input(self):
        for mutation in ("duplicate", "missing", "swapped"):
            with self.subTest(mutation=mutation):
                raw = _snapshot(staged=True)
                outputs = raw["stage_graph"]["stages"][0]["outputs"]
                if mutation == "duplicate":
                    outputs[1]["node"] = "p0"
                elif mutation == "missing":
                    outputs.pop()
                else:
                    raw["stage_graph"]["edges"][0]["producer_output"] = 1
                with self.assertRaises(SnapshotError):
                    parse_snapshot(raw)


@unittest.skipUnless(SOLVER, "requires the pinned solver")
class StagePortProofTest(unittest.TestCase):
    def test_large_proof_requires_compatible_routing_and_a_deterministic_shared_input(self):
        for limited, wrong, expected in ((False, False, True), (False, True, False), (True, False, False)):
            before = ValidatedPlan(parse_snapshot(_snapshot(shared_limit=limited)))
            after = ValidatedPlan(parse_snapshot(_snapshot(staged=True, shared_limit=limited, wrong_hash=wrong)))
            self.assertEqual(proves_endpoint(before, after, 10**12), expected)

    @unittest.skipUnless(SOLVER, "requires Z3")
    def test_private_filter_on_a_replicate_port_stays_on_its_branch(self):
        def snapshot(staged, *, operation="gt", wrong_hash=False):
            raw = _snapshot(staged=staged, storage="column", wrong_hash=wrong_hash)
            nodes = raw["plan"]["nodes"]
            predicate = {"kind": operation, "left": _column("r.x"), "right": _column("r.k")}
            nodes.insert(-1, {"id": "keep", "op": "filter", "input": "p1", "predicate": predicate})
            nodes[-1]["right"] = "keep"
            if staged:
                source, root = raw["stage_graph"]["stages"]
                source["nodes"].append("keep")
                source["outputs"][1]["node"] = "keep"
                root["inputs"][1] = "keep"
            return parse_snapshot(raw)

        before = snapshot(False)
        for kwargs, expected in (({}, True), ({"operation": "gte"}, False), ({"wrong_hash": True}, False)):
            with self.subTest(kwargs=kwargs):
                after = snapshot(True, **kwargs)
                self.assertEqual(proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**18), expected)
                problem = build_problem(before, after, 2)
                self.assertEqual(query_solver(problem, SOLVER, timeout_ms=5000).status, "unsat" if expected else "sat")

    def test_self_join_permutation_through_one_shared_scan(self):
        raw = _snapshot()
        join = raw["plan"]["nodes"][-1]
        join.update(left="p1", right="p0", keys=[{"left": "r.k", "right": "l.k"}])
        before = ValidatedPlan(parse_snapshot(raw))
        after = _snapshot(staged=True)
        self.assertTrue(proves_endpoint(before, ValidatedPlan(parse_snapshot(after)), 10**12))
        after["plan"]["output"][-1] = "r.k"
        self.assertFalse(proves_endpoint(before, ValidatedPlan(parse_snapshot(after)), 10**12))

    def test_partial_aggregate_on_one_port_keeps_its_function_and_its_sibling(self):
        def endpoint(staged, function):
            raw = _snapshot(staged=staged, storage="column")
            nodes = raw["plan"]["nodes"]

            def group(name, source, phase, argument, output):
                trait = {"function": function, "input": argument, "output": output, "type": "Int32",
                         "nullable": False, "distinct": False, "unwrap": False}
                return {"id": name, "op": "aggregate", "input": source, "keys": ["l.k"], "phase": phase,
                        "distinct_all": False, "aggregates": [trait]}

            nodes[-1]["left"] = "group"
            if staged:
                nodes[-1:-1] = [group("partial", "p0", "intermediate", "l.x", "p"),
                                group("group", "partial", "final", "p", "l.x")]
                graph = raw["stage_graph"]
                ports, root = graph["stages"]
                ports["nodes"].append("partial")
                ports["outputs"][0]["node"] = "partial"
                graph["stages"].insert(1, _stage("grouped", ["group"], ["partial"], ["group"]))
                root["inputs"][0] = "group"
                routes = (("partial", "ports", "grouped", 0, 0), ("group", "grouped", "root", 0, 0),
                          ("rows", "ports", "root", 1, 1))
                graph["edges"] = [
                    {"id": name, "producer": src, "consumer": dst, "occurrence": 0, "producer_output": port,
                     "consumer_input": slot, "kind": "union_all", "parallel": False}
                    for name, src, dst, port, slot in routes]
            else:
                nodes.insert(-1, group("group", "p0", "undefined", "l.x", "l.x"))
            return parse_snapshot(raw)

        before = endpoint(False, "min")
        for function, expected in (("min", True), ("max", False)):
            after = endpoint(True, function)
            self.assertEqual(proves_endpoint(ValidatedPlan(before), ValidatedPlan(after), 10**12), expected)
            reference = build_problem(before, after, 2)
            self.assertEqual(query_solver(reference, SOLVER, timeout_ms=10_000).status, "unsat" if expected else "sat")

    def test_hash_ports_prove_and_a_wrong_key_is_a_counterexample(self):
        for storage in ("row", "column"):
            for wrong in (False, True):
                with self.subTest(storage=storage, wrong=wrong):
                    problem = build_problem(parse_snapshot(_snapshot()),
                                            parse_snapshot(_snapshot(staged=True, storage=storage, wrong_hash=wrong)), 2)
                    self.assertEqual(query_solver(problem, SOLVER, timeout_ms=10_000).status, "sat" if wrong else "unsat")

    def test_one_shared_limit_choice_is_preserved_across_both_ports(self):
        problem = build_problem(parse_snapshot(_snapshot(shared_limit=True)),
                                parse_snapshot(_snapshot(staged=True, shared_limit=True)), 2)
        self.assertEqual(query_solver(problem, SOLVER, timeout_ms=10_000).status, "unsat")


if __name__ == "__main__":
    unittest.main()
