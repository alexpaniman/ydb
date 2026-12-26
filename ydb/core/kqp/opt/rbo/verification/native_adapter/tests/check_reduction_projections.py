"""Replay joint column proofs from one or more native logical corpus reports."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
import json
from pathlib import Path

from native_adapter.cli import load_for_verification
from rbo_verifier.conditional_proofs import logical_reduction_projection
from rbo_verifier.ir import Aggregate, Expr, Filter
from rbo_verifier.verify import build_transformation_pair_problem


def select(snapshot, indices):
    plan = snapshot.plan
    return replace(snapshot, plan=replace(plan, output=tuple(plan.output[i] for i in indices)))


def empty_inputs(snapshot):
    """Keep the original output contract but discard every numeric group's input."""
    nodes = []
    for node in snapshot.plan.nodes:
        # A final AVG must consume its partial states directly. Drop
        # ordinary rows at their producer, keeping the state wiring intact.
        if (isinstance(node, Aggregate) and node.phase != "final"
                and any(t.function in {"avg", "sum", "stddev_samp"} for t in node.aggregates)):
            gate = Filter(node.id + "_empty", node.input, Expr("literal", result_type="Bool", nullable=False, value=False))
            nodes.append(gate)
            node = replace(node, input=gate.id)
        nodes.append(node)
    return replace(snapshot, plan=replace(snapshot.plan, nodes=tuple(nodes)))


def check(case):
    path, whole, bound, expected = case

    def read(name):
        return load_for_verification(path / (name + ".json"), explicit_rows=True)[0]

    before, after = read("before"), read("after")
    observation = before if whole else read("observation")
    positions = expected["positions"]
    output = before.plan.output
    if not positions or expected["columns"] != [output[i] for i in positions]:
        raise AssertionError((path, bound, expected))

    def prove(left, right, visible):
        problem = build_transformation_pair_problem(
            select(left, visible), select(right, visible), bound, 5000,
            observation_snapshot=select(observation, visible), structural_only=True)
        return problem is not None and problem.proof_method is not None

    counts = Counter(reports=1)
    for a, b in ((before, after), (after, before)):
        if logical_reduction_projection(a, b, observation, bound) != expected or not prove(a, b, positions):
            raise AssertionError((path, bound, "projection did not replay", expected))
        counts["proved"] += 1
        # A future improvement can certify more positions. Record these
        # controls separately from the required proof of the advertised ones.
        for i in range(len(output)):
            if i not in positions:
                status = "extra_proved" if prove(a, b, sorted([*positions, i])) else "extra_open"
                counts[status] += 1
        changed = logical_reduction_projection(a, empty_inputs(b), observation, bound)
        counts["mutation_declined" if changed is None else "mutation_projected"] += 1
    return counts


def cases(args):
    for report in args.reports:
        for item in json.loads(report.read_bytes())["results"]:
            verdict = item["verdict"]
            for result in verdict.get("results", [verdict]):
                projection = result.get("schedule_independent_projection")
                if projection is not None:
                    yield args.cases / item["case_id"], args.whole, result["row_bound"], projection


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=Path, help="directory with one subdirectory per logical case")
    parser.add_argument("reports", nargs="+", type=Path, help="JSON reports produced by --native-corpus")
    parser.add_argument("--whole", action="store_true", help="use the Initial archive as the observation")
    parser.add_argument("--workers", type=int, default=1)
    options = parser.parse_args()
    totals = Counter()
    with ProcessPoolExecutor(options.workers) as pool:
        for counts in pool.map(check, cases(options)):
            totals.update(counts)
    if not totals:
        parser.error("reports contain no projected proofs")
    print(json.dumps(totals, sort_keys=True))
