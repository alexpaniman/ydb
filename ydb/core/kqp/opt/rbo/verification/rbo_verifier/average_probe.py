"""Small input examples for a failed integral AVG stability premise.

A hit can explain an inconclusive all-schedules check. Neither the search
nor two different arithmetic reductions establish plan inequivalence.
"""

from dataclasses import dataclass, replace

from . import smt, verify
from .bounds import TableRowBounds, bound_json
from .bundle import verify_logical_aggregate_inputs
from .integral_average import group_profile, integral_average_input
from .ir import (
    Aggregate, BINARY64_SEMANTIC_MODE, ExistsSubplan, Filter, Join, LateralApply, OuterBind, Project, Scan,
    Snapshot, plan_node_inputs, query_parameters,
)
from .relation import Database, Evaluator, MismatchBranch
from .scalar import Encoder


# The first positive integer whose five-copy sums can round to
# different means under (4 + 1) and (3 + 2) partial reductions.
_REPEATED_VALUE = (1 << 54) // 5 + 3


def applicable(before, after):
    return (isinstance(before, Snapshot) and isinstance(after, Snapshot)
            and before.semantic_mode == BINARY64_SEMANTIC_MODE and before.stage_graph is None
            and after.stage_graph is None
            and all(isinstance(s, ExistsSubplan) and not s.bound_body for s in before.plan.subplans)
            and any(integral_average_input(t) and t.state.source_type in {"Int64", "Uint64"}
                    for g in before.plan.nodes if isinstance(g, Aggregate) and g.phase == "undefined"
                    for t in g.aggregates))


def _simple_input(nodes, root):
    """Only compute a concrete histogram on an exact, deterministic prefix."""
    pending = [root]
    seen = set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        node = nodes[key]
        if isinstance(node, Scan):
            if node.pushed_limit is not None:
                return False
        elif isinstance(node, Project):
            if node.logical_window or any(c.require_at_most_one is not None or c.require_total or c.error_on_null
                                          for c in node.columns):
                return False
        elif isinstance(node, Aggregate):
            if node.phase != "undefined" or not node.keys or node.aggregates or node.distinct_all:
                return False
        elif not isinstance(node, (Filter, Join, OuterBind, LateralApply)):
            return False
        pending.extend(plan_node_inputs(node))
    return True


def _sample_bound(before, bound, repeated):
    if not repeated:
        return min(3, bound) if isinstance(bound, int) else replace(bound, default=min(3, bound.default))
    # For equal-key groups, let the left input supply five members and
    # try a single matching row on the right. This also keeps independent
    # EXISTS lookups small. A miss always falls back to the full problem.
    sample = TableRowBounds(min(5, bound), {}) if isinstance(bound, int) else replace(bound, default=min(5, bound.default))
    nodes = before.plan.node_map()
    caps = dict(sample.caps)
    tables = before.table_map()
    for node in nodes.values():
        if isinstance(node, Join) and node.kind in {"cross", "inner"}:
            right = nodes[node.right]
            while isinstance(right, (Project, Filter)):
                right = nodes[right.input]
            if isinstance(right, Scan):
                name = tables[right.table].derived_from or right.table
                caps[name] = min(1, caps.get(name, sample.default))
    return replace(sample, caps=caps)


@dataclass(frozen=True)
class AverageProbe:
    problem: verify.Problem
    four: smt.Term | None
    group: dict
    observation: str
    sample_bounds: dict


def prepare(before, after, observation, bound, timeout_ms):
    """Look for a small violation only after the remaining rewrite has a conditional proof."""
    proved, inputs, order, mode = verify_logical_aggregate_inputs(
        before, after, observation, bound, include_deviation=True)
    if not proved or mode != BINARY64_SEMANTIC_MODE:
        return None
    nodes = before.plan.node_map()
    target = next((g for g in inputs if g["function"] == "avg" and g["type"] in {"Int64", "Uint64"}
                   and _simple_input(nodes, g["input"])), None)
    if target is None or any(not _simple_input(nodes, sub.root) for sub in before.plan.subplans):
        return None

    repeated = target["argument"] in target["keys"]
    sample = _sample_bound(before, bound, repeated)
    script = smt.Script(timeout_ms)
    database = Database(before, sample, script, logical_key_compaction=True)
    # Keep the abstract binary64 kernel disabled for this prefix. In
    # particular, unsupported Double operations must decline the example.
    scalar = Encoder(script)
    scalar.register_parameters(query_parameters(before))
    evaluator = Evaluator(before, database, scalar)
    family = evaluator.node(target["input"])
    if (len(family.outcomes) != 1 or scalar.uses_abstract_udf or scalar.text_functions
            or scalar.list_parameters or scalar.uses_abstract_integral_average):
        return None
    outcome, = family.outcomes
    rows = outcome.relation.rows
    if outcome.choices or outcome.decisions or len(rows) < (5 if repeated else 3):
        return None
    group = nodes[target["node"]]
    cells = [r.values[target["argument"]] for r in rows]
    # Choosing the first slot as a representative saves an all-pairs grouping
    # pass. A miss is harmless because the complete verifier runs next.
    members = [smt.and_(row.present, smt.not_(cell.is_null), evaluator._same_group(group, row, rows[0]))
               for row, cell in zip(rows, cells)]

    def copies(value=None):
        matching = members
        if value is not None:
            literal = smt.int_value(value)
            matching = [smt.and_(m, smt.eq(cell.value, literal)) for m, cell in zip(members, cells)]
        return smt.add(*(smt.ite(m, smt.ONE, smt.ZERO) for m in matching))

    if repeated:
        # Every member shares the representative's value by group equality.
        four = None
        histogram = smt.and_(smt.eq(cells[0].value, smt.int_value(_REPEATED_VALUE)),
                             smt.eq(copies(), smt.int_value(5)))
    else:
        # At 2**53 the spacing is two. Adding two ones separately can lose
        # both, while adding their sum preserves it. With two copies of
        # 2**53 the spacing doubles, so use two twos instead.
        four = script.fresh_constant("four contributors", smt.BOOL)
        one, two = smt.ONE, smt.int_value(2)
        histogram = smt.and_(
            smt.eq(copies(), smt.ite(four, smt.int_value(4), smt.int_value(3))),
            smt.eq(copies(1 << 53), smt.ite(four, two, one)),
            smt.eq(smt.ite(four, copies(2), copies(1)), two),
        )
    predicate = smt.and_(outcome.enabled, smt.not_(outcome.error), members[0], histogram)
    script.assert_obligation(predicate)
    branch = MismatchBranch("integral_average_rounding", predicate)
    problem = verify.Problem(script, database.witness, semantic_mismatch=branch, parameters=scalar.parameters)
    return AverageProbe(problem, four, target, order, bound_json(sample))


def check(probe, solver, bound, timeout_ms):
    problem = probe.problem
    answer, = verify.query_diagnostic_obligations(
        problem, (problem.semantic_mismatch,), solver, timeout_ms, include_inputs=True,
        extra_values=() if probe.four is None else (probe.four,))
    if answer.status != "sat":
        return None
    if probe.four is None:
        runs = [[_REPEATED_VALUE, 5]]
    else:
        four = verify.term_value(probe.four, answer.values)
        if type(four) is not bool:
            raise verify.SolverError("invalid AVG example flag")
        runs = [[2, 2], [1 << 53, 2]] if four else [[1, 2], [1 << 53, 1]]
    profile = group_profile(probe.group["type"], runs, compare_reductions=True)
    if not profile["reductions"]["different_means"]:
        return None
    inputs = verify.decode_model_inputs(problem, answer.values)
    result = verify.Result("UNKNOWN", bound, semantic_mode=BINARY64_SEMANTIC_MODE,
                           reason=f"a model-domain exclusion is reachable within the bound ({verify.INTEGRAL_AVG_EXCLUSION})")
    return {
        **result.to_json(), "observation_kind": probe.observation,
        "rounding_example": {
            "side": "before", "group": probe.group, "counts": runs, "sample_bounds": probe.sample_bounds,
            "reductions": profile["reductions"]["examples"], **inputs,
        },
    }
