"""Small or compressed examples of order-sensitive integral AVG and sample deviation.

A hit can explain an inconclusive all-schedules check. Neither the search
nor two different arithmetic reductions establish plan inequivalence.
"""

from collections import Counter
from dataclasses import dataclass, replace

from . import smt, verify
from .aggregate_inputs import fold_argument_deduplication
from .analysis import ValidatedPlan
from .bounds import (
    KeyRowBound, RowBound, TableRowBounds, as_table_bounds, at_most_rows, bound_json, column_integer_range,
    default_rows, table_rows,
)
from .conditional_proofs import verify_logical_inputs
from .conditions import Condition
from .group_cardinality import scan_source
from .methods import Method
from .problem import diagnostic_problem
from .integral_average import group_profile, integral_average_input
from .integral_variance import integral_deviation_input
from .ir import (
    Aggregate, BINARY64_SEMANTIC_MODE, ExistsSubplan, Filter, Join, LateralApply, OuterBind, Project, Scan,
    Snapshot, Table, plan_node_inputs, query_parameters,
)
from .logical_congruence import moment_summary
from .moment_examples import (
    DEVIATION_ORDERS, DISTINCT_VALUES, average_block_size, compact_scan_example, deviation_reductions,
)
from .database import Database
from .outcomes import MismatchBranch
from .relation import Evaluator
from .restricted_proof import with_replay_bounds
from .scalar import Encoder
from .types import INTEGER_TYPES, STRING_TYPES


# The first positive integer whose five-copy sums can round to
# different means under (4 + 1) and (3 + 2) partial reductions.
_REPEATED_VALUE = (1 << 54) // 5 + 3


def _candidate(before, bound):
    rows = default_rows(bound)

    def candidate(group, trait):
        if integral_deviation_input(trait, allow_distinct=True):
            return group.phase == "undefined" and trait.input not in group.keys
        if not integral_average_input(trait, allow_distinct=True):
            return False
        block = average_block_size(trait.state.source_type)
        if not block:  # Int64 and Uint64 use the small SMT probe.
            if group.phase == "undefined":
                return True
            return fold_argument_deduplication(group, before.plan.node_map()) is not group
        return rows >= block + 2

    return (isinstance(before, Snapshot) and before.semantic_mode == BINARY64_SEMANTIC_MODE
            and before.stage_graph is None
            and all(isinstance(s, ExistsSubplan) and not s.bound_body for s in before.plan.subplans)
            and any(candidate(g, t)
                    for g in before.plan.nodes if isinstance(g, Aggregate) and g.phase in {"undefined", "intermediate"}
                    for t in g.aggregates))


def applicable(before, after, bound):
    return isinstance(after, Snapshot) and after.stage_graph is None and _candidate(before, bound)


def endpoint_candidate(before, after, bound):
    """Avoid expanding joined inputs into both routed and logical row models."""
    from .construction import MAX_RELATION_ROWS

    return (isinstance(after, Snapshot) and after.stage_graph is not None and _candidate(before, bound)
            and any(isinstance(n, Join) for n in before.plan.nodes)
            # Above the row cap the normal construction limit already
            # triggers a fast explanation without enumerating the join.
            and all(table_rows(bound, t) <= MAX_RELATION_ROWS for t in before.tables))


@dataclass(frozen=True)
class CompactAverageProbe:
    observation: str
    proofs: tuple[tuple[str, RowBound, verify.Problem], ...]
    example: dict
    tables: tuple[Table, ...]


def _compact_probe(before, after, observation, bound, timeout_ms):
    example = compact_scan_example(before, bound, matching=after)
    if example is None:
        return None
    table = before.table_map()[example["table"]]
    keys = tuple(example["keys"])
    maximum = example["rows"] - 1
    limits = as_table_bounds(bound)

    def certificate(cap):
        return verify.build_transformation_pair_problem(before, after, cap, timeout_ms,
                                                        observation_snapshot=observation, structural_only=True)

    # Both domains narrow the original one, including any explicit table
    # caps. compact_scan_example already rules out other input restrictions.
    uniform = at_most_rows(limits, maximum) if limits.caps else maximum
    smaller = certificate(uniform)
    if smaller is None or smaller.method is not Method.SPLIT_AGGREGATE:
        return None
    proofs = [("uniform_rows", uniform, smaller)]
    columns = table.column_map()
    if keys and all(columns[k].type in INTEGER_TYPES | STRING_TYPES for k in keys):
        restricted = replace(limits, key_row_bounds=(KeyRowBound(table.name, keys, maximum),))
        grouped = certificate(restricted)
        if grouped is not None and grouped.method is smaller.method:
            proofs.append(("key_rows", restricted, grouped))
    return CompactAverageProbe(smaller.observation_kind, tuple(proofs), example, before.tables)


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


def _left_argument_table(before, target):
    """Can the leftmost scan supply the different values in a global AVG?"""
    if target["keys"]:
        return None
    nodes = before.plan.node_map()
    node, name = nodes[target["input"]], target["argument"]
    while isinstance(node, (Project, Filter, Join)):
        if isinstance(node, Project):
            aliases = {p.output: p.expression.column for p in node.columns if p.expression.kind == "column"}
            if name not in aliases:
                return None
            name = aliases[name]
        node = nodes[node.left if isinstance(node, Join) else node.input]
    if isinstance(node, Scan) and any(c.output == name for c in node.columns):
        return before.table_map()[node.table].derived_from or node.table
    return None


def _sample_bound(before, bound, target):
    """Try a small histogram. This restriction can only produce a diagnostic."""
    repeated = target["argument"] in target["keys"]
    maximum = 5 if repeated else 3
    if (target.get("function") == "stddev_samp" and not target.get("distinct")
            and sum(isinstance(n, Scan) for n in before.plan.nodes) <= 2):
        # A foreign-key lookup may need four fact rows for two copies of
        # both values. DISTINCT can only use the three-value example.
        maximum = 4
    limits = as_table_bounds(bound)
    sample = at_most_rows(limits, maximum)
    source = _left_argument_table(before, target)
    tables = before.table_map()
    if not repeated and (source is None or table_rows(sample, tables[source]) < 3):
        # With two available rows we may need duplicates from another
        # table to obtain four contributors. Keep every possible partner.
        return sample
    # Seek three contributions (or five repeated values)
    # on the left with one matching row per independent right-hand table.
    # A miss always falls back to verification at the original bound.
    nodes = before.plan.node_map()
    caps = dict(sample.caps)
    for node in nodes.values():
        if isinstance(node, Join) and node.kind in {"cross", "inner"}:
            right = nodes[node.right]
            while isinstance(right, (Project, Filter)):
                right = nodes[right.input]
            if isinstance(right, Scan):
                name = tables[right.table].derived_from or right.table
                if name != source:
                    caps[name] = min(1, caps.get(name, sample.default))
    return replace(sample, caps=caps)


@dataclass(frozen=True, slots=True)
class MomentProbe:
    problem: verify.Problem
    four: smt.Term | None
    group: dict
    observation: str | None
    sample_bounds: dict


def _histograms(group):
    """Derive the exact non-NULL multiplicities required for each reduction example."""
    repeated = group["argument"] in group["keys"]
    if repeated and group.get("distinct"):
        # All copies of a grouping key collapse to at most one value.
        return ()
    if group["function"] == "stddev_samp":
        if repeated:
            return ()
        # Only the three-row example has distinct input values.
        orders = DEVIATION_ORDERS[:1] if group.get("distinct") else DEVIATION_ORDERS
        return tuple(Counter(pair[0]) for pair in orders)
    if group.get("distinct"):
        return (Counter(DISTINCT_VALUES),)
    if repeated:
        return ({_REPEATED_VALUE: 5},)
    # At 2**53 the spacing is two. With two copies the spacing
    # doubles, so use two twos instead of two ones.
    return ({1: 2, 1 << 53: 1}, {2: 2, 1 << 53: 2})


def _example_target(before, nodes, inputs, bound):
    """Skip a fixed histogram when a caller's interval excludes its leaves."""
    plan = ValidatedPlan(before) if isinstance(bound, TableRowBounds) and bound.integer_ranges else None
    # Prefer AVG when both examples fit. Small quantities can rule out
    # these sums but still give different Welford corrections.
    for group in sorted(inputs, key=lambda g: g["function"] != "avg"):
        if (group["function"] == "avg" and group["type"] not in {"Int64", "Uint64"}
                or not _simple_input(nodes, group["input"])):
            continue
        candidates = _histograms(group)
        if not candidates:
            continue
        if plan is not None:
            field = scan_source(plan, nodes, group["input"], group["argument"])
            if field:
                limits = column_integer_range(bound, before.table_map()[field[0]], field[1])
                if limits is not None and not any(limits[0] <= min(c) and max(c) <= limits[1] for c in candidates):
                    continue
        return group
    return None


def _unresolved_moments(before, nodes, inputs, bound):
    """Avoid probing a large AVG sum when the plan itself bounds the values."""
    if not any(t["function"] == "stddev_samp" for t in inputs):
        return inputs
    side = ValidatedPlan(before)
    unresolved = set()
    for node in dict.fromkeys(t["node"] for t in inputs):
        group = nodes[node]
        summary = moment_summary(side, group, bound)
        unresolved.update((node, t.function, t.input) for t in group.aggregates
                          if summary is None or t.output in summary.unstable)
    return [t for t in inputs if (t["node"], t["function"], t["argument"]) in unresolved]


def prepare(before, after, observation, bound, timeout_ms):
    """Look for a small violation only after the remaining rewrite has a conditional proof."""
    compact = _compact_probe(before, after, observation, bound, timeout_ms)
    if compact is not None:
        return compact
    check = verify_logical_inputs(before, after, observation, bound, Condition.MOMENT)
    if not check.proved or check.semantic_mode != BINARY64_SEMANTIC_MODE:
        return None
    return _prepare_inputs(before, check.inputs, check.observation, bound, timeout_ms)


def prepare_endpoint(before, after, bound, timeout_ms):
    """Only sample the Initial arguments covered by a checked endpoint premise."""
    from .endpoint_probe import explain

    report = explain(((before, after),), bound)
    if not report or "conditional_proof" not in report:
        return None, None
    slot, = report["conditional_proof"]["results"]
    inputs = slot.get(Condition.MOMENT.initial_field)
    if inputs is None:
        # The AVG-only report names the function in the field itself.
        # Keep that public format intact and normalize only the probe inputs.
        inputs = [dict(group, function="avg") for group in slot.get(Condition.AVERAGE.initial_field, ())]
    if not inputs:
        return None, None
    # The complete endpoint observation is in report. The example
    # describes a group on the initial side alone.
    probe = _prepare_inputs(before, inputs, None, bound, timeout_ms)
    return probe, report


def _prepare_inputs(before, inputs, order, bound, timeout_ms):
    nodes = before.plan.node_map()
    target = _example_target(before, nodes, _unresolved_moments(before, nodes, inputs, bound), bound)
    if target is None or any(not _simple_input(nodes, sub.root) for sub in before.plan.subplans):
        return None

    repeated = target["argument"] in target["keys"]
    sample = _sample_bound(before, bound, target)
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
    members = [smt.and_(row.present, smt.not_(cell.is_null), evaluator.aggregates.same_group(group, row, rows[0]))
               for row, cell in zip(rows, cells)]

    def copies(value=None):
        matching = members
        if value is not None:
            literal = smt.int_value(value)
            matching = [smt.and_(m, smt.eq(cell.value, literal)) for m, cell in zip(members, cells)]
        return smt.add(*(smt.ite(m, smt.ONE, smt.ZERO) for m in matching))

    four = None
    if repeated:
        # The grouping key fixes the value of every other member.
        histogram = smt.and_(smt.eq(cells[0].value, smt.int_value(_REPEATED_VALUE)),
                             smt.eq(copies(), smt.int_value(5)))
    elif target.get("distinct"):
        # Exactly three distinct non-NULL inputs survive deduplication.
        counts, = _histograms(target)
        histogram = smt.and_(smt.eq(copies(), smt.int_value(len(counts))),
                             *(smt.eq(copies(value), smt.ONE) for value in counts))
    else:
        four = script.fresh_constant("four contributors", smt.BOOL)
        total = smt.eq(copies(), smt.ite(four, smt.int_value(4), smt.int_value(3)))
        if target["function"] == "stddev_samp":
            def matches(counts):
                return smt.and_(*(smt.eq(copies(x), smt.int_value(n)) for x, n in counts.items()))

            three_rows, four_rows = _histograms(target)
            histogram = smt.and_(total, smt.ite(four, matches(four_rows), matches(three_rows)))
        else:
            # Keep one shared large-value count and one small-value
            # count. This also keeps previous AVG examples reproducible.
            two = smt.int_value(2)
            histogram = smt.and_(total, smt.eq(copies(1 << 53), smt.ite(four, two, smt.ONE)),
                                 smt.eq(smt.ite(four, copies(2), copies(1)), two))
    predicate = smt.and_(outcome.enabled, smt.not_(outcome.error), members[0], histogram)
    branch = MismatchBranch("integral_moment_rounding", predicate)
    problem = diagnostic_problem(database, scalar, branch)
    return MomentProbe(problem, four, target, order, bound_json(sample))


def check(probe, solver, bound, timeout_ms):
    if isinstance(probe, CompactAverageProbe):
        result = verify.Result("UNKNOWN", bound, semantic_mode=BINARY64_SEMANTIC_MODE,
                               reason=verify.INTEGRAL_AVG_EXCLUSION)
        report = {**result.to_json(), "observation_kind": probe.observation, "compact_rounding_example": probe.example}
        legacy = {"uniform_rows": "smaller_bound_proof", "key_rows": "group_bound_proof"}
        for name, cap, problem in probe.proofs:
            verified = verify.solve(problem, solver, cap, max(1, timeout_ms // len(probe.proofs)))
            if verified.status != "VERIFIED_BOUNDED":
                return None
            proof = {**verified.to_json(), "proof_method": problem.proof_method}
            report[legacy[name]] = proof
            limits = as_table_bounds(cap)
            report.setdefault("restricted_proofs", {})[name] = with_replay_bounds(
                {**proof, "observation_kind": probe.observation}, limits, probe.tables)
        return report
    problem = probe.problem
    answer, = verify.query_diagnostic_obligations(
        problem, (problem.semantic_mismatch,), solver, timeout_ms, include_inputs=True,
        extra_values=() if probe.four is None else (probe.four,))
    if answer.status != "sat":
        return None
    four = False if probe.four is None else verify.term_value(probe.four, answer.values)
    if type(four) is not bool:
        raise verify.SolverError("invalid rounding example flag")
    counts = _histograms(probe.group)[int(four)]
    runs = [[x, n] for x, n in counts.items()]
    if probe.group["function"] == "stddev_samp":
        reductions = deviation_reductions(probe.group["type"], DEVIATION_ORDERS[int(four)])
        if not reductions:
            return None
        reason = "sample standard deviation changes with input order in a reachable group"
    else:
        profile = group_profile(probe.group["type"], runs, compare_reductions=True)
        if not profile["reductions"]["different_means"]:
            return None
        reductions = profile["reductions"]["examples"]
        reason = f"a model-domain exclusion is reachable within the bound ({verify.INTEGRAL_AVG_EXCLUSION})"
    inputs = verify.decode_model_inputs(problem, answer.values)
    result = verify.Result("UNKNOWN", bound, semantic_mode=BINARY64_SEMANTIC_MODE, reason=reason)
    return {
        **result.to_json(), "observation_kind": probe.observation,
        "rounding_example": {
            "side": "before", "group": probe.group, "counts": runs, "sample_bounds": probe.sample_bounds,
            "reductions": reductions, **inputs,
        },
    }
