"""Small or compressed input examples for a failed integral AVG stability premise.

A hit can explain an inconclusive all-schedules check. Neither the search
nor two different arithmetic reductions establish plan inequivalence.
"""

from dataclasses import dataclass, replace

from . import smt, verify
from .aggregate_inputs import fold_argument_deduplication
from .bounds import KeyRowBound, RowBound, TableRowBounds, bound_json, table_rows
from .bundle import verify_logical_aggregate_inputs
from .integral_average import group_profile, integral_average_input
from .ir import (
    Aggregate, BINARY64_SEMANTIC_MODE, ExistsSubplan, Filter, Join, LateralApply, OuterBind, Project, Scan,
    Snapshot, plan_node_inputs, query_parameters,
)
from .relation import Database, Evaluator, MismatchBranch
from .scalar import Encoder
from .types import INTEGER_TYPES, STRING_TYPES, integer_bounds


# The first positive integer whose five-copy sums can round to
# different means under (4 + 1) and (3 + 2) partial reductions.
_REPEATED_VALUE = (1 << 54) // 5 + 3
# At 2**53, adding 5 then 1 rounds both additions down to the
# same even significand. Adding 1 + 5 first preserves all six units.
_DISTINCT_VALUES = (1, 5, 1 << 53)


def applicable(before, after, bound):
    rows = bound if isinstance(bound, int) else bound.default

    def candidate(group, trait):
        if not integral_average_input(trait, allow_distinct=True):
            return False
        block = _block_size(trait.state.source_type)
        if not block:  # Int64 and Uint64 use the small SMT probe.
            if group.phase == "undefined":
                return True
            return fold_argument_deduplication(group, before.plan.node_map()) is not group
        return rows >= block + 2

    return (isinstance(before, Snapshot) and isinstance(after, Snapshot)
            and before.semantic_mode == BINARY64_SEMANTIC_MODE and before.stage_graph is None
            and after.stage_graph is None
            and all(isinstance(s, ExistsSubplan) and not s.bound_body for s in before.plan.subplans)
            and any(candidate(g, t)
                    for g in before.plan.nodes if isinstance(g, Aggregate) and g.phase in {"undefined", "intermediate"}
                    for t in g.aggregates))


def _block_size(source_type):
    low, high = integer_bounds(source_type)
    return (1 << 53) // max(-low, high - 1)


def _scan_average(snapshot):
    """Resolve the actual leaves of one AVG, through aliases on a full read."""
    if snapshot.plan.subplans or len(snapshot.tables) != 1 or snapshot.tables[0].derived_from:
        return None
    nodes = snapshot.plan.node_map()
    targets = [(g, t) for g in nodes.values() if isinstance(g, Aggregate) and g.phase in {"undefined", "intermediate"}
               for t in g.aggregates if integral_average_input(t)]
    if len(targets) != 1:
        return None
    group, trait = targets[0]
    fields = (*group.keys, trait.input)
    node = nodes[group.input]
    while isinstance(node, Project):
        if node.logical_window or any(c.expression.kind not in {"column", "void"} or c.error_on_null
                                      or c.require_total or c.require_at_most_one is not None for c in node.columns):
            return None
        aliases = {c.output: c.expression.column for c in node.columns}
        fields = tuple(aliases[f] for f in fields)
        if None in fields:
            return None
        node = nodes[node.input]
    if not isinstance(node, Scan) or node.predicate is not None or node.pushed_limit is not None:
        return None
    columns = {c.output: c.source for c in node.columns}
    keys = tuple(sorted({columns[k] for k in fields[:-1]}))
    argument = columns[fields[-1]]
    if argument in keys:
        return None
    return snapshot.tables[0], keys, argument, trait.state.source_type


def _constant_group(table, keys, argument, rows):
    """Use one independent integer sequence per unique key, reusing it where possible."""
    constants = {}
    for column in table.columns:
        if column.name == argument:
            continue
        if column.type in INTEGER_TYPES or column.type in {"Date", "Datetime", "Timestamp"}:
            constants[column.name] = 0
        elif column.type in STRING_TYPES:
            constants[column.name] = ""
        elif column.type == "Bool":
            constants[column.name] = False
        elif column.nullable:
            constants[column.name] = None
        else:
            return None
    sequences = []
    columns = table.column_map()
    for key in table.unique_keys:
        if any(c in key.columns for c in sequences):
            continue
        for name in key.columns:
            domain = integer_bounds(columns[name].type)
            if name not in keys and name != argument and domain and rows <= domain[1]:
                sequences.append(name)
                del constants[name]
                break
        else:
            return None
    return {"table": table.name, "rows": rows, "constants": constants, "zero_based_row_number": sequences}


@dataclass(frozen=True)
class CompactAverageProbe:
    observation: str
    proofs: tuple[tuple[str, RowBound, verify.Problem], ...]
    example: dict


def compact_scan_example(before, bound, *, matching=None):
    """Describe two reductions of one legal input group of an unfiltered AVG."""
    # No extra promises about column ranges, multiplicities or dependencies
    # may invalidate the generated rows.
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    if limits != TableRowBounds(limits.default, limits.caps):
        return None
    source = _scan_average(before)
    if source is None or matching is not None and source != _scan_average(matching):
        return None
    table, keys, argument, source_type = source
    block = _block_size(source_type)
    if not block or block + 2 > table_rows(bound, table):
        return None
    recipe = _constant_group(table, keys, argument, block + 2)
    if recipe is None:
        return None
    # For a group of block+1 leaves, every proper subtotal fits in 53
    # bits of precision. Try two more leaves after the exact block.
    low, high = integer_bounds(source_type)
    runs = [[low, block], [low + 1, 2]] if low else [[high - 1, block], [high - 3, 2]]
    reductions = group_profile(source_type, runs, compare_reductions=True)["reductions"]
    if not reductions["different_means"]:
        return None
    return {**recipe, "keys": list(keys), "argument": argument, "source_type": source_type,
            "counts": runs, "reductions": reductions["examples"]}


def _compact_probe(before, after, observation, bound, timeout_ms):
    example = compact_scan_example(before, bound, matching=after)
    if example is None:
        return None
    table = before.table_map()[example["table"]]
    keys = tuple(example["keys"])
    maximum = example["rows"] - 1
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound

    def certificate(cap):
        return verify.build_transformation_pair_problem(before, after, cap, timeout_ms,
                                                        observation_snapshot=observation, structural_only=True)

    smaller = certificate(maximum)
    if smaller is None or smaller.proof_method != "logical_split_aggregate_congruence":
        return None
    proofs = [("smaller_bound_proof", maximum, smaller)]
    columns = table.column_map()
    if keys and all(columns[k].type in INTEGER_TYPES | STRING_TYPES for k in keys):
        restricted = replace(limits, key_row_bounds=(KeyRowBound(table.name, keys, maximum),))
        grouped = certificate(restricted)
        if grouped is not None and grouped.proof_method == smaller.proof_method:
            proofs.append(("group_bound_proof", restricted, grouped))
    return CompactAverageProbe(smaller.observation_kind, tuple(proofs), example)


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
    sample = (TableRowBounds(min(maximum, bound), {}) if isinstance(bound, int)
              else replace(bound, default=min(maximum, bound.default)))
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


@dataclass(frozen=True)
class AverageProbe:
    problem: verify.Problem
    four: smt.Term | None
    group: dict
    observation: str
    sample_bounds: dict


def prepare(before, after, observation, bound, timeout_ms):
    """Look for a small violation only after the remaining rewrite has a conditional proof."""
    compact = _compact_probe(before, after, observation, bound, timeout_ms)
    if compact is not None:
        return compact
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
    members = [smt.and_(row.present, smt.not_(cell.is_null), evaluator._same_group(group, row, rows[0]))
               for row, cell in zip(rows, cells)]

    def copies(value=None):
        matching = members
        if value is not None:
            literal = smt.int_value(value)
            matching = [smt.and_(m, smt.eq(cell.value, literal)) for m, cell in zip(members, cells)]
        return smt.add(*(smt.ite(m, smt.ONE, smt.ZERO) for m in matching))

    if target.get("distinct"):
        # Require exactly these three non-NULL input rows. The reported
        # histogram then also describes the leaves after deduplication.
        four = None
        histogram = smt.and_(smt.eq(copies(), smt.int_value(len(_DISTINCT_VALUES))),
                             *(smt.eq(copies(value), smt.ONE) for value in _DISTINCT_VALUES))
    elif repeated:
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
    if isinstance(probe, CompactAverageProbe):
        result = verify.Result("UNKNOWN", bound, semantic_mode=BINARY64_SEMANTIC_MODE,
                               reason=verify.INTEGRAL_AVG_EXCLUSION)
        report = {**result.to_json(), "observation_kind": probe.observation, "compact_rounding_example": probe.example}
        for name, cap, problem in probe.proofs:
            verified = verify.solve(problem, solver, cap, max(1, timeout_ms // len(probe.proofs)))
            if verified.status != "VERIFIED_BOUNDED":
                return None
            report[name] = {**verified.to_json(), "proof_method": problem.proof_method}
        return report
    problem = probe.problem
    answer, = verify.query_diagnostic_obligations(
        problem, (problem.semantic_mismatch,), solver, timeout_ms, include_inputs=True,
        extra_values=() if probe.four is None else (probe.four,))
    if answer.status != "sat":
        return None
    if probe.group.get("distinct"):
        runs = [[value, 1] for value in _DISTINCT_VALUES]
    elif probe.four is None:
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
