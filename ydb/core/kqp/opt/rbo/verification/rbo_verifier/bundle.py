"""One buffered read-only result tuple, or one undifferentiated query error.

This is not a streaming contract: partial result prefixes, error diagnostics,
effects and cross-result relational bindings are outside this manifest version.
Root-local nondeterminism is independent; table rows, routing and scalar function
identities are shared. A proof compares the joint outcome language, not marginals.
"""

from __future__ import annotations

import json
from dataclasses import replace
from pathlib import Path

from . import smt
from .aggregate_inputs import moment_requirements
from .analysis import AnalysisError, ValidatedPlan, _project_effects, analyze_validated
from .bounds import RowBound, TableRowBounds, table_rows
from .ir import (
    Aggregate, Column, EmptySource, ExistsSubplan, Expr, Filter, Join, Limit, Project, Projection, ResultObservation, Scan,
    Snapshot, SnapshotError, Sort, Table, UnionAll, _plan_descendants, load_snapshot, query_parameters, snapshot_expressions,
)
from .relation import Database, MismatchBranch, RelationError, bundle_mismatch, check_bundle_choices, successful_family_reachable
from .scalar import Encoder as ScalarEncoder
from .stages import Router, StageError
from .types import UNICODE_CASE
from .verify import (
    BoundaryObserver,
    Problem,
    VerificationError,
    _certified_problem,
    _check_boundary_roles,
    _evaluate_boundary,
    _finish_problem,
    _problem_snapshots,
    _validate_pair,
    _validate_result_observation,
    _validate_transformation,
)


SnapshotPair = tuple[Snapshot, Snapshot]


def _unique_object(items: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in items:
        if key in result:
            raise VerificationError(f"bundle manifest repeats field {key!r}")
        result[key] = value
    return result


def load_bundle(path: str | Path) -> tuple[SnapshotPair, ...]:
    """Load a strict v1 manifest; array position is the client result slot."""
    path = Path(path)
    try:
        with path.open(encoding="utf-8") as stream:
            value = json.load(stream, object_pairs_hook=_unique_object)
        if (
            type(value) is not dict
            or set(value) != {"format", "version", "observation", "results"}
            or value["format"] != "ydb-rbo-result-bundle"
            or type(value["version"]) is not int
            or value["version"] != 1
            or value["observation"] != "buffered_tuple_or_error"
            or type(value["results"]) is not list
            or not value["results"]
        ):
            raise VerificationError("expected a nonempty v1 buffered result-bundle manifest")
        seen: tuple[set[Path], set[Path]] = (set(), set())
        pairs: list[SnapshotPair] = []
        for index, result in enumerate(value["results"]):
            if type(result) is not dict or set(result) != {"before", "after"}:
                raise VerificationError(f"bundle result {index} requires only before and after paths")
            snapshots: list[Snapshot] = []
            for side, field in enumerate(("before", "after")):
                name = result[field]
                if type(name) is not str or not name or "\0" in name:
                    raise VerificationError(f"bundle result {index} {field} path must be nonempty")
                source = (path.parent / name).resolve()
                if source in seen[side]:
                    raise VerificationError(f"bundle repeats a {field} root snapshot path")
                seen[side].add(source)
                snapshots.append(load_snapshot(source))
            pairs.append((snapshots[0], snapshots[1]))
        return tuple(pairs)
    except (OSError, json.JSONDecodeError, RecursionError) as error:
        raise VerificationError(f"{path}: cannot load result bundle: {error}") from error


def _union_catalog(pairs: tuple[SnapshotPair, ...]) -> tuple[Table, ...]:
    tables: dict[str, Table] = {}
    columns: dict[str, dict[str, Column]] = {}
    for before, _ in pairs:
        for table in before.tables:
            if table.name in tables and (tables[table.name].unique_keys != table.unique_keys
                                         or tables[table.name].derived_from != table.derived_from
                                         or tables[table.name].primary_key != table.primary_key
                                         or tables[table.name].uniform_column_shard_keys != table.uniform_column_shard_keys):
                raise VerificationError(f"bundle table {table.name!r} has conflicting unique keys")
            tables[table.name] = table
            merged = columns.setdefault(table.name, {})
            for column in table.columns:
                if column.name in merged and merged[column.name] != column:
                    raise VerificationError(f"bundle column {table.name!r}.{column.name!r} has conflicting metadata")
                merged[column.name] = column
    return tuple(
        replace(table, columns=tuple(columns[name].values()))
        for name, table in tables.items()
    )


def _common_error_kind(snapshot: Snapshot) -> str | None:
    """Classify any errors a certified slot can contribute to the buffered result."""
    # A native Concat can be certified by comparing equal length failures.
    # Dropping such a slot suffices for a proof, but an apparent mismatch
    # then needs replay because the common error may mask it.
    if any(e.kind == "text_call" and e.fingerprint in {"Concat", *UNICODE_CASE} for e in snapshot_expressions(snapshot)):
        return "text_size"
    if snapshot.plan.subplans:
        return "modeled"
    for node in snapshot.plan.nodes:
        if isinstance(node, Project):
            effects = _project_effects(node)
            if effects.null_error_sources or effects.checked_concats or effects.require_totality:
                return "modeled"
        elif isinstance(node, Limit):
            if node.ensure_at_most_one:
                return "modeled"
        elif not isinstance(node, (Aggregate, EmptySource, Filter, Join, Scan, Sort, UnionAll)):
            return "modeled"
    return None


def build_bundle_problem(
    pairs: tuple[SnapshotPair, ...],
    row_bound: RowBound,
    timeout_ms: int | None = None,
    *,
    boundary_observer: BoundaryObserver | None = None,
    use_physical_congruence: bool = False,
) -> Problem:
    return _build_bundle(pairs, row_bound, timeout_ms, boundary_observer, use_physical_congruence, guard_search=False)


def build_scalar_guard_search(pairs: tuple[SnapshotPair, ...], row_bound: RowBound, timeout_ms: int) -> Problem:
    """Build a replay-input search over complete endpoints, including every buffered result."""
    # The diagnostic asks whether a check can fail, including checks whose
    # demand the ordinary evaluator already knows. Observe those sites too.
    pairs = tuple((left, replace(right, stage_graph=replace(right.stage_graph, native_block_joins=frozenset())))
                  if right.stage_graph and right.stage_graph.native_block_joins else (left, right)
                  for left, right in pairs)
    return _build_bundle(pairs, row_bound, timeout_ms, None, False, guard_search=True)


def _prepare_bundle(pairs, row_bound, script):
    if not pairs:
        raise VerificationError("a result bundle must contain at least one result")
    snapshots = _problem_snapshots(tuple(snapshot for pair in pairs for snapshot in pair))
    pairs = tuple(zip(snapshots[::2], snapshots[1::2]))
    for before, after in pairs:
        _check_boundary_roles(before, after)
    validated = tuple(_validate_pair(before, after, row_bound) for before, after in pairs)
    # Database consumes only the catalog. Keep each root's validated plan and
    # analysis separate: local node IDs are not global bundle identities.
    catalog = replace(pairs[0][0], tables=_union_catalog(pairs))
    scalar = ScalarEncoder(script, semantic_mode=snapshots[0].semantic_mode)
    for snapshot in snapshots:
        scalar.register_parameters(query_parameters(snapshot))
    return pairs, validated, catalog, scalar


def verify_endpoint_congruence(pairs, row_bound):
    """Check all buffered results on a shared bounded database by physical congruence."""
    from .physical_congruence import proves_endpoint
    _, validated, _, _ = _prepare_bundle(pairs, row_bound, smt.Script())
    return [{"result_ordinal": index, "proved": proves_endpoint(left, right, row_bound)}
            for index, (left, right) in enumerate(validated)]


def _aggregate_groups(snapshot):
    return [{"node": n.id, "input": n.input, "keys": list(n.keys)}
            for n in snapshot.plan.nodes if isinstance(n, Aggregate)]


def _visible_group_input(validated):
    """Expose the bag consumed by a final group, aligned by result positions."""
    from .integral_average import integral_average_input
    from .types import INTEGER_TYPES

    snapshot = validated.snapshot
    plan = snapshot.plan
    nodes = plan.node_map()
    if any(not isinstance(s, ExistsSubplan) or s.bound_body for s in plan.subplans):
        return None
    fields = plan.output
    group = nodes[plan.root]
    while isinstance(group, Project):
        if group.logical_window or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                                       or c.require_at_most_one is not None for c in group.columns):
            return None
        columns = {c.output: c.expression.column for c in group.columns}
        fields = tuple(columns[name] for name in fields)
        group = nodes[group.input]
        if not set(fields) <= validated.schemas[group.id].keys():
            return None
    if (not isinstance(group, Aggregate) or group.phase != "undefined" or not group.keys or group.distinct_all
            or not any(integral_average_input(t) for t in group.aggregates)
            or set(fields) != set(validated.schemas[group.id])):
        return None

    # Every grouping key is visible. Repeating an output just repeats its
    # argument, so sharing two identical counts cannot change the comparison.
    traits = {t.output: t for t in group.aggregates}
    layout, arguments = [], []
    for output, name in zip(plan.output, fields):
        trait = traits.get(name)
        argument = trait.input if trait else name
        kind = validated.schemas[group.input][argument].type
        if trait is not None:
            average = integral_average_input(trait) and argument in group.keys
            exact = trait.state is None and (
                trait.function == "count" or trait.function in {"sum", "min", "max"} and kind in INTEGER_TYPES)
            if trait.unwrap or trait.distinct or not (average or exact):
                return None
        layout.append((kind, replace(trait, input="", output="") if trait else None))
        if kind != "Void":
            arguments.append(Projection(output, Expr("column", column=argument)))
    # COUNT(*) depends on multiplicity alone. Remove its private Void
    # literals, which cannot flow through a result projection.
    source = nodes[group.input]
    if isinstance(source, Project):
        nodes[source.id] = replace(source, columns=tuple(c for c in source.columns if c.expression.kind != "void"))
    nodes[group.id] = Project(group.id, group.input, tuple(arguments), False)
    keep = set(_plan_descendants(nodes, group.id))
    for sub in plan.subplans:
        if not set(sub.consumers) <= keep:
            return None
        keep.update(_plan_descendants(nodes, sub.root))
    prefix = replace(plan, nodes=tuple(n for k, n in nodes.items() if k in keep),
                     root=group.id, output=tuple(c.output for c in arguments))
    try:
        return layout, ValidatedPlan(replace(snapshot, plan=prefix, semantic_mode=None, unordered_result=True))
    except SnapshotError:
        return None


def _same_visible_group_inputs(left, right, row_bound):
    """Compare the complete input bags before assuming stability of the visible averages."""
    from .logical_congruence import proven_observation
    from .subquery_congruence import correlated_bag_observation

    lhs, rhs = _visible_group_input(left), _visible_group_input(right)
    if lhs is None or rhs is None or lhs[0] != rhs[0]:
        return False
    a, b = lhs[1], rhs[1]
    return (proven_observation(a.snapshot, b.snapshot, before_evaluation=True, row_bound=row_bound,
                               schemas=(a.schemas, b.schemas), preserve_scan_order=False) is not None
            or correlated_bag_observation(a, b, row_bound) is not None)


def _validated_logical_pair(before, after, observation, row_bound):
    if before.stage_graph is not None or after.stage_graph is not None:
        raise VerificationError("input conditions on a transformation pair require logical plans")
    if isinstance(observation, ResultObservation):
        before, after = _problem_snapshots((before, after), required_mode=observation.semantic_mode)
        left, right = _validate_pair(before, after, row_bound)
        _validate_result_observation(left, right, observation)
        ordered = observation.ordered
    else:
        if observation.stage_graph is not None:
            raise VerificationError("transformation-pair observation requires a logical initial snapshot")
        left, right, anchor = _validate_transformation(before, after, observation, row_bound)
        ordered = analyze_validated(anchor).logical_result_ordered()
        before, after = left.snapshot, right.snapshot
    scalar = ScalarEncoder(smt.Script(), semantic_mode=before.semantic_mode)
    scalar.register_parameters(query_parameters(before))
    scalar.register_parameters(query_parameters(after))
    return left, right, ordered


def verify_logical_concat_inputs(before, after, observation, row_bound):
    """Check a full logical result subject to byte bounds on eligible before rows."""
    from .logical_congruence import proven_observation
    from .physical_congruence import logical_concat_observation

    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    kind = "sequence" if ordered else "bag"
    mode = left.snapshot.semantic_mode
    direct = proven_observation(left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
                                schemas=(left.schemas, right.schemas), preserve_scan_order=False)
    if direct == "sequence" or direct == "bag" and not ordered:
        return True, [], kind, mode
    proof = logical_concat_observation(left, right, row_bound, allow_condition=True)
    if proof is not None and (proof[0] == "sequence" or not ordered):
        return True, proof[1], kind, mode
    return False, [], kind, mode


def concat_limits(terms, bound):
    """Propose source byte limits for a fresh proof of the complete comparison."""
    from .types import MAX_STORED_TEXT_BYTES

    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    caps = dict(limits.text_byte_limits)
    for term in terms:
        source = term.get("source_utf8_row")
        if not source or not source["columns"]:
            return None
        # Split the budget by occurrence, including repeated arguments. Assign
        # the remaining bytes in argument order so a one-byte excess only
        # restricts one field. The recheck also accounts for NULL fallbacks.
        width, extra = divmod(term["max_bytes"] - term["literal_bytes"], len(source["columns"]))
        if width < 0:
            return None
        for i, column in enumerate(source["columns"]):
            field = source["table"], column
            proposed = width + (i < extra)
            if proposed < min(MAX_STORED_TEXT_BYTES, caps.get(field, MAX_STORED_TEXT_BYTES)):
                caps[field] = proposed
    return replace(limits, text_byte_limits=caps) if caps != limits.text_byte_limits else None


def concat_limit_diagnostic(before, after, observation, row_bound):
    """Return a conditional result only when the original pair proves under a named byte premise."""
    from .bounds import bound_json
    from .stages import TASKS

    if before.stage_graph is not None or after.stage_graph is not None:
        return None
    if not any(c.expression.kind == "text_call" and c.expression.fingerprint == "Concat"
               for n in before.plan.nodes if isinstance(n, Project) for c in n.columns):
        return None
    try:
        proved, inputs, kind, mode = verify_logical_concat_inputs(before, after, observation, row_bound)
    except ValueError:
        return None
    if not proved or not inputs:
        return None
    return {
        "status": "UNKNOWN", **bound_json(row_bound), "task_bound": TASKS, "observation_kind": kind,
        **({"semantic_mode": mode} if mode is not None else {}),
        "reason": "cannot prove every Concat input fits the byte limit or is evaluated before rows are discarded",
        "conditional_proof": {
            "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": "logical_checked_concat_congruence",
            "input_condition": "concat_row_bytes_v1", "before_concat_inputs": inputs,
        },
    }


def _logical_aggregate_pair(before, after, observation, row_bound, *, stable_avg_union):
    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    a, b, order = _aggregate_bags(left, right, stable_avg_union=stable_avg_union)
    return left.snapshot, a, b, ordered, order


def _aggregate_bags(left, right, *, stable_avg_union):
    from .terminal_order import logical_terminal

    # Equal bags admit the same tie-respecting sequences. Slice each
    # matched sequence at the same two positions, even within a tie.
    a, b = (logical_terminal(side, stable_avg_union=stable_avg_union, allow_offset=True)
            for side in (left, right))
    if a and b and (a.order, a.start, a.limit) == (b.order, b.start, b.limit):
        return a.bag, b.bag, a.order
    return left, right, ()


def _projection_report(left, right, ordered, order, row_bound, *, method="logical_reduction_projection"):
    from .reduction_projection import independent_projection, leading_key_projection

    indices = None
    if order or not ordered:
        indices = independent_projection((left, right), row_bound, order, require_all=False)
    if not indices and not order:
        indices = leading_key_projection((left, right), row_bound, require_all=False)
    if not indices:
        return None
    fields = left.snapshot.plan.output
    return {"positions": indices, "columns": [fields[i] for i in indices],
            "observation_kind": "sequence" if ordered else "bag", "proof_method": method}


def endpoint_reduction_projection(pairs, row_bound):
    """Reprove one projected result on the original domain, including physical routing."""
    from .physical_congruence import _logical_endpoint
    from .reduction_projection import has_reduction
    from .some_reduction import staged_some

    # A different result can turn the whole buffered query into an error.
    if len(pairs) != 1:
        return None
    _, ((before, after),), _, _ = _prepare_bundle(pairs, row_bound, smt.Script())
    if staged_some(after.snapshot) or not has_reduction((before, after)):
        return None
    # Only use the direct stage fold. It checks placement, partial/final
    # pairs and local prefixes. It does not establish arithmetic stability.
    candidate = _logical_endpoint(after.snapshot, after.schemas, row_bound=row_bound)
    if candidate is None:
        return None
    folded = ValidatedPlan(candidate)
    if folded.output_schema != after.output_schema:
        return None
    ordered = analyze_validated(before).logical_result_ordered()
    analyze_validated(after)
    if analyze_validated(folded).logical_result_ordered() != ordered:
        return None
    # Prove the surviving tuple without matching scan or merge schedules.
    left, right, order = _aggregate_bags(before, folded, stable_avg_union=False)
    return _projection_report(left, right, ordered, order, row_bound, method="physical_reduction_projection")


def logical_reduction_projection(before, after, observation, row_bound):
    """Prove a joint projection at the requested bound, without a schedule premise."""
    _, left, right, ordered, order = _logical_aggregate_pair(
        before, after, observation, row_bound, stable_avg_union=False)
    return _projection_report(left, right, ordered, order, row_bound)


def verify_logical_reduction_schedules(before, after, observation, row_bound):
    """Compare possible logical results under a common domain of joint schedules."""
    _, left, right, ordered, order = _logical_aggregate_pair(
        before, after, observation, row_bound, stable_avg_union=True)
    projection = _projection_report(left, right, ordered, order, row_bound)
    sites = _matched_reductions(left, right, ordered, order, row_bound)
    return sites, "sequence" if ordered else "bag", left.snapshot.semantic_mode, projection


def _matched_reductions(left, right, ordered, order, row_bound):
    from .double_reductions import match_double_groups
    from .logical_congruence import joint_reduction_observation

    if (order or not ordered) and (groups := match_double_groups(left, right, row_bound)) is not None:
        a, b = (matched.group for matched in groups)
        traits = [{"before": t.output, "after": u.output, "function": t.function, "distinct": t.distinct}
                  for t, u in zip(a.aggregates, b.aggregates, strict=True)]
        return [{"before": a.id, "after": b.id, "uses": 1, "double_group_traits": traits}]
    proof = joint_reduction_observation(left, right, row_bound)
    if proof is not None and (proof[0] == "sequence" or order or not ordered):
        return proof[1]
    # A final, fully visible group can instead expose all its arguments
    # together as one projected relation. This also covers EXISTS rewrites.
    if left.snapshot.semantic_mode is not None and (order or not ordered):
        sites = []
        for side in (left, right):
            inputs = moment_requirements(side.snapshot, True)
            ids = {i["node"] for i in inputs}
            if len(ids) != 1 or any(i["argument"] not in i["keys"] for i in inputs):
                return []
            sites.append(ids.pop())
        if _same_visible_group_inputs(left, right, row_bound):
            return [{"before": sites[0], "after": sites[1], "uses": 1}]
    return []


def reduction_schedule_condition(sites=()):
    """Keep the premise identical in the standalone and nested reports."""
    scope = "logical_pair_with_matching_reduction_schedules"
    if sites and "double_group_traits" in sites[0]:
        return {
            "scope": scope, "schedule_condition": "joint_double_reduction_schedules_v1",
            "assumption": "For each input the plans admit the same nonempty set of joint choices "
                          "across all groups and traits. Match DISTINCT representatives, ordered "
                          "reduction trees over contributing values after expanding partial states, "
                          "operand order, Welford updates and merges, and winners of tied extrema. "
                          "Preserve correlations between choices and all uses of each result.",
            "claim": "Equality of possible results under this assumption. Independent runs can differ.",
        }
    return {
        "scope": scope, "schedule_condition": "joint_reduction_schedules_v1",
        "assumption": "Both plans allow the same joint visits, flushes and merges on matched input tuples. "
                      "All traits share each visit and use deterministic state transitions. "
                      "All consumers share a site's result.",
        "claim": "Equality of possible results. Independent runs can round or overflow differently.",
    }


def explain_logical_reductions(report, before, after, observation, row_bound):
    """Save independent fields first, even if the optional schedule check times out."""
    from .reduction_projection import has_reduction
    from .shared_subtrees import shared_input_inclusion

    left, right, ordered = _validated_logical_pair(before, after, observation, row_bound)
    if not has_reduction((left, right)):
        return
    if inclusion := shared_input_inclusion(left, right, ordered, row_bound):
        report["outcome_inclusion"] = inclusion
    left, right, order = _aggregate_bags(left, right, stable_avg_union=False)
    if projection := _projection_report(left, right, ordered, order, row_bound):
        report["schedule_independent_projection"] = projection
    if "conditional_proof" in report:
        return
    # A matched schedule fixes the means used to order a UNION ALL.
    # The independent projection above cannot assume matching means.
    if not order and left.snapshot.semantic_mode is not None:
        left, right, order = _aggregate_bags(left, right, stable_avg_union=True)
    if sites := _matched_reductions(left, right, ordered, order, row_bound):
        proof = {
            **reduction_schedule_condition(sites), "matched_reductions": sites,
            "status": "VERIFIED_BOUNDED_CONDITIONAL", "proof_method": "joint_reduction_congruence",
            "observation_kind": "sequence" if ordered else "bag",
        }
        if left.snapshot.semantic_mode is not None:
            proof["input_semantic_mode"] = left.snapshot.semantic_mode
        report["conditional_proof"] = proof


def verify_logical_aggregate_inputs(before, after, observation, row_bound, *, group_limit=None, include_deviation=False):
    """Check a logical pair under premises on the before plan, independent of the observation anchor."""
    from .logical_congruence import proven_observation
    from .split_aggregate import split_aggregate_observation

    if group_limit is not None and (type(group_limit) is not int or group_limit < 0):
        raise VerificationError("a group row limit must be a nonnegative integer")
    before, left, right, ordered, order = _logical_aggregate_pair(
        before, after, observation, row_bound, stable_avg_union=group_limit is None)

    def sufficient(kind):
        return kind == "sequence" or kind == "bag" and (bool(order) or not ordered)

    def prove(**conditions):
        return sufficient(proven_observation(
            left.snapshot, right.snapshot, before_evaluation=True, row_bound=row_bound,
            schemas=(left.schemas, right.schemas), match_scalar_errors=True, **conditions))

    if group_limit is not None:
        inputs = _aggregate_groups(before)
        proved = prove(initial_group_limit=group_limit)
    else:
        inputs = []
        proved = prove()
        split = any(isinstance(n, Aggregate) and n.phase == "final"
                    for side in (left, right) for n in side.snapshot.plan.nodes)
        if not proved and split:
            proved = sufficient(split_aggregate_observation(left, right, row_bound))
        if not proved and before.semantic_mode is not None:
            inputs = moment_requirements(before, include_deviation)
            proved = bool(inputs) and prove(exact_avg_inputs=not include_deviation, exact_moment_inputs=include_deviation)
            if (not proved and (order or not ordered) and inputs
                    and all(t["argument"] in t["keys"] for t in inputs)):
                proved = _same_visible_group_inputs(left, right, row_bound)
            if not proved and split:
                # Name the original inputs, not the synthetic merged node.
                # Check all leaves with the same keys together, across partials.
                inputs = moment_requirements(before, include_deviation, include_partial=True)
                proved = bool(inputs) and sufficient(split_aggregate_observation(
                    left, right, row_bound, exact_avg_inputs=True))
    return proved, inputs, "sequence" if ordered else "bag", before.semantic_mode


def verify_group_bound(pairs, row_bound, group_limit):
    """Prove buffered endpoint equality conditional on the Initial group sizes."""
    from .physical_congruence import proves_endpoint
    if type(group_limit) is not int or group_limit < 0:
        raise VerificationError("a group row limit must be a nonnegative integer")
    _, validated, _, _ = _prepare_bundle(pairs, row_bound, smt.Script())
    slots = []
    for index, (left, right) in enumerate(validated):
        groups = _aggregate_groups(left.snapshot)
        proved = proves_endpoint(left, right, row_bound, initial_group_limit=group_limit)
        slots.append({"result_ordinal": index, "initial_aggregates": groups, "proved": proved})
    return slots


def verify_scalar_lookup_bound(pairs, row_bound):
    """Prove every result slot on the intersection of its reported Initial lookup premises."""
    from .physical_congruence import prove_scalar_lookup_bound
    _, validated, _, _ = _prepare_bundle(pairs, row_bound, smt.Script())
    slots = []
    for index, (left, right) in enumerate(validated):
        lookups = prove_scalar_lookup_bound(left, right, row_bound)
        slots.append({"result_ordinal": index, "proved": lookups is not None, "initial_scalar_lookups": lookups})
    return slots


def verify_average_inputs(pairs, row_bound, *, include_deviation=False):
    """Prove endpoints on the reported Initial integral aggregate input groups."""
    from .physical_congruence import proves_endpoint
    _, validated, _, _ = _prepare_bundle(pairs, row_bound, smt.Script())
    slots = []
    for index, (left, right) in enumerate(validated):
        proved = proves_endpoint(left, right, row_bound)
        inputs = []
        if not proved and left.snapshot.semantic_mode is not None:
            inputs = moment_requirements(left.snapshot, include_deviation)
            proved = bool(inputs) and proves_endpoint(left, right, row_bound, exact_avg_inputs=not include_deviation,
                                                      exact_moment_inputs=include_deviation)
        label = "initial_moment_inputs" if include_deviation else "initial_average_inputs"
        slots.append({"result_ordinal": index, "proved": proved, label: inputs})
    return slots


def verify_concat_inputs(pairs, row_bound):
    """Check all buffered results on the intersection of their Initial byte-length premises."""
    from .physical_congruence import prove_concat_inputs
    _, validated, _, _ = _prepare_bundle(pairs, row_bound, smt.Script())
    slots = []
    for index, (left, right) in enumerate(validated):
        inputs = prove_concat_inputs(left, right, row_bound)
        slots.append({"result_ordinal": index, "proved": inputs is not None, "initial_concat_inputs": inputs})
    return slots


def _build_bundle(pairs, row_bound, timeout_ms, boundary_observer, use_physical_congruence, *, guard_search):
    try:
        script = smt.Script(timeout_ms)
        pairs, validated, catalog, scalar = _prepare_bundle(pairs, row_bound, script)
        remaining = list(range(len(pairs)))
        certified = set()
        input_bound = row_bound
        omitted_text_error = False
        if use_physical_congruence and boundary_observer is None:
            from .physical_congruence import proves_endpoint, returned_scalar_table
            # Each certificate is universal for fixed shared rows, parameters,
            # scalar functions and routing. Root-local choices are independent
            # in v1, so equality in every slot preserves the buffered tuple.
            certified = {i for i, (left, right) in enumerate(validated) if proves_endpoint(left, right, row_bound)}
            if len(certified) == len(pairs):
                return _certified_problem(catalog, row_bound, script, scalar, "physical_plan_congruence")
            # Outside these caps at least one certified result necessarily
            # fails on both sides. Under buffered tuple-or-error semantics
            # such a database cannot distinguish the remaining results.
            tables = catalog.table_map()
            caps = {table: 1 for i in certified if (table := returned_scalar_table(pairs[i][0])) is not None
                    and table_rows(row_bound, tables[table]) > 1}
            if caps:
                original = row_bound if isinstance(row_bound, TableRowBounds) else TableRowBounds(row_bound, {})
                input_bound = replace(original, caps={**original.caps, **caps})
                certified.update(i for i, (left, right) in enumerate(validated)
                                 if i not in certified and proves_endpoint(left, right, input_bound))
                if len(certified) == len(pairs):
                    return _certified_problem(catalog, row_bound, script, scalar, "buffered_scalar_cardinality")
            common_errors = {i: _common_error_kind(pairs[i][1]) for i in certified}
            omitted_text_error = "text_size" in common_errors.values()
            remaining = [i for i in remaining if i not in certified or common_errors[i] == "modeled"]
        database = Database(catalog, input_bound, script)
        router = Router(script)
        exclusions = []
        families = []
        for index in remaining:
            boundaries = validated[index]
            if index in certified:
                # This slot can mask a mismatch by failing on the shared
                # input. Its Initial and Final outcome languages are equal.
                # Evaluate the Initial semantics in independent choice scopes
                # so its scalar errors are preserved on both sides.
                boundaries = (boundaries[0], boundaries[0])
            families.append(tuple(
                _evaluate_boundary(
                    plan.snapshot, plan, database, scalar, router, side, exclusions,
                    choice_scope=f"{side}:result:{index}",
                )
                for plan, side in zip(boundaries, ("before", "after"))
            ))
        if guard_search:
            final_guards = [b.predicate for b in exclusions if b.scalar_guard_side == "after"]
            others = [b.predicate for b in exclusions if b.scalar_guard_side != "after"]
            # Every slot must succeed on the same database. Only the independent
            # root-local choices may differ. The final producer may still be lazy.
            check_bundle_choices(families, script)
            success = smt.and_(*(successful_family_reachable(left, script, f"diagnostic:initial:{i}", lambda _: smt.TRUE)
                                 for i, (left, _) in enumerate(families)))
            predicate = smt.and_(success, smt.or_(*final_guards), smt.not_(smt.or_(*others)))
            branch = MismatchBranch("initial_success_and_final_scalar_guard", predicate)
            script.assert_obligation(predicate)
            return Problem(script, database.witness, semantic_mismatch=branch, observation_kind="scalar_cardinality_replay_input",
                           parameters=scalar.parameters,
                           abstract_udf=scalar.uses_abstract_udf or database.has_abstract_inputs,
                           list_parameters=scalar.list_parameters, semantic_mode=scalar.semantic_mode,
                           abstract_text=bool(scalar.text_functions), abstract_integral_average=scalar.uses_abstract_integral_average)
        unordered = frozenset(i for i, slot in enumerate(remaining) if pairs[slot][0].unordered_result)
        mismatch = bundle_mismatch(tuple(families), scalar, unordered_slots=unordered)
        if boundary_observer is not None:
            for pair in families:
                for side, family in zip(("before", "after"), pair):
                    boundary_observer(side, family)
        return _finish_problem(
            script, database.witness, mismatch, exclusions, scalar.semantic_mode,
            binary64_primitives=scalar.binary64.primitives if scalar.binary64 is not None else (),
            abstract_integral_average=scalar.uses_abstract_integral_average,
            abstract_udf=scalar.uses_abstract_udf or database.has_abstract_inputs,
            text_functions=scalar.text_functions, omitted_text_error=omitted_text_error,
            parameters=scalar.parameters, list_parameters=scalar.list_parameters,
        )
    except (AnalysisError, RelationError, StageError, smt.SmtError) as error:
        raise VerificationError(str(error)) from error
