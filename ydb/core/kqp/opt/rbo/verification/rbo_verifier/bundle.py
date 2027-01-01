"""One buffered read-only result tuple, or one undifferentiated query error.

Partial result prefixes, error diagnostics, effects and cross-result bindings
are outside this manifest version. Root-local choices are independent. Rows,
routing and scalar function identities are shared across the entire tuple.
An error in any result hides every result, including a possible mismatch.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path

from . import smt
from .admission import SnapshotPair, admit_bundle
from .aggregate_inputs import aggregate_groups, moment_requirements
from .analysis import AnalysisError, project_effects
from .bounds import RowBound, cap_tables_at_one, table_rows
from .conditions import Condition
from .database import Database
from .errors import RelationError, VerificationError
from .evaluation import BoundaryObserver, Evaluation, shared_encoder
from .evidence import step
from .family_comparison import bundle_mismatch, check_bundle_choices, successful_family_reachable
from .ir import (
    Aggregate, EmptySource, Filter, Join, Limit, Project, Scan, Snapshot, Sort, UnionAll, load_snapshot,
    snapshot_expressions,
)
from .json_input import JsonInputError, decode_json
from .methods import Method
from .outcomes import MismatchBranch
from .problem import Problem, certified_problem, diagnostic_problem
from .stages import StageError
from .types import UNICODE_CASE


def load_bundle(path: str | Path) -> tuple[SnapshotPair, ...]:
    """Load a strict v1 manifest; array position is the client result slot."""
    path = Path(path)
    try:
        value = decode_json(path.read_bytes())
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
    except (OSError, JsonInputError, RecursionError) as error:
        raise VerificationError(f"{path}: cannot load result bundle: {error}") from error


def _common_error_kind(snapshot: Snapshot) -> str | None:
    """Classify any errors a certified slot can contribute to the buffered result."""
    # A native Concat can be certified by comparing equal length failures.
    # Dropping such a slot suffices for a proof, but an apparent mismatch
    # then needs replay because the common error may mask it.
    if any(e.kind == "text_call" and e.fingerprint in {"Concat", *UNICODE_CASE} for e in snapshot_expressions(snapshot)):
        return "text_size"
    if snapshot.has_scan_error or snapshot.plan.subplans:
        return "modeled"
    for node in snapshot.plan.nodes:
        if isinstance(node, Project):
            effects = project_effects(node)
            if effects.has_errors or effects.totality is not None:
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


def verify_endpoint_congruence(pairs, row_bound):
    """Check all buffered results on a shared bounded database by physical congruence."""
    from .physical_congruence import proves_endpoint
    validated = admit_bundle(pairs, row_bound).roots
    return [{"result_ordinal": index, "proved": proves_endpoint(left, right, row_bound)}
            for index, (left, right) in enumerate(validated)]


def verify_inputs(
    pairs: tuple[SnapshotPair, ...], row_bound: RowBound, condition: Condition, *, group_limit: int | None = None,
) -> list[dict]:
    """Collect all Initial premises for a conditional physical comparison."""
    from .physical_congruence import prove_concat_inputs, prove_scalar_lookup_bound, proves_endpoint

    if not isinstance(condition, Condition) or not condition.accepts_capture:
        raise VerificationError("a physical input check needs a condition on an Initial plan")
    condition.validate_limit(group_limit)

    def check(left, right):
        if condition is Condition.GROUP:
            proved = proves_endpoint(left, right, row_bound, initial_group_limit=group_limit)
            return proved, aggregate_groups(left.snapshot)
        if condition is Condition.SCALAR:
            inputs = prove_scalar_lookup_bound(left, right, row_bound)
            return inputs is not None, inputs
        if condition is Condition.CONCAT:
            inputs = prove_concat_inputs(left, right, row_bound)
            return inputs is not None, inputs
        if condition.moments:
            # A slot which already agrees requires no histogram.
            if proves_endpoint(left, right, row_bound):
                return True, []
            if left.snapshot.semantic_mode is None:
                return False, []
            deviation = condition is Condition.MOMENT
            inputs = moment_requirements(left.snapshot, deviation)
            proved = bool(inputs) and proves_endpoint(
                left, right, row_bound, exact_avg_inputs=not deviation, exact_moment_inputs=deviation,
            )
            return proved, inputs
        raise VerificationError("unsupported physical input condition")

    slots = []
    for index, (left, right) in enumerate(admit_bundle(pairs, row_bound).roots):
        proved, inputs = check(left, right)
        slots.append({"result_ordinal": index, "proved": proved, condition.initial_field: inputs})
    return slots


def _build_bundle(pairs, row_bound, timeout_ms, boundary_observer, use_physical_congruence, *, guard_search):
    try:
        admitted = admit_bundle(pairs, row_bound)
        validated = admitted.roots
        script = smt.Script(timeout_ms)
        scalar = shared_encoder(script, admitted.snapshots)
        remaining = list(range(len(validated)))
        certified = {}
        input_bound = row_bound
        scalar_tables = frozenset()
        omitted_text_error = False

        def record(problem, evaluated=()):
            checked = tuple(certified[i] for i in sorted(certified))
            proof = step("buffered_results", checked, results=len(validated),
                         symbolic_slots=tuple(str(i) for i in evaluated),
                         scalar_cap_tables=tuple(sorted(scalar_tables)),
                         omitted_text_error=omitted_text_error)
            return problem.record(pairs, proof, reduced_inputs=bool(checked))

        if use_physical_congruence and boundary_observer is None:
            from .physical_congruence import endpoint_proof, returned_scalar_table

            def certify(domain, *, capped):
                for i, (left, right) in enumerate(validated):
                    if i not in certified and (proof := endpoint_proof(left, right, domain)) is not None:
                        certified[i] = step("result_slot", (proof,), ordinal=i, under_scalar_cap=capped)

            # Each certificate is universal for fixed shared rows, parameters,
            # scalar functions and routing. Root-local choices are independent
            # in v1, so equality in every slot preserves the buffered tuple.
            certify(row_bound, capped=False)
            if len(certified) == len(validated):
                return record(certified_problem(admitted, row_bound, scalar, Method.PHYSICAL))
            # Outside these caps at least one certified result necessarily
            # fails on both sides. Under buffered tuple-or-error semantics
            # such a database cannot distinguish the remaining results.
            tables = {table.name: table for table in admitted.tables}
            scalar_tables = frozenset(
                table for i in certified if (table := returned_scalar_table(validated[i][0].snapshot)) is not None
                and table_rows(row_bound, tables[table]) > 1)
            if scalar_tables:
                input_bound = cap_tables_at_one(row_bound, scalar_tables)
                certify(input_bound, capped=True)
                if len(certified) == len(validated):
                    return record(certified_problem(admitted, row_bound, scalar, Method.BUFFERED_SCALAR))
            common_errors = {i: _common_error_kind(validated[i][1].snapshot) for i in certified}
            omitted_text_error = "text_size" in common_errors.values()
            remaining = [i for i in remaining if i not in certified or common_errors[i] == "modeled"]
        database = Database(admitted, input_bound, script, logical_key_compaction=boundary_observer is None)
        evaluation = Evaluation(database, scalar)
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
                evaluation.boundary(plan, side, choice_scope=f"{side}:result:{index}")
                for plan, side in zip(boundaries, ("before", "after"))
            ))
        if guard_search:
            exclusions = evaluation.domain_exclusions()
            final_guards, others = [], []
            for branch in exclusions:
                guard = branch.scalar_guard
                target = final_guards if guard and guard.side == "after" else others
                target.append(branch.predicate)
            # Every slot must succeed on the same database. Only the independent
            # root-local choices may differ. The final producer may still be lazy.
            check_bundle_choices(families, script)
            success = smt.and_(*(successful_family_reachable(left, script, f"diagnostic:initial:{i}", lambda _: smt.TRUE)
                                 for i, (left, _) in enumerate(families)))
            predicate = smt.and_(success, smt.or_(*final_guards), smt.not_(smt.or_(*others)))
            branch = MismatchBranch("initial_success_and_final_scalar_guard", predicate)
            return diagnostic_problem(database, scalar, branch)
        unordered = frozenset(i for i, slot in enumerate(remaining) if validated[slot][0].snapshot.unordered_result)
        mismatch = bundle_mismatch(tuple(families), scalar, unordered_slots=unordered)
        if boundary_observer is not None:
            for pair in families:
                for side, family in zip(("before", "after"), pair):
                    boundary_observer(side, family)
        problem = evaluation.finish(mismatch, row_bound, returned_scalar_tables=scalar_tables,
                                    omitted_text_error=omitted_text_error)
        return record(problem, remaining)
    except (AnalysisError, RelationError, StageError, smt.SmtError) as error:
        raise VerificationError(str(error)) from error
