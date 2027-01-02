"""Evaluate admitted snapshots on shared symbolic inputs.

Every producer is observed at the point where it runs. A potential model
failure becomes an exclusion to prove unreachable, never an input assumption.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Callable, TypeAlias

from . import logical_scalar, smt
from .analysis import AnalyzedPlan, ValidatedPlan, analyze_validated
from .arithmetic_proof import Abstraction
from .bounds import RowBound, at_most_rows, cap_tables_at_one
from .errors import RelationError, VerificationError
from .ir import Aggregate, Project, Snapshot, query_parameters, snapshot_expressions
from .methods import Method
from .problem import Problem, assemble_problem
from .outcomes import FamilyMismatch, MismatchBranch, ScalarGuard, ScheduleProof, Side, UnwrapGuard
from .database import Database
from .family_comparison import successful_family_reachable
from .relation import Evaluator
from .rows import NodeObserver, Relation, RelationFamily
from .scalar import Encoder as ScalarEncoder, IntegralAverageCertificate
from .stages import EdgeObserver, Evaluator as StageEvaluator, Router
from .witness_policy import ModelSemantics

BoundaryObserver: TypeAlias = Callable[[str, RelationFamily], None]


INTEGRAL_AVG_EXCLUSION = "integral AVG may round differently when partial sums are regrouped"


def _inexact_integral_average(
    relation: Relation,
    output: str,
) -> smt.Term:
    predicates: list[smt.Term] = []
    for row in relation.rows:
        value = row.values.get(output)
        if (
            value is None
            or not isinstance(
                value.average_metadata,
                IntegralAverageCertificate,
            )
        ):
            raise RelationError(
                f"integral AVG output {output!r} lost its exactness certificate"
            )
        predicates.append(
            smt.and_(
                row.present,
                smt.not_(value.is_null),
                smt.not_(value.average_metadata.exact_proper_sums),
                smt.not_(
                    smt.lt(
                        value.average_metadata.count,
                        smt.int_value(3),
                    )
                ),
            )
        )
    return smt.or_(*predicates)


def _integral_average_observer(
    snapshot: Snapshot,
    side: str,
    script: smt.Script,
    soundness_exclusions: list[MismatchBranch],
    external: NodeObserver | None,
) -> NodeObserver | None:
    outputs_by_node = {}
    for node in snapshot.plan.nodes:
        if isinstance(node, Aggregate) and node.phase != "intermediate":
            outputs = tuple(t.output for t in node.aggregates if t.integral_average)
        elif isinstance(node, Project) and node.logical_window:
            # A complete frame produces its own certificate for each row.
            # Observe it before the Project's consumers can discard that row.
            outputs = tuple(c.output for c in node.columns
                            if c.expression.kind in {"window_avg", "window_frame_avg"}
                            and c.expression.result_type == "Double")
        else:
            continue
        if outputs:
            outputs_by_node[node.id] = outputs
    if external is None and not outputs_by_node:
        return None

    def observe(
        scope: str,
        node_id: str,
        family: RelationFamily,
    ) -> None:
        if external is not None:
            external(scope, node_id, family)
        names = outputs_by_node.get(node_id, ())
        if names:
            outputs = ":".join(names)
            # One source outcome is shared by every trait. Existential
            # reachability distributes over their disjunction, so audit its
            # full choice/state DAG once, not once per AVG output.
            predicate = successful_family_reachable(
                family,
                script,
                (
                    f"{side}:integral_avg_exactness:"
                    f"{scope}:{node_id}:{outputs}"
                ),
                lambda relation: smt.or_(*(
                    _inexact_integral_average(relation, name)
                    for name in names
                )),
            )
            soundness_exclusions.append(
                MismatchBranch(
                    (
                        f"{side}:integral_avg_count_gt_2:"
                        f"{scope}:{node_id}:{outputs}"
                    ),
                    predicate,
                    INTEGRAL_AVG_EXCLUSION,
                )
            )

    return observe


def required_totality_observer(
    context: AnalyzedPlan,
    side: Side,
    script: smt.Script,
    exclusions: list[MismatchBranch],
    *,
    choice_scope: str | None = None,
    returned_unwraps: logical_scalar.ResultDemand | None = None,
) -> NodeObserver | None:
    """Rule out each guarded failure on actual routed Project inputs.

    This does not constrain the database or assume the projection is total.
    The solver must discharge every such obligation before comparing results.
    """
    checked = {
        node: effects.totality for node, effects in context.project_effects.items()
        if effects.totality is not None
    }
    if not checked:
        return None
    boundary = side if choice_scope is None else choice_scope

    def observe(scope: str, node_id: str, source: RelationFamily) -> None:
        checks = checked[node_id]
        # Nested invocations and stages have no unconditional logical
        # site. They cannot supply a premise for a support reduction.
        root = context.snapshot.stage_graph is None and scope == f"{boundary}:logical"
        # A returned Unwrap is already checked by the Project evaluator.
        # Only an unobserved failure could depend on when it executes.
        demanded = (returned_unwraps.required(context.nodes[node_id], source)
                    if root and returned_unwraps is not None else frozenset())
        if checks.non_null and not demanded.issuperset(checks.non_null):
            name = f"{boundary}:string_unwrap_non_total:{scope}:{node_id}"
            predicate = successful_family_reachable(
                source, script, name,
                lambda relation: smt.or_(*(
                    smt.and_(row.present, row.values[column].is_null)
                    for row in relation.rows for column in checks.non_null
                )),
            )
            unwrap = UnwrapGuard(side, node_id, checks.non_null) if root else None
            exclusions.append(MismatchBranch(name, predicate, "a required unwrap may receive NULL", unwrap_guard=unwrap))
        if checks.scalar_counts:
            name = f"{boundary}:scalar_cardinality_non_total:{scope}:{node_id}"
            predicate = successful_family_reachable(
                source, script, name,
                lambda relation: smt.or_(*(
                    smt.and_(row.present, smt.or_(row.values[guard].is_null,
                                                  smt.lt(smt.ONE, row.values[guard].value)))
                    for row in relation.rows for guard in checks.scalar_counts
                )),
            )
            site = ScalarGuard(side, node_id if root else None)
            exclusions.append(MismatchBranch(name, predicate, "a scalar subquery cardinality guard may fail",
                                             scalar_guard=site))

    return observe


def shared_encoder(script: smt.Script, snapshots: tuple[Snapshot, ...]) -> ScalarEncoder:
    """One mode, parameter namespace and function interpretation for the whole query."""
    mode = snapshots[0].semantic_mode
    # A direct widening is cheaper unless the pair already contains the
    # inverse conversion. Both encodings implement the same comparison.
    narrow = mode is not None and any(e.kind == "cast_float" and e.source_type == "Double"
                                      for snapshot in snapshots for e in snapshot_expressions(snapshot))
    encoder = ScalarEncoder(script, semantic_mode=mode, text_size_exclusions={}, align_float_casts=narrow)
    for snapshot in snapshots:
        if snapshot.semantic_mode != encoder.semantic_mode:
            raise VerificationError("comparison requires a common scalar mode")
        encoder.register_parameters(query_parameters(snapshot))
    return encoder


@dataclass(slots=True)
class Evaluation:
    """All sides share inputs and routing. Each boundary has a distinct choice scope."""

    database: Database
    scalar: ScalarEncoder
    exclusions: list[MismatchBranch] = field(default_factory=list)
    router: Router = field(init=False)
    _staged: bool = field(init=False, default=False)

    def __post_init__(self):
        if self.database.script is not self.scalar.script:
            raise VerificationError("database and scalar encoder must share one script")
        self.router = Router(self.scalar.script)

    def domain_exclusions(self) -> list[MismatchBranch]:
        failures = self.scalar.text_size_exclusions
        if not failures:
            return self.exclusions
        size = MismatchBranch("text_result_size", smt.or_(*failures), "a text result may exceed the size limit")
        return [*self.exclusions, size]

    def finish(self, mismatch: FamilyMismatch, row_bound: RowBound, *, method: Method | None = None,
               solver_row_bound: int | None = None, returned_scalar_tables: frozenset[str] = frozenset(),
               omitted_text_error: bool = False, compared_terminal_inputs: bool = False,
               logical_results: tuple[RelationFamily, RelationFamily] | None = None) -> Problem:
        """Attach every collected exclusion and abstraction to the residual formula."""
        # A lifted pair uses uniform small support. A buffered query may
        # instead skip inputs where a certified slot always fails on both sides.
        if solver_row_bound is not None and returned_scalar_tables:
            raise VerificationError("cannot combine a row lifting proof with a buffered reduction")
        expected = (at_most_rows(row_bound, solver_row_bound) if solver_row_bound is not None
                    else cap_tables_at_one(row_bound, returned_scalar_tables))
        if self.database.row_bound != expected:
            raise VerificationError("encoded database does not match the comparison domain")
        scalar = self.scalar
        # A join can preserve the arguments of expensive operations.
        # Prove the whole mismatch impossible for every interpretation
        # of those operations. SAT here cannot supply a witness.
        abstract = None
        if scalar.arithmetic_proof.promotions:
            abstract = scalar.arithmetic_proof.abstract_mismatch(
                scalar.script, mismatch.counterexample, Abstraction.CALLS)
        elif len(self.database.witness) > 1 and not mismatch.sufficient_proofs:
            abstract = scalar.arithmetic_proof.abstract_mismatch(
                scalar.script, mismatch.counterexample, Abstraction.NONLINEAR)
        if abstract is not None:
            proof = ScheduleProof((MismatchBranch("shared_arithmetic_calls", abstract),))
            mismatch = replace(mismatch, sufficient_proofs=(proof, *mismatch.sufficient_proofs))
        scalar.constrain_text_inputs(self.database.witness)
        return assemble_problem(
            scalar.script, self.database.witness, mismatch, self.domain_exclusions(),
            row_bound=row_bound, method=method, solver_row_bound=solver_row_bound,
            compared_terminal_inputs=compared_terminal_inputs, logical_results=logical_results,
            model=ModelSemantics.encoded(
                self.database, scalar, omitted_text_error=omitted_text_error,
                routes=self.router.routes() if self._staged else None,
            ),
            parameters=scalar.parameters, list_parameters=scalar.list_parameters,
        )

    def boundary(
        self,
        validated: ValidatedPlan,
        side: Side,
        node_observer: NodeObserver | None = None,
        edge_observer: EdgeObserver | None = None,
        *,
        choice_scope: str | None = None,
        model_scalar_demand: bool = False,
        complete_output: bool = True,
        returned_unwraps: logical_scalar.ResultDemand | None = None,
        page_source: Snapshot | None = None,
        global_page_source: Snapshot | None = None,
    ) -> RelationFamily:
        if model_scalar_demand and node_observer is None and validated.snapshot.stage_graph is None:
            validated = logical_scalar.unordered_inputs(validated)
        snapshot = validated.snapshot
        context = analyze_validated(validated)
        scope = side if choice_scope is None else choice_scope
        observed = _integral_average_observer(snapshot, scope, self.scalar.script, self.exclusions, node_observer)
        totality = required_totality_observer(context, side, self.scalar.script, self.exclusions,
                                             choice_scope=scope, returned_unwraps=returned_unwraps)
        if snapshot.stage_graph is None:
            evaluator = Evaluator(
                snapshot, self.database, self.scalar,
                choice_scope=f"{scope}:logical",
                node_observer=observed,
                project_input_observer=totality,
                _context=context,
                result_concats=(logical_scalar.result_concats(snapshot, context.nodes)
                                if model_scalar_demand and complete_output else None),
            )
            result = evaluator.root()
            if totality is not None:
                from .global_scalar import offset_use
                page = logical_scalar.returned_page(page_source) if page_source is not None else None
                global_page = offset_use(global_page_source) if global_page_source is not None else None
                if model_scalar_demand or page is not None or global_page is not None:
                    from .scalar_failures import demanded_error
                    return demanded_error(
                        evaluator, result, self.exclusions, side, complete_output=complete_output, page=page,
                        global_page=global_page)
            return result
        self._staged = True
        return StageEvaluator(
            snapshot, self.database, self.scalar, self.router,
            node_observer=observed,
            project_input_observer=totality,
            edge_observer=edge_observer,
            choice_scope="" if choice_scope is None else choice_scope,
            _context=context,
        ).root()
