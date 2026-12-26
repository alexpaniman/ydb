"""Evaluate logical operators over shared symbolic rows.

Evaluator owns plan traversal, subplan invocations and operator composition.
The module also exports the established row and family API. Data structures,
input construction, order, slicing and comparison live in separate modules."""

from __future__ import annotations

from collections import ChainMap
from dataclasses import dataclass, field, replace
from typing import Callable, Iterator, Literal, Mapping

from . import (
    aggregate as aggregate_kernel, construction, decimal, floating, join as join_kernel, keys as key_facts,
    ordering, smt, window as window_kernel,
)
from .analysis import AnalysisError, AnalyzedPlan, analyze_snapshot
from .comparison_proofs import FamilyComparison
from .construction import (
    MAX_ENUMERATED_SEQUENCE_ROWS, MAX_OUTCOME_ALTERNATIVES, MAX_RELATION_ROWS, MAX_RELATION_ROW_PAIRS,
    MAX_SORT_NETWORK_COMPARATORS, MAX_SORT_NETWORK_KEY_COLUMNS, MAX_SORT_NETWORK_PAYLOAD_CELLS,
)
from .cross_schedule import delayed_product, direct_unique_rhs_scan
from .database import Database, WitnessCell, WitnessRow, stored_text_value
from .errors import RelationError, RowConstructionLimit
from .family_comparison import (
    bundle_mismatch, check_bundle_choices, compare_families, family_equal, family_mismatch,
    successful_family_reachable,
)
from .integral_average import integral_average_input
from .ir import (
    Aggregate, AggregateTrait, Column, EmptySource, ExistsSubplan, Expr, Filter, InSubplan, Join, JoinKey,
    LateralApply, Limit, OuterBind, PlanNode, PointLookup, Project, ScalarSubplan, Scan, Snapshot, Sort,
    SortOrder, Subplan, UnionAll, WINDOW_FRAME_KINDS, WindowFrame, expression_columns, has_bound_body,
    plan_node_inputs,
)
from .limit import limit_family, ordered_slice_bag, slice_can_avoid
from .observation import bag_equal, compressed_rank, live_row_indices, relations_equal, sequence_equal
from .outcomes import FamilyMismatch, MismatchBranch
from .rows import (
    BoundedChoice, NodeObserver, Occurrence, Outcome, PartitionFact, Relation, RelationFamily, Row,
    combine_families, common_partition_facts, derived_occurrence, map_family, merge_choices, merge_decisions,
    single,
)
from .scalar import (
    DecimalAverageState, DecimalSumState, Encoder as ScalarEncoder, IntegralAverageCertificate,
    IntegralAverageState, Value,
)
from .sorting import merge_family, sort_family, visitation_family
from .types import BOOL, DOUBLE
from .value_transport import (
    ValueTransportError, select_scalar, validated_decimal_sum_state as _validated_decimal_sum_state,
)

__all__ = [
    "BoundedChoice", "Column", "Database", "Evaluator", "FamilyComparison", "FamilyMismatch",
    "MAX_ENUMERATED_SEQUENCE_ROWS", "MAX_OUTCOME_ALTERNATIVES", "MAX_RELATION_ROWS", "MAX_RELATION_ROW_PAIRS",
    "MAX_SORT_NETWORK_COMPARATORS", "MAX_SORT_NETWORK_KEY_COLUMNS", "MAX_SORT_NETWORK_PAYLOAD_CELLS",
    "MismatchBranch", "NodeObserver", "Occurrence", "Outcome", "PartitionFact", "Relation", "RelationError",
    "RelationFamily", "Row", "RowConstructionLimit", "SubplanFamily", "SubplanOutcome", "Value", "WitnessCell",
    "WitnessRow", "bag_equal", "bundle_mismatch", "check_bundle_choices", "combine_families", "compare_families",
    "family_equal", "family_mismatch", "limit_family", "map_family", "merge_family", "ordered_slice_bag",
    "plan_node_inputs", "relations_equal", "sequence_equal", "single", "slice_can_avoid", "sort_family",
    "successful_family_reachable", "visitation_family",
]


@dataclass(frozen=True, slots=True)
class _DirectUniqueRhs:
    """Admission tied to the exact join and provenance-checked RHS rows."""

    node: Join
    right: Relation


@dataclass(frozen=True, slots=True)
class _DelayedCrossPlan:
    """A private Cross-spine proposal; the complete Filter stays authoritative."""

    factors: tuple[str, ...]
    seed: str
    schedule: tuple[tuple[Join, tuple[JoinKey, ...]], ...]
    local_conjuncts: Mapping[str, tuple[Expr, ...]]
    columns: tuple[Column, ...]


@dataclass(frozen=True, slots=True)
class _FloatingSchedule:
    """Total reductions share a tree. Each extremum may return any tied payload."""

    merges: tuple[smt.Term, ...]
    reverse_sum: tuple[smt.Term, ...]
    choose_peer: Callable[[], smt.Term]
    independent: Mapping[str, _DistinctVisit] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class _DistinctVisit:
    source: Relation
    members: tuple[smt.Term, ...]
    schedule: _FloatingSchedule


@dataclass(frozen=True, slots=True)
class SubplanOutcome:
    """One subplan relation plus any local cardinality error."""

    outcome: Outcome
    cardinality_error: smt.Term

    def __post_init__(self) -> None:
        if self.cardinality_error.sort != smt.BOOL:
            raise ValueError("subplan cardinality error condition must be Boolean")


@dataclass(frozen=True, slots=True)
class SubplanFamily:
    """Subplan outcomes whose local cardinality error is demand-gated later."""

    outcomes: tuple[SubplanOutcome, ...]


@dataclass(frozen=True, slots=True)
class _SubplanPartial:
    """One compatible source/subplan outcome product under construction."""

    enabled: smt.Term
    relations: tuple[Relation, ...]
    inherited_errors: tuple[smt.Term, ...]
    cardinality_errors: tuple[smt.Term, ...]
    row_bindings: tuple[Mapping[str, Value], ...]
    correlated_errors: tuple[smt.Term, ...]
    decisions: tuple[tuple[str, int], ...]
    choices: tuple[BoundedChoice, ...]


@dataclass(slots=True)
class _CorrelatedPairBudget:
    """One cumulative construction budget for every correlated invocation."""

    count: int = 0

    def charge(self, count: int) -> None:
        self.count += count
        construction.require_row_pairs(
            self.count,
            "correlated subplan evaluation",
        )


@dataclass(slots=True)
class _BooleanSubplanPairBudget:
    """One cumulative construction budget for every Boolean subplan outcome."""

    count: int = 0

    def charge(self, count: int) -> None:
        self.count += count
        construction.require_row_pairs(
            self.count,
            "Boolean subplan evaluation",
        )


def _live_join_input(relation: Relation) -> Relation:
    """Erase join input slots whose presence guard is literally false."""

    indices = live_row_indices(relation.rows)
    return (
        relation
        if len(indices) == len(relation.rows)
        else Relation(
            relation.columns,
            tuple(relation.rows[index] for index in indices),
            null_safe_unique_key=relation.null_safe_unique_key,
        )
    )


def _syntactically_implies(term: smt.Term, required: smt.Term) -> bool:
    """Recognize the small guard language used by scan/task routing."""

    if term == smt.FALSE or term == required:
        return True
    if term.operation == "and":
        return any(
            _syntactically_implies(argument, required)
            for argument in term.arguments
        )
    if term.operation == "or":
        return all(
            _syntactically_implies(argument, required)
            for argument in term.arguments
        )
    return False


class Evaluator:
    def __init__(
        self,
        snapshot: Snapshot,
        database: Database,
        scalar: ScalarEncoder,
        edge_inputs: Mapping[tuple[str, int], RelationFamily] | None = None,
        node_overrides: Mapping[str, RelationFamily] | None = None,
        choice_scope: str = "logical",
        defer_pushed_limits: bool = False,
        node_observer: NodeObserver | None = None,
        outer_bindings: Mapping[str, Value] | None = None,
        _context: AnalyzedPlan | None = None,
        _correlated_pair_budget: _CorrelatedPairBudget | None = None,
        _boolean_subplan_pair_budget: _BooleanSubplanPairBudget | None = None,
        project_input_observer: NodeObserver | None = None,
        result_concats: Mapping[str, frozenset[str]] | None = None,
    ) -> None:
        self.snapshot = snapshot
        self.database = database
        self.scalar = scalar
        self.result_concats = result_concats or {}
        if _context is None:
            try:
                _context = analyze_snapshot(snapshot)
            except AnalysisError as error:
                raise RelationError(str(error)) from error
        elif _context.snapshot is not snapshot:
            raise RelationError(
                "an evaluator context may only be shared by one snapshot"
            )
        self._context = _context
        self.nodes = _context.nodes
        self.schemas = _context.schemas
        self.cache: dict[str, RelationFamily] = dict(node_overrides or {})
        self.node_overrides = frozenset((node_overrides or {}).keys())
        self.edge_inputs = edge_inputs or {}
        self.choice_scope = choice_scope
        self.defer_pushed_limits = defer_pushed_limits
        self.node_observer = node_observer
        self.project_input_observer = project_input_observer
        self.outer_bindings = outer_bindings or {}
        self.observed_nodes: set[str] = set()
        self.subplans_by_consumer = _context.subplans_by_consumer
        self.subplan_families: dict[str, SubplanFamily] = {}
        self.subplan_outer_binds = _context.subplan_outer_binds
        self._correlated_pair_budget = (
            _correlated_pair_budget
            if _correlated_pair_budget is not None
            else _CorrelatedPairBudget()
        )
        self._boolean_subplan_pair_budget = (
            _boolean_subplan_pair_budget
            if _boolean_subplan_pair_budget is not None
            else _BooleanSubplanPairBudget()
        )

    def root(self) -> RelationFamily:
        family = self.node(self.snapshot.plan.root)
        columns_by_name = {column.name: column for column in family.columns}
        output = tuple(self.snapshot.plan.output)
        return map_family(
            family,
            lambda relation: Relation(
                columns=tuple(columns_by_name[name] for name in output),
                rows=tuple(
                    Row(
                        row.present,
                        {name: row.values[name] for name in output},
                        row.occurrence,
                        row.partition_facts,
                    )
                    for row in relation.rows
                ),
                sequence=relation.sequence,
                order=_retained_order(relation.order, output),
                ordinals=relation.ordinals,
                present_prefix=relation.present_prefix,
                null_safe_unique_key=key_facts.retained_key(
                    relation.null_safe_unique_key,
                    output,
                ),
                task_partition_key=key_facts.retained_key(
                    relation.task_partition_key,
                    output,
                ),
            ),
        )

    def node(self, node_id: str) -> RelationFamily:
        if node_id not in self.cache:
            node = self.nodes[node_id]
            self.cache[node_id] = self._evaluate(node)
        family = self.cache[node_id]
        # Observation happens at the producer, before any parent can route,
        # compact, sort, limit, project, or discard its rows. This lifecycle
        # lets completed-AVG certificates remain node-local.
        if self.node_observer is not None and node_id not in self.observed_nodes:
            self.node_observer(self.choice_scope, node_id, family)
            self.observed_nodes.add(node_id)
        family = _strip_integral_average_certificates(family)
        self.cache[node_id] = family
        return family

    def _evaluate(self, node: PlanNode) -> RelationFamily:
        if isinstance(node, EmptySource):
            return single(
                Relation(
                    (),
                    (Row(smt.TRUE, {}, Occurrence("empty", node.id)),),
                )
            )

        if isinstance(node, Scan):
            source = self.database.relations[node.table]
            source_columns = {column.name: column for column in source.columns}
            columns = tuple(
                Column(mapping.output, source_columns[mapping.source].type, source_columns[mapping.source].nullable)
                for mapping in node.columns
            )

            def scan_values(row, mappings):
                values = {}
                for mapping in mappings:
                    value = row.values[mapping.source]
                    if node.storage is not None and value.type in {"String", "Utf8"}:
                        value = stored_text_value(value, node.storage)
                    values[mapping.output] = value
                return values

            rows = []
            for row in source.rows:
                values = scan_values(row, node.columns)
                present = row.present
                if node.predicate is not None:
                    predicate_values = values | scan_values(row, node.predicate_columns)
                    present = smt.and_(
                        present,
                        self.scalar.is_true(
                            self.scalar.evaluate(node.predicate, predicate_values)
                        ),
                    )
                rows.append(
                    Row(
                        present,
                        values,
                        row.occurrence,
                        row.partition_facts,
                    )
                )
            unique = None
            if self.database.logical_key_compaction:
                unique = key_facts.scan_unique_key(node, self.snapshot.table_map()[node.table])
            family = single(Relation(columns, tuple(rows), null_safe_unique_key=unique))
            if node.pushed_limit is not None and not self.defer_pushed_limits:
                raise RelationError(
                    "pushed scan limits must be evaluated per column-source task"
                )
            return family

        if isinstance(node, PointLookup):
            target = self.database.relations[node.table]
            columns = tuple(self.schemas[node.id].values())

            def lookup(probes: Relation) -> Relation:
                construction.require_rows(len(probes.rows) * len(target.rows), "point lookup candidates")
                rows = []
                for probe in probes.rows:
                    for row in target.rows:
                        equal = []
                        for key in node.keys:
                            left, right = probe.values[key.input], row.values[key.source]
                            equal.append(smt.or_(
                                smt.and_(left.is_null, right.is_null),
                                smt.and_(smt.not_(left.is_null), smt.not_(right.is_null),
                                         smt.eq(left.value, right.value)),
                            ))
                        rows.append(Row(
                            smt.and_(probe.present, row.present, *equal),
                            {column.output: row.values[column.source] for column in node.columns},
                            Occurrence("point_lookup", node.id,
                                       inputs=tuple(x for x in (probe.occurrence, row.occurrence) if x is not None)),
                            # Lookup requests return to the requesting task. The
                            # target's source partition must never gate fetching.
                            probe.partition_facts,
                        ))
                return Relation(columns, tuple(rows))

            return map_family(self._input(node.id, 0, node.input), lookup)

        if isinstance(node, OuterBind):
            value = self.outer_bindings.get(node.id)
            if value is None:
                raise RelationError(
                    f"outer_bind {node.id!r} was evaluated outside a "
                    "correlated scalar invocation"
                )
            if value.type != node.type:
                raise RelationError(
                    f"outer_bind {node.id!r} expected {node.type!r}, "
                    f"got {value.type!r}"
                )
            source = self._input(node.id, 0, node.input)
            column = Column(node.local_column, node.type, node.nullable)
            return map_family(
                source,
                # Binding one constant per invocation neither drops nor
                # duplicates rows, so every existing key remains valid.
                lambda relation: replace(
                    relation, columns=relation.columns + (column,),
                    rows=tuple(
                        Row(
                            row.present,
                            dict(row.values) | {node.local_column: value},
                            row.occurrence,
                            row.partition_facts,
                        )
                        for row in relation.rows
                    ),
                ),
            )

        if isinstance(node, Project):
            source = self._input(node.id, 0, node.input)
            effects = self._context.project_effects[node.id]
            if effects.require_totality:
                if self.project_input_observer is None:
                    raise RelationError("guarded Project needs a mandatory totality observer")
                # Observe actual routed inputs before projecting a value or
                # erasing an audited guard, including inputs across stage edges.
                self.project_input_observer(self.choice_scope, node.id, source)
            columns = self._columns(node.id)
            windows, ranks, row_windows = effects.partition_windows, effects.ranks, effects.row_windows
            required_concats = self.result_concats.get(node.id)

            def project(
                relation: Relation,
                bindings: Callable[[int, Row], Mapping[str, Value]],
                supplied_relational_values: (
                    tuple[Mapping[Expr, Value], ...] | None
                ) = None,
                *,
                failures: list[smt.Term] | None = None,
            ) -> Relation:
                relational_values = tuple(
                    dict(values) for values in (
                        supplied_relational_values
                        if supplied_relational_values is not None
                        else ({} for _row in relation.rows)
                    )
                )
                for window in windows:
                    if not window.partition_by:
                        # Every row sees the same global aggregate, including
                        # its NULL result when every input value is absent.
                        if relation.rows:
                            value = self._whole_partition_value(window, relation, relation.rows[0])
                            for values in relational_values:
                                values[window] = value
                        continue
                    pairs = len(relation.rows) ** 2
                    operation = window.kind.replace("_", " ")
                    construction.require_row_pairs(pairs, operation)
                    comparisons = pairs * len(window.partition_by)
                    # Preserve the construction budget of the original
                    # five-key AVG for arbitrarily wide partition tuples.
                    if comparisons > 5 * construction.MAX_RELATION_ROW_PAIRS:
                        raise RelationError(f"{operation} requires {comparisons} partition-key comparisons, "
                                            f"exceeding the {5 * construction.MAX_RELATION_ROW_PAIRS} comparison construction bound")
                    # Whole-partition reductions and ANSI Rank are deterministic
                    # over the same source outcome; neither can overwrite the
                    # other's relational values or skip its bound checks.
                    for values, row in zip(relational_values, relation.rows):
                        values[window] = self._whole_partition_value(window, relation, row)
                rows = []
                for row_index, row in enumerate(relation.rows):
                    values = dict(row.values) | bindings(row_index, row)
                    projected = {}
                    for projection in node.columns:
                        if required_concats and projection.output in required_concats:
                            assert failures is not None
                            value, failure = self.scalar.result_concat(projection.expression, values)
                            failures.append(smt.and_(row.present, failure))
                            projected[projection.output] = value
                            continue
                        value = self.scalar.evaluate(
                            projection.expression,
                            values,
                            relational_values[row_index],
                        )
                        projected[projection.output] = (
                            replace(value, is_null=smt.FALSE)
                            if projection.error_on_null
                            else value
                        )
                    rows.append(
                        Row(
                            row.present,
                            projected,
                            row.occurrence,
                            row.partition_facts,
                        )
                    )
                return Relation(
                    columns,
                    tuple(rows),
                    sequence=relation.sequence and not node.logical_window,
                    order=None if node.logical_window else _projected_order(relation.order, node),
                    ordinals=None if node.logical_window else relation.ordinals,
                    present_prefix=relation.present_prefix and not node.logical_window,
                    null_safe_unique_key=key_facts.projected_key(
                        relation.null_safe_unique_key,
                        node,
                    ),
                    task_partition_key=key_facts.projected_key(
                        relation.task_partition_key,
                        node,
                    ),
                )

            def project_error(relation: Relation) -> smt.Term:
                return smt.or_(
                    *(
                        smt.and_(row.present, smt.lt(smt.ONE, row.values[effects.demanded_count].value))
                        for row in relation.rows if effects.demanded_count is not None
                    ),
                    *(
                        smt.and_(
                            row.present,
                            row.values[source].is_null,
                        )
                        for row in relation.rows
                        for source in effects.null_error_sources
                    ),
                    *(
                        smt.and_(
                            row.present,
                            self.scalar.checked_concat_failure(
                                expression,
                                row.values,
                            ),
                        )
                        for row in relation.rows
                        for expression in effects.checked_concats
                    ),
                )

            if required_concats:
                # The demand proof admits no other effects at this Project.
                # Keep the error with its own source outcome, even on ties.
                assert not (effects.has_errors or effects.require_totality or windows or ranks
                            or row_windows or self.snapshot.plan.subplans)

                def result_project(outcome: Outcome) -> Outcome:
                    failures = []
                    result = project(outcome.relation, lambda _index, _row: {}, failures=failures)
                    return replace(outcome, relation=result, error=smt.or_(outcome.error, *failures))

                return RelationFamily(tuple(map(result_project, source.outcomes)))

            if ranks or row_windows:
                # Windows cannot invoke subplans themselves. Subplans below
                # this input are already represented by the same source outcome.
                outcomes: list[Outcome] = []
                for outcome_index, source_outcome in enumerate(source.outcomes):
                    if ranks:
                        (
                            windowed,
                            relational_values,
                            window_enabled,
                            window_choices,
                        ) = self._window_rank_values(
                            node,
                            source_outcome.relation,
                            ranks,
                            outcome_index,
                        )
                    else:
                        (
                            windowed,
                            relational_values,
                            window_enabled,
                            window_choices,
                        ) = self._window_rows_values(
                            node,
                            source_outcome.relation,
                            row_windows,
                            outcome_index,
                        )
                    outcomes.append(
                        Outcome(
                            smt.and_(source_outcome.enabled, window_enabled),
                            project(
                                windowed,
                                lambda _index, _row: {},
                                relational_values,
                            ),
                            smt.or_(
                                source_outcome.error,
                                (
                                    smt.FALSE
                                    if not effects.has_errors
                                    else project_error(windowed)
                                ),
                            ),
                            source_outcome.decisions,
                            merge_choices(
                                source_outcome.choices,
                                window_choices,
                            ),
                        )
                    )
                return RelationFamily(tuple(outcomes))

            return self._with_consumer_subplans(
                node.id,
                source,
                project,
                local_error=(
                    None
                    if not effects.has_errors
                    else project_error
                ),
            )

        if isinstance(node, Filter):
            return self._filter(node)

        if isinstance(node, Limit):
            return limit_family(
                self._input(node.id, 0, node.input),
                node.count,
                node.offset,
                self.scalar.script,
                f"{self.choice_scope}:limit:{node.id}",
                ensure_at_most_one=node.ensure_at_most_one,
            )

        if isinstance(node, Sort):
            family = sort_family(
                self._input(node.id, 0, node.input),
                node.order,
                self.scalar.script,
                f"{self.choice_scope}:sort:{node.id}",
                compact_prefix=(
                    node.limit is not None
                    and node.phase == "intermediate"
                ),
            )
            if node.limit is not None:
                family = limit_family(
                    family,
                    node.limit,
                    None,
                    self.scalar.script,
                    f"{self.choice_scope}:topsort:{node.id}",
                )
            return family

        if isinstance(node, Aggregate):
            if node.uses_floating_schedule:
                return self._floating_aggregate_family(node, self._input(node.id, 0, node.input))
            source = self._input(node.id, 0, node.input)
            if any(trait.function == "some" for trait in node.aggregates):
                if node.phase == "intermediate":
                    from .some_reduction import selection
                    selected = selection(self.snapshot)
                    assert selected is not None  # Checked by stage admission.
                    size = len(self.database.relations[selected.table.name].rows)
                    if selected.needs_schedule(size):
                        raise RowConstructionLimit(
                            "split SOME with nullable arguments exceeds the two-row shared order audit bound")
                # All lanes see the same visit order. Enumerate tiny bags and
                # use bounded symbolic ordinals for larger ones, as for LIMIT.
                source = ordering.as_sequence_family(source, self.scalar.script, f"{self.choice_scope}:some:{node.id}")
            if self._has_double_keys(node):
                # Choosing the returned key payload needs no permutation of
                # the whole group. Keep any SOME visitation above intact.
                return RelationFamily(tuple(self._double_outcome(node, outcome) for outcome in source.outcomes))
            return map_family(
                source,
                lambda relation: self._aggregate(node, relation),
            )

        if isinstance(node, LateralApply):
            return self._lateral_apply(node)

        if isinstance(node, Join):
            return combine_families(
                (
                    self._input(node.id, 0, node.left),
                    self._input(node.id, 1, node.right),
                ),
                lambda relations: self._join(node, relations[0], relations[1]),
            )

        if isinstance(node, UnionAll):
            sources = tuple(
                self._input(node.id, index, item.node)
                for index, item in enumerate(node.inputs)
            )
            if node.ordered:
                sources = tuple(
                    source
                    if source.sequence
                    else ordering.as_sequence_family(
                        source,
                        self.scalar.script,
                        f"{self.choice_scope}:union:{node.id}:input:{index}",
                    )
                    for index, source in enumerate(sources)
                )

            def union(relations: tuple[Relation, ...]) -> Relation:
                construction.require_rows(
                    sum(len(source.rows) for source in relations),
                    "union-all",
                )
                rows: list[Row] = []
                for input_ordinal, (item, source) in enumerate(
                    zip(node.inputs, relations)
                ):
                    for row in source.rows:
                        rows.append(
                            Row(
                                row.present,
                                {
                                    output: row.values[input_name]
                                    for output, input_name in zip(
                                        node.output, item.columns
                                    )
                                },
                                derived_occurrence(
                                    "union_all",
                                    node.id,
                                    row.occurrence,
                                    ordinal=input_ordinal,
                                ),
                                row.partition_facts,
                            )
                        )
                ordinals: tuple[smt.Term, ...] | None = None
                if node.ordered and any(
                    source.ordinals is not None for source in relations
                ):
                    ordinal_items: list[smt.Term] = []
                    prior_rows: list[Row] = []
                    for source in relations:
                        offset = smt.add(
                            *(
                                smt.ite(row.present, smt.ONE, smt.ZERO)
                                for row in prior_rows
                            )
                        )
                        ordinal_items.extend(
                            smt.add(offset, compressed_rank(source, index))
                            for index in range(len(source.rows))
                        )
                        prior_rows.extend(source.rows)
                    ordinals = tuple(ordinal_items)
                return Relation(
                    self._columns(node.id),
                    tuple(rows),
                    sequence=node.ordered,
                    ordinals=ordinals,
                )

            return combine_families(sources, union)

        raise AssertionError(f"unknown plan node {type(node).__name__}")

    def _window_rank_values(
        self,
        node: Project,
        source: Relation,
        ranks: tuple[Expr, ...],
        outcome_index: int,
    ) -> tuple[
        Relation,
        tuple[Mapping[Expr, Value], ...],
        smt.Term,
        tuple[BoundedChoice, ...],
    ]:
        """All calls on a moving frame use the same positions and membership matrix."""
        def work(expr):
            key_cost = max(1, len(expr.order_by or ())) + len(expr.partition_by or ())
            if expr.kind == "window_dense_rank":
                return 2 * key_cost
            if expr.kind in WINDOW_FRAME_KINDS:
                return key_cost + 1 + len(expr.partition_by or ())
            return key_cost

        construction.require_row_pairs(len(source.rows) ** 2 * sum(map(work, ranks)), "window rank")
        present = tuple(row.present for row in source.rows)
        relational_values: list[dict[Expr, Value]] = [{} for _ in source.rows]
        enabled, choices = smt.TRUE, ()
        numbers = members = None
        peer_ranks = {}

        def rank_values(call, partitions, *, dense=False):
            # Transported ANSI Rank calls may have separate keys.
            order = call.order_by
            spec = (call.partition_by, order, dense)
            if spec not in peer_ranks:
                keys = tuple(tuple(row.values[item.column] for item in order) for row in source.rows)
                active = (window_kernel.first_peers(present, keys, partitions, self.scalar.not_distinct)
                          if dense else present)
                peer_ranks[spec] = window_kernel.rank_values(
                    active, keys, partitions, lambda a, b: ordering.key_less(a, b, order), self.scalar.not_distinct)
            return peer_ranks[spec]

        def number_rows(call, partitions):
            order = call.order_by
            if len(source.rows) <= 1 or key_facts.covers_unique_key(
                    source, set(call.partition_by).union(k.column for k in order)):
                return rank_values(call, partitions), smt.TRUE, ()
            if not order and not call.partition_by:
                if not source.sequence:
                    raise RelationError("ROW_NUMBER without keys needs the input visitation order")
                positions = (source.ordinals if source.ordinals is not None else
                             tuple(smt.int_value(i) for i in range(len(source.rows))))
                allowed, variables = smt.TRUE, ()
            else:
                positions, variables = ordering.fresh_ordinals(
                    self.scalar.script, f"{self.choice_scope}:row_number:{node.id}:{outcome_index}", source.rows)
                # Each per-partition tie permutation extends to a global order
                # on the same keys. Ranking those positions removes gaps.
                allowed = ordering.ordinal_constraints(source.rows, positions, order or None)
            consecutive = window_kernel.rank_values(
                present, positions, partitions, smt.lt, self.scalar.not_distinct)
            return consecutive, allowed, variables

        for call in ranks:
            order = call.order_by
            assert order is not None and call.partition_by is not None
            ordering.require_order_columns(source.columns, order, "window rank")
            partitions = tuple(tuple(row.values[k] for k in call.partition_by) for row in source.rows)
            frame = call.window_frame if call.kind in WINDOW_FRAME_KINDS else None

            # Admission requires one shared definition for moving reductions
            # and ROW_NUMBER, so both see exactly the same peer permutation.
            if numbers is None and (call.kind == "window_row_number" or frame is not None and frame.unit == "rows"):
                numbers, enabled, choices = number_rows(call, partitions)

            if call.kind == "window_row_number":
                values = numbers
            elif frame is None:
                values = rank_values(call, partitions, dense=call.kind == "window_dense_rank")
            else:
                assert isinstance(frame, WindowFrame)
                if members is None:
                    if frame.uses_key_distance:
                        key, = order
                        members = window_kernel.frame_members(
                            frame, present, partitions, tuple(r.values[key.column] for r in source.rows),
                            self.scalar.not_distinct, ascending=key.ascending, nulls_first=key.nulls_first,
                            binary64=self.scalar.binary64)
                    else:
                        positions = numbers if frame.unit == "rows" else rank_values(call, partitions)
                        members = window_kernel.frame_members(
                            frame, present, partitions, positions, self.scalar.not_distinct)
                inputs = tuple(row.values[call.window_input] for row in source.rows)
                values = tuple(window_kernel.reduce_frame(
                    call.kind.removeprefix("window_frame_"), call.result_type, call.nullable,
                    inputs, selection, self.scalar.integral_integer_average,
                ) for selection in members)
            for row_values, value in zip(relational_values, values):
                row_values[call] = value
        return (
            replace(
                source,
                sequence=False,
                order=None,
                ordinals=None,
                present_prefix=False,
                null_safe_unique_key=source.null_safe_unique_key,
                task_partition_key=source.task_partition_key,
            ),
            tuple(relational_values),
            enabled,
            choices,
        )

    def _window_rows_values(
        self,
        node: Project,
        source: Relation,
        windows: tuple[Expr, ...],
        outcome_index: int,
    ) -> tuple[
        Relation,
        tuple[Mapping[Expr, Value], ...],
        smt.Term,
        tuple[BoundedChoice, ...],
    ]:
        """Evaluate q51's task-local unstable ROWS-prefix windows.

        Every transported definition lowers an independent unstable sort.
        Equal-date peers may therefore use a different permutation in each
        leaf, including the two outer MAX calls.  The Project publishes no
        downstream sequence contract.
        """

        ordered_windows = tuple(
            sorted(windows, key=lambda window: window.execution_order)
        )
        row_count = len(source.rows)
        construction_cost = len(ordered_windows) * (
            row_count * row_count + row_count * (row_count - 1) // 2
        )
        construction.require_row_pairs(construction_cost, "q51 ROWS window")
        enabled: list[smt.Term] = []
        choices: tuple[BoundedChoice, ...] = ()
        relational_values: list[dict[Expr, Value]] = [
            {} for _row in source.rows
        ]
        ordinals = None
        for window in ordered_windows:
            assert window.window_input is not None
            assert window.partition_by is not None and len(window.partition_by) == 1
            assert window.execution_order is not None
            assert window.order_by is not None and len(window.order_by) == 1
            assert window.result_type is not None
            ordering.require_order_columns(source.columns, window.order_by, "q51 ROWS window")
            partition = window.partition_by[0]
            if partition not in {column.name for column in source.columns}:
                raise RelationError(
                    f"q51 ROWS window partition column {partition!r} is unavailable"
                )
            # One native Window applies every accumulator to the same sorted
            # partition. Transported physical definitions can own independent sorts.
            if ordinals is None or not node.logical_window:
                ordinals, window_choices = ordering.fresh_ordinals(
                    self.scalar.script,
                    f"{self.choice_scope}:window_rows:{node.id}:"
                    f"{outcome_index}:{window.execution_order}:ordinal",
                    source.rows,
                )
                enabled.append(ordering.window_rows_ordinal_constraints(
                    self.scalar, source.rows, ordinals, partition, window.order_by,
                ))
                choices = merge_choices(choices, window_choices)
            values = window_kernel.rows_prefix_values(
                window.kind,
                window.result_type,
                tuple(row.values[window.window_input] for row in source.rows),
                tuple(row.present for row in source.rows),
                tuple(row.values[partition] for row in source.rows),
                ordinals,
                self.scalar.not_distinct,
            )
            for row_values, value in zip(relational_values, values):
                row_values[window] = value
        return (
            replace(
                source,
                sequence=False,
                order=None,
                ordinals=None,
                present_prefix=False,
                null_safe_unique_key=source.null_safe_unique_key,
                task_partition_key=source.task_partition_key,
            ),
            tuple(relational_values),
            smt.and_(*enabled),
            choices,
        )

    def _whole_partition_value(
        self,
        expression: Expr,
        source: Relation,
        candidate: Row,
    ) -> Value:
        assert expression.window_input is not None
        assert expression.partition_by is not None
        assert expression.result_type is not None
        assert expression.nullable is not None
        return window_kernel.whole_partition(
            expression.kind,
            expression.result_type,
            expression.nullable,
            tuple(row.values[expression.window_input] for row in source.rows),
            tuple(row.present for row in source.rows),
            tuple(
                tuple(row.values[key] for key in expression.partition_by)
                for row in source.rows
            ),
            tuple(candidate.values[key] for key in expression.partition_by),
            self.scalar.not_distinct,
            self.scalar.integral_integer_average,
        )

    def _double_outcome(self, node: Aggregate, outcome: Outcome, original: Relation | None = None) -> Outcome:
        """Allocate shared reduction trees and independent tied-payload choices."""
        size = len(outcome.relation.rows)
        totals = [t for t in node.aggregates if t.binary64_reduction and t.function in {"sum", "avg"}]
        groups = 1 if node.at_most_one_row_per_task else size
        construction.require_row_pairs(groups * len(totals) * construction.unordered_pairs(size), "Double reduction tree")
        script = self.scalar.script
        choices = []

        def choose(kind, bound):
            if bound <= 1:
                return smt.ZERO
            term = script.fresh_constant(f"{self.choice_scope}:{kind}:{node.id}:{len(choices)}", smt.INT)
            choices.append(BoundedChoice(term, bound, smt.ZERO))
            return term

        def tree(length, traits):
            merges = tuple(choose("merge", n - 1) for n in range(length, 2, -1)) if traits else ()
            reverse = ()
            if any(t.function == "sum" for t in traits):
                reverse = tuple(smt.eq(choose("reverse_sum", 2), smt.ONE) for _ in range(length - 1))
            return _FloatingSchedule(merges, reverse, lambda: choose("peer", length))

        # Ordinary reductions share the input visit. Each separate DISTINCT
        # set can choose another representative and order. When there are
        # only DISTINCT reductions, the first one can use the main visit.
        ordered = [t for t in node.aggregates if t.uses_floating_schedule]
        private = [t for t in ordered if t.distinct]
        if len(private) == len(ordered):
            private = private[1:]
        independent = {}
        for trait in private:
            assert original is not None
            visit = self._distinct_visit(node, trait, original)
            outcome = replace(outcome, enabled=smt.and_(outcome.enabled, visit.enabled),
                              choices=merge_choices(outcome.choices, visit.choices))
            members = self._distinct_group_members(replace(node, aggregates=(trait,)), visit.relation)
            lane = tree(len(visit.relation.rows), (trait,) if trait in totals else ())
            independent[trait.output] = _DistinctVisit(visit.relation, members[trait.input], lane)
        main = tree(size, [t for t in totals if t.output not in independent])
        schedule = replace(main, independent=independent)
        if node.may_flush:
            outcome = self._floating_partials(node, outcome, schedule)
        else:
            outcome = replace(outcome, relation=self._aggregate(node, outcome.relation, schedule))
        script.register_quantified_choices((c.term, c.bound) for c in choices)
        # The outcome audit adds each registered range exactly once, as
        # for the preceding visitation ranks.
        return replace(outcome, choices=merge_choices(outcome.choices, tuple(choices)))

    def _distinct_visit(self, node: Aggregate, trait: AggregateTrait, source: Relation) -> Outcome:
        # Permute the original rows, never another arm's symbolic permutation.
        # Only the grouping keys and this argument enter the sorting network.
        fields = {*node.keys, trait.input}
        columns = tuple(c for c in source.columns if c.name in fields)
        rows = tuple(Row(r.present, {c.name: r.values[c.name] for c in columns}) for r in source.rows)
        family = RelationFamily((Outcome(smt.TRUE, Relation(columns, rows), smt.FALSE),))
        scope = f"{self.choice_scope}:distinct:{node.id}:{trait.output}"
        visit, = visitation_family(family, self.scalar.script, scope).outcomes
        return visit

    @staticmethod
    def _pad_average_states(relation: Relation, traits: tuple[AggregateTrait, ...]) -> Relation:
        """Give NULL pads the same tuple layout as real partials before permutation.

        Permute the NULL flag with the tuple. The final reduction excludes
        that row before reading any state, including the integer extrema.
        """
        empty_double = floating.AverageState(floating.ZERO, smt.ZERO)
        empty_integer = IntegralAverageState(count=smt.ZERO, minimum=smt.ZERO, maximum=smt.ZERO,
                                            count_bound=0, total=smt.ZERO, positive_total=smt.ZERO)
        rows = []
        for row in relation.rows:
            values = dict(row.values)
            for trait in traits:
                v = values[trait.input]
                if v.is_null == smt.TRUE and v.binary64_state is None and v.average_metadata is None:
                    values[trait.input] = (replace(v, binary64_state=empty_double) if trait.binary64_average
                                           else replace(v, average_metadata=empty_integer))
                elif trait.binary64_average:
                    if not isinstance(v.binary64_state, floating.AverageState):
                        raise RelationError("missing Double AVG state on a non-padding input")
                elif not isinstance(v.average_metadata, IntegralAverageState):
                    raise RelationError("missing integral AVG state on a non-padding input")
            rows.append(replace(row, values=values))
        return replace(relation, rows=tuple(rows))

    def _floating_aggregate_family(self, node: Aggregate, source: RelationFamily) -> RelationFamily:
        """Share visitation and flush epochs within each aggregate arm.

        Numeric-limit DqHashCombine may flush its whole group map repeatedly.
        Every such run is a nondecreasing segmentation of its visitation; one
        row per (SQL key, epoch) carries that partial state. The direct final
        DqHashAggregate emits one state per key, including when it spills.
        Extra segmentations/orders only strengthen the universal obligation.
        """
        if self.scalar.binary64 is None:
            raise RelationError("floating reductions require explicit binary64 problem semantics")
        if node.phase == "final":
            padded = tuple(t for t in node.aggregates if t.binary64_average or integral_average_input(t))
            if padded:
                source = map_family(source, lambda r: self._pad_average_states(r, padded))
        # A DISTINCT set has no input ordering. Visiting an arbitrary
        # permutation and keeping the first occurrence of each class can
        # realize every representative and every order of representatives.
        if source.sequence and all(t.distinct for t in node.aggregates if t.uses_floating_schedule):
            source = map_family(source, lambda r: Relation(r.columns, r.rows))
        original = source
        source = visitation_family(source, self.scalar.script, f"{self.choice_scope}:visit:{node.id}")
        return RelationFamily(tuple(self._double_outcome(node, visit, raw.relation)
                                    for visit, raw in zip(source.outcomes, original.outcomes, strict=True)))

    def _floating_partials(self, node: Aggregate, outcome: Outcome, schedule: _FloatingSchedule) -> Outcome:
        """Compute each flush segment separately, then remove the private epoch key."""
        epoch_name = "$binary64_flush_epoch"
        while any(column.name == epoch_name for column in outcome.relation.columns):
            epoch_name += ":"
        count = len(outcome.relation.rows)
        choices = tuple(BoundedChoice(
            self.scalar.script.fresh_constant(f"{self.choice_scope}:flush:{node.id}:{i}", smt.INT), count,
        ) for i in range(count))
        self.scalar.script.register_quantified_choices((choice.term, choice.bound) for choice in choices)
        epochs = tuple(choice.term for choice in choices)
        domain = smt.and_(
            *(smt.and_(smt.not_(smt.lt(epoch, smt.ZERO)), smt.lt(epoch, smt.int_value(count))) for epoch in epochs),
            *(smt.not_(smt.lt(b, a)) for a, b in zip(epochs, epochs[1:])),
        )
        segmented = Relation(
            outcome.relation.columns + (Column(epoch_name, "Uint64", False),),
            tuple(replace(row, values={**row.values, epoch_name: Value("Uint64", smt.FALSE, epoch)})
                  for row, epoch in zip(outcome.relation.rows, epochs)),
        )
        rows = self._grouped_aggregate_rows(replace(node, keys=node.keys + (epoch_name,)), segmented, schedule)
        relation = Relation(self._columns(node.id), tuple(replace(
            row, values={name: value for name, value in row.values.items() if name != epoch_name},
        ) for row in rows))
        return replace(outcome, enabled=smt.and_(outcome.enabled, domain), relation=relation,
                       choices=merge_choices(outcome.choices, choices))

    def _aggregate(self, node: Aggregate, source: Relation, schedule: _FloatingSchedule | None = None) -> Relation:
        # Admission checks all functions and requires keys for DistinctAll.
        if node.keys:
            rows = self._grouped_aggregate_rows(node, source, schedule)
        else:
            matches = tuple(row.present for row in source.rows)
            present = smt.or_(*matches) if node.phase == "intermediate" else smt.TRUE
            rows = (
                Row(
                    present,
                    self._aggregate_values(node, source, matches, None, schedule=schedule),
                    Occurrence("aggregate", node.id),
                    (
                        common_partition_facts(source.rows)
                        if node.phase == "intermediate"
                        else frozenset()
                    ),
                ),
            )
        return Relation(
            self._columns(node.id),
            rows,
            null_safe_unique_key=key_facts.aggregate_unique_key(node),
            task_partition_key=key_facts.aggregate_partition_key(
                node,
                source.task_partition_key,
            ),
        )

    def _distinct_group_members(self, node: Aggregate, source: Relation,
                                schedule: _FloatingSchedule | None = None) -> dict[str, tuple[smt.Term, ...]]:
        """Mark the first present non-NULL (group keys, argument) occurrence per input."""
        inputs = sorted({t.input for t in node.aggregates if t.distinct
                         and (schedule is None or t.output not in schedule.independent)})
        if not inputs:
            return {}
        rows = source.rows
        construction.require_row_pairs(len(inputs) * construction.unordered_pairs(len(rows)), "grouped distinct aggregate")
        members = {}
        for name in inputs:
            present = tuple(smt.and_(row.present, smt.not_(row.values[name].is_null)) for row in rows)
            first = []
            for index, row in enumerate(rows):
                earlier = (smt.and_(present[j], self._same_group(node, row, rows[j]),
                                    self.scalar.aggregate_equal(row.values[name], rows[j].values[name]))
                           for j in range(index))
                first.append(smt.and_(present[index], smt.not_(smt.or_(*earlier))))
            members[name] = tuple(first)
        return members

    def _grouped_aggregate_rows(
        self,
        node: Aggregate,
        source: Relation,
        schedule: _FloatingSchedule | None = None,
    ) -> tuple[Row, ...]:
        row_count = len(source.rows)
        directional_pair_count = row_count * row_count
        classes = _aggregate_key_classes(node.keys, source.rows)
        class_count = len(classes)
        class_memberships = class_count * row_count
        class_comparisons = class_count * (class_count + 1) // 2
        class_pair_count = class_memberships + class_comparisons
        classes_fit = (
            class_memberships <= construction.MAX_RELATION_ROW_PAIRS
            and class_comparisons <= construction.MAX_RELATION_ROW_PAIRS
        )
        classes_cheaper = class_pair_count < directional_pair_count
        # Above the directional cap, classes are an exact way to stay within
        # the audit bound. Below it, change representation only when they
        # strictly reduce the audited pair construction.
        use_classes = (
            class_count < row_count
            and classes_fit
            and (
                directional_pair_count > construction.MAX_RELATION_ROW_PAIRS
                or classes_cheaper
            )
        )
        if use_classes:
            construction.require_row_pairs(
                class_memberships,
                "grouped aggregate class membership",
            )
            construction.require_row_pairs(
                class_comparisons,
                "grouped aggregate class comparison",
            )
            return self._shared_grouped_aggregate_rows(node, source, classes, schedule)

        if directional_pair_count <= construction.MAX_RELATION_ROW_PAIRS:
            construction.require_row_pairs(
                directional_pair_count,
                "grouped aggregate",
            )
            distinct_members = self._distinct_group_members(node, source, schedule)
            rows: list[Row] = []
            for index, candidate in enumerate(source.rows):
                matches = tuple(
                    smt.and_(row.present, self._same_group(node, candidate, row))
                    for row in source.rows
                )
                earlier = matches[:index]
                rows.append(
                    Row(
                        smt.and_(
                            candidate.present,
                            smt.not_(smt.or_(*earlier)),
                        ),
                        self._aggregate_values(node, source, matches, candidate, distinct_members, schedule),
                        derived_occurrence(
                            "aggregate",
                            node.id,
                            candidate.occurrence,
                        ),
                        candidate.partition_facts,
                    )
                )
            return tuple(rows)

        construction.require_row_pairs(
            row_count * (row_count + 1) // 2,
            "grouped aggregate",
        )
        return self._shared_grouped_aggregate_rows(
            node,
            source,
            tuple((index,) for index in range(row_count)),
            schedule,
        )

    def _shared_grouped_aggregate_rows(
        self,
        node: Aggregate,
        source: Relation,
        classes: tuple[tuple[int, ...], ...],
        schedule: _FloatingSchedule | None = None,
    ) -> tuple[Row, ...]:
        representatives = tuple(
            source.rows[members[0]]
            for members in classes
        )
        # The classes partition all source indices.  Aggregate membership still
        # ranges over the original rows so duplicate bag occurrences survive.
        source_classes = [0] * len(source.rows)
        for class_index, members in enumerate(classes):
            for source_index in members:
                source_classes[source_index] = class_index

        # Null-safe equality is symmetric, but row presence is not. Share one
        # composite group-key comparison per unordered candidate-class pair.
        same_groups = {
            (left_index, right_index): self._same_group(
                node,
                representatives[left_index],
                representatives[right_index],
            )
            for left_index in range(len(classes))
            for right_index in range(left_index, len(classes))
        }

        def same_group(left_index: int, right_index: int) -> smt.Term:
            pair = (
                (left_index, right_index)
                if left_index <= right_index
                else (right_index, left_index)
            )
            return same_groups[pair]

        class_presence = tuple(
            smt.or_(*(source.rows[index].present for index in members))
            for members in classes
        )
        rows: list[Row] = []
        distinct_members = self._distinct_group_members(node, source, schedule)
        for class_index, members in enumerate(classes):
            candidate = representatives[class_index]
            matches = tuple(
                smt.and_(
                    row.present,
                    same_group(class_index, source_classes[source_index]),
                )
                for source_index, row in enumerate(source.rows)
            )
            earlier = tuple(
                (
                    matches[earlier_members[0]]
                    if len(earlier_members) == 1
                    else smt.and_(
                        class_presence[earlier_index],
                        same_group(class_index, earlier_index),
                    )
                )
                for earlier_index, earlier_members in enumerate(
                    classes[:class_index]
                )
            )
            member_rows = tuple(source.rows[index] for index in members)
            rows.append(
                Row(
                    smt.and_(
                        class_presence[class_index],
                        smt.not_(smt.or_(*earlier)),
                    ),
                    self._aggregate_values(node, source, matches, candidate, distinct_members, schedule),
                    (
                        derived_occurrence(
                            "aggregate",
                            node.id,
                            candidate.occurrence,
                        )
                        if len(members) == 1
                        else None
                    ),
                    common_partition_facts(member_rows),
                )
            )
        return tuple(rows)

    def _has_double_keys(self, node: Aggregate) -> bool:
        return any(self.schemas[node.input][k].type == DOUBLE for k in node.keys)

    def _group_keys(
        self, node: Aggregate, source: Relation, matches: tuple[smt.Term, ...],
        candidate: Row | None, schedule: _FloatingSchedule | None,
    ) -> dict[str, Value]:
        if candidate is None:
            return {}
        keys = {key: candidate.values[key] for key in node.keys}
        # A physical combiner may have added a flush epoch to the keys.
        # The evaluated row includes that private field, the input schema does not.
        floating_keys = tuple(name for name, value in keys.items() if value.type == DOUBLE)
        if not floating_keys or len(source.rows) < 2:
            return keys
        if schedule is None:
            raise RelationError("Double group keys require a choice of representative")
        # The candidate carries the bits of a member whenever this group
        # is emitted. A nonmember choice falls back to those bits. Use
        # one index for the tuple to keep multiple key fields correlated.
        preferred = None
        for i, (row, match) in enumerate(zip(source.rows, matches)):
            if (match == smt.FALSE or row is candidate
                    or all(row.values[k].value == candidate.values[k].value for k in floating_keys)):
                continue
            if preferred is None:
                preferred = schedule.choose_peer()
            take = smt.and_(match, smt.eq(preferred, smt.int_value(i)))
            for key in floating_keys:
                value = keys[key]
                keys[key] = Value(DOUBLE, value.is_null, smt.ite(take, row.values[key].value, value.value))
        return keys

    def _aggregate_values(
        self,
        node: Aggregate,
        source: Relation,
        matches: tuple[smt.Term, ...],
        candidate: Row | None,
        distinct_members: dict[str, tuple[smt.Term, ...]] | None = None,
        schedule: _FloatingSchedule | None = None,
    ) -> dict[str, Value]:
        values = self._group_keys(node, source, matches, candidate, schedule)
        if node.distinct_all:
            if candidate is None:
                raise RelationError("DistinctAll requires a group representative")
            return {
                trait.output: values[trait.input]
                for trait in node.aggregates
            }
        # Equal ordinary floating traits share membership, visitation and grouping of
        # additions. Reuse their entire fold across output aliases.
        floating_values: dict[AggregateTrait, Value] = {}
        for trait in node.aggregates:
            if schedule is not None and trait.output in schedule.independent:
                visit = schedule.independent[trait.output]
                guards = visit.members
                if candidate is not None:
                    guards = tuple(smt.and_(included, self._same_group(node, candidate, row))
                                   for included, row in zip(guards, visit.source.rows, strict=True))
                values[trait.output] = self._aggregate_value(
                    node, trait, visit.source, guards, guards, visit.schedule)
                continue
            ordered = (trait.function == "stddev_samp" or
                       trait.binary64_reduction and trait.function in {"sum", "avg"})
            signature = replace(trait, output="") if ordered and not trait.distinct else None
            if signature is not None and signature in floating_values:
                values[trait.output] = floating_values[signature]
                continue
            if trait.distinct and distinct_members is not None:
                # A group still exists when all of its aggregate arguments are NULL.
                # Apply the shared first-occurrence mask only to this trait.
                guards = tuple(smt.and_(match, first) for match, first in zip(matches, distinct_members[trait.input]))
            else:
                guards = None
            values[trait.output] = self._aggregate_value(node, trait, source, matches, guards, schedule)
            if signature is not None:
                floating_values[signature] = values[trait.output]
        return values

    def _aggregate_value(
        self,
        node: Aggregate,
        trait: AggregateTrait,
        source: Relation,
        matches: tuple[smt.Term, ...],
        non_null: tuple[smt.Term, ...] | None = None,
        schedule: _FloatingSchedule | None = None,
    ) -> Value:
        values = tuple(row.values[trait.input] for row in source.rows)
        if non_null is None:
            if trait.distinct:
                construction.require_row_pairs(construction.unordered_pairs(len(source.rows)), "distinct aggregate")
            non_null = aggregate_kernel.non_null_membership(
                values, matches, distinct=trait.distinct, equal=self.scalar.aggregate_equal,
            )
        if trait.uses_floating_schedule:
            if self.scalar.binary64 is None:
                raise RelationError("floating reductions require explicit binary64 problem semantics")
            if trait.function == "stddev_samp":
                return aggregate_kernel.variance_value(trait, node.phase, values, non_null, self.scalar.binary64)
            final_mean = node.phase == "final" and trait.binary64_average
            if schedule is None or any(v.type != DOUBLE or v.average_metadata is not None
                                       or (v.binary64_state is not None and not final_mean) for v in values):
                raise RelationError("Double reduction requires scheduled Double inputs")
            if trait.function in {"min", "max"}:
                return aggregate_kernel.binary64_extremum(trait, values, non_null, schedule.choose_peer())
            reverse = schedule.reverse_sum if trait.function == "sum" else ()
            return aggregate_kernel.binary64_total(trait, values, non_null, self.scalar.binary64, schedule.merges,
                                                   reverse, phase=node.phase)
        if trait.function == "some":
            return aggregate_kernel.some(trait, values, non_null, source.ordinals)
        if (
            trait.function == "sum"
            and decimal.is_type(trait.output_type)
            and (node.id, trait.output) in self._context.decimal_sum_state_consumers
        ):
            combined = self._combined_decimal_sum_value(trait, source, matches)
            if combined is not None:
                return combined
        return aggregate_kernel.reduce(
            trait,
            node.phase,
            values,
            non_null,
            integral_average=self.scalar.integral_integer_average,
            carry_sum_state=(
                (node.id, trait.output) in self._context.decimal_sum_state_producers
            ),
        )

    def _combined_decimal_sum_value(
        self,
        trait: AggregateTrait,
        source: Relation,
        matches: tuple[smt.Term, ...],
    ) -> Value | None:
        """Admit a complete matching set of private partial SUM states."""

        input_column = next(
            column for column in source.columns if column.name == trait.input
        )
        guarded_states: list[tuple[smt.Term, DecimalSumState]] = []
        for match, row in zip(matches, source.rows):
            if row.present == smt.FALSE:
                continue
            value = row.values[trait.input]
            state = _validated_decimal_sum_state(value, input_column.nullable)
            if state is None or state.sum_type != trait.output_type:
                return None
            non_null = smt.and_(match, smt.not_(value.is_null))
            if non_null != smt.FALSE:
                guarded_states.append((non_null, state))
        return aggregate_kernel.try_combine_decimal_sum(
            tuple(guarded_states), trait.output_type, trait.output_nullable,
        )

    def _same_group(self, node: Aggregate, left: Row, right: Row) -> smt.Term:
        return smt.and_(
            *(
                self.scalar.same_group(left.values[key], right.values[key])
                for key in node.keys
            )
        )

    def _input(self, parent: str, ordinal: int, child: str) -> RelationFamily:
        key = (parent, ordinal)
        return self.edge_inputs[key] if key in self.edge_inputs else self.node(child)

    def _filter(
        self,
        node: Filter,
        *,
        encoding: Literal["auto", "baseline", "factored"] = "auto",
    ) -> RelationFamily:
        """Apply the whole SQL predicate after selecting an exact input encoding."""

        if encoding not in {"auto", "baseline", "factored"}:
            raise RelationError(f"unknown Filter encoding {encoding!r}")
        source = None if encoding == "baseline" else self._factor_delayed_cross_filter(node)
        if source is None:
            if encoding == "factored":
                raise RelationError("factored Filter requires an admitted private Cross spine")
            source = self._input(node.id, 0, node.input)

        def retain(relation: Relation, bindings: Callable[[int, Row], Mapping[str, Value]]) -> Relation:
            # Filtering keeps payload, order, provenance, and key certificates.
            # It can introduce holes, so a compact present prefix is no longer known.
            return replace(relation, rows=tuple(
                replace(row, present=smt.and_(row.present, self.scalar.is_true(
                    self.scalar.evaluate(node.predicate, dict(row.values) | bindings(index, row)),
                )))
                for index, row in enumerate(relation.rows)
            ), present_prefix=False)

        return self._with_consumer_subplans(node.id, source, retain)

    def _plan_delayed_cross_filter(
        self,
        node: Filter,
    ) -> _DelayedCrossPlan | None:
        """Admit and schedule a private spine without evaluating or pruning rows."""

        product = delayed_product(self._context, node)
        if product is None or (node.id, 0) in self.edge_inputs:
            return None
        # A cached join can be a caller override or an already observed
        # producer. Its original cross meaning must win.
        if any(j.id in self.cache or (j.id, 0) in self.edge_inputs or (j.id, 1) in self.edge_inputs
               for j in product.spine):
            return None
        factors = product.factors
        if not self.node_overrides.isdisjoint(factors):
            return None
        scheduled_seed, schedule = product.schedule(self._context)
        local_conjuncts = self._factor_local_conjuncts(factors, product.conjuncts)
        has_keys = any(keys for _join, keys in schedule)
        if not has_keys and not any(local_conjuncts.values()):
            return None
        return _DelayedCrossPlan(
            factors, scheduled_seed, schedule, local_conjuncts, self._columns(node.input),
        )

    def _factor_delayed_cross_filter(self, node: Filter) -> RelationFamily | None:
        """Execute an admitted proposal; unresolved predicates are never assumed.

        Pruning removes only syntactically rejected rows. A key promotion is
        used only after checking the evaluated RHS's exact scan provenance.
        Neither step replaces the complete Filter applied by `_filter`.
        """

        plan = self._plan_delayed_cross_filter(node)
        if plan is None:
            return None
        factors, local_conjuncts = plan.factors, plan.local_conjuncts

        factor_sources = {
            factor: self.node(factor)
            for factor in factors
        }
        pruning_work = sum(
            len(outcome.relation.rows) * len(local_conjuncts[factor])
            for factor, family in factor_sources.items()
            for outcome in family.outcomes
        )
        pruned = False
        if pruning_work <= construction.MAX_RELATION_ROW_PAIRS:
            for factor in factors:
                filtered, factor_pruned = (
                    self._prune_statically_rejected_factor_rows(
                        factor_sources[factor],
                        local_conjuncts[factor],
                    )
                )
                factor_sources[factor] = filtered
                pruned |= factor_pruned
        if not any(keys for _join, keys in plan.schedule) and not pruned:
            return None

        source = factor_sources[plan.seed]
        for original, keys in plan.schedule:
            right = factor_sources[original.right]

            def join_relations(
                relations: tuple[Relation, ...],
                original: Join = original,
                keys: tuple[JoinKey, ...] = keys,
            ) -> Relation:
                return self._join_scheduled_cross(
                    original,
                    keys,
                    relations[0],
                    relations[1],
                )

            source = combine_families(
                (source, right),
                join_relations,
            )
        columns = plan.columns
        return map_family(
            source,
            lambda relation: replace(
                relation,
                columns=columns,
                rows=tuple(
                    replace(
                        row,
                        values={
                            column.name: row.values[column.name]
                            for column in columns
                        },
                    )
                    for row in relation.rows
                ),
                null_safe_unique_key=None,
                task_partition_key=None,
            ),
        )

    def _factor_local_conjuncts(
        self,
        factors: tuple[str, ...],
        conjuncts: tuple[Expr, ...],
    ) -> dict[str, tuple[Expr, ...]]:
        result: dict[str, list[Expr]] = {
            factor: []
            for factor in factors
        }
        factor_columns = {
            factor: frozenset(self.schemas[factor])
            for factor in factors
        }
        for conjunct in conjuncts:
            columns = expression_columns(conjunct)
            if not columns:
                continue
            owners = tuple(
                factor
                for factor in factors
                if columns <= factor_columns[factor]
            )
            if len(owners) == 1:
                result[owners[0]].append(conjunct)
        return {
            factor: tuple(expressions)
            for factor, expressions in result.items()
        }

    def _prune_statically_rejected_factor_rows(
        self,
        source: RelationFamily,
        conjuncts: tuple[Expr, ...],
    ) -> tuple[RelationFamily, bool]:
        if not conjuncts:
            return source, False

        changed = False

        def prune(relation: Relation) -> Relation:
            nonlocal changed
            indices = tuple(
                index
                for index, row in enumerate(relation.rows)
                if not any(
                    smt.and_(
                        row.present,
                        self.scalar.is_true(
                            self.scalar.evaluate(conjunct, row.values)
                        ),
                    )
                    == smt.FALSE
                    for conjunct in conjuncts
                )
            )
            if len(indices) == len(relation.rows):
                return relation
            changed = True
            # Filtering out impossible positions preserves sequence and order;
            # ordinal metadata remains aligned by taking the same indices.
            return replace(
                relation,
                rows=tuple(relation.rows[index] for index in indices),
                ordinals=(
                    None
                    if relation.ordinals is None
                    else tuple(relation.ordinals[index] for index in indices)
                ),
                null_safe_unique_key=relation.null_safe_unique_key,
                task_partition_key=relation.task_partition_key,
            )

        return map_family(source, prune), changed

    def _join_scheduled_cross(
        self,
        original: Join,
        keys: tuple[JoinKey, ...],
        left: Relation,
        right: Relation,
    ) -> Relation:
        columns = left.columns + right.columns
        normalized = replace(original, kind="inner", keys=keys)
        left_schema = {
            column.name: column
            for column in left.columns
        }
        if keys and self._admit_direct_unique_rhs(
            normalized,
            right,
            left_schema=left_schema,
        ) is not None:
            return self._join(
                normalized,
                left,
                right,
                output_columns=columns,
                compact_left_schema=left_schema,
                # The schedule fixed the driving prefix. Propagated keys
                # may differ from the storage key that justified this lookup.
                encoding="compact",
            )
        return self._join(
            original,
            left,
            right,
            output_columns=columns,
        )

    def _with_consumer_subplans(
        self,
        node_id: str,
        source: RelationFamily,
        transform: Callable[
            [Relation, Callable[[int, Row], Mapping[str, Value]]],
            Relation,
        ],
        local_error: Callable[[Relation], smt.Term] | None = None,
    ) -> RelationFamily:
        subplans = self.subplans_by_consumer.get(node_id, ())
        if not subplans:
            if local_error is not None:
                return RelationFamily(
                    tuple(
                        Outcome(
                            outcome.enabled,
                            transform(
                                outcome.relation,
                                lambda _index, _row: {},
                            ),
                            smt.or_(
                                outcome.error,
                                local_error(outcome.relation),
                            ),
                            outcome.decisions,
                            outcome.choices,
                        )
                        for outcome in source.outcomes
                    )
                )
            return map_family(
                source,
                lambda relation: transform(
                    relation,
                    lambda _index, _row: {},
                ),
            )

        bound_subplans = tuple(subplan for subplan in subplans if has_bound_body(subplan))
        # These roots are closed and may be shared across outer rows.  An
        # EXISTS predicate can still correlate the shared root with each row.
        closed_subplans = tuple(
            subplan
            for subplan in subplans
            if subplan not in bound_subplans
        )
        binding_families: list[SubplanFamily] = []
        for subplan in closed_subplans:
            family = self.subplan_families.get(subplan.binding)
            if family is None:
                family = self._evaluate_subplan(subplan)
                self.subplan_families[subplan.binding] = family
            binding_families.append(family)

        partials: list[_SubplanPartial] = []
        for outer_outcome_index, outcome in enumerate(source.outcomes):
            row_bindings: list[dict[str, Value]] = [
                {} for _row in outcome.relation.rows
            ]
            correlated_errors: list[smt.Term] = []
            enabled = [outcome.enabled]
            choices = []
            for subplan in bound_subplans:
                invocations = self._evaluate_bound_subplan_rows(
                    subplan,
                    outcome.relation,
                    outer_outcome_index,
                    outcome.enabled,
                )
                for row_index, (value, possible, error, local_choices) in enumerate(invocations):
                    row_bindings[row_index][subplan.binding] = value
                    enabled.append(possible)
                    correlated_errors.append(error)
                    choices.extend(local_choices)
            partials.append(
                _SubplanPartial(
                    enabled=smt.and_(*enabled),
                    relations=(outcome.relation,),
                    inherited_errors=(outcome.error,),
                    cardinality_errors=(),
                    row_bindings=tuple(row_bindings),
                    correlated_errors=tuple(correlated_errors),
                    decisions=outcome.decisions,
                    choices=merge_choices(outcome.choices, tuple(choices)),
                )
            )

        for binding_family in binding_families:
            expanded: list[_SubplanPartial] = []
            for partial in partials:
                for subplan_outcome in binding_family.outcomes:
                    outcome = subplan_outcome.outcome
                    merged = merge_decisions(
                        partial.decisions,
                        outcome.decisions,
                    )
                    if merged is None:
                        continue
                    expanded.append(
                        _SubplanPartial(
                            enabled=smt.and_(
                                partial.enabled,
                                outcome.enabled,
                            ),
                            relations=partial.relations
                            + (outcome.relation,),
                            inherited_errors=partial.inherited_errors
                            + (outcome.error,),
                            cardinality_errors=partial.cardinality_errors
                            + (subplan_outcome.cardinality_error,),
                            row_bindings=partial.row_bindings,
                            correlated_errors=partial.correlated_errors,
                            decisions=merged,
                            choices=merge_choices(
                                partial.choices,
                                outcome.choices,
                            ),
                        )
                    )
                    if len(expanded) > construction.MAX_OUTCOME_ALTERNATIVES:
                        raise RelationError(
                            "subplan outcome product exceeds "
                            f"the {construction.MAX_OUTCOME_ALTERNATIVES} alternative audit bound"
                        )
            partials = expanded
        if not partials:
            raise RelationError("subplan binding family has no compatible outcomes")

        outcomes: list[Outcome] = []
        for partial in partials:
            membership_pairs = sum(
                len(partial.relations[0].rows)
                * len(partial.relations[index].rows)
                for index, subplan in enumerate(
                    closed_subplans,
                    start=1,
                )
                if isinstance(subplan, (ExistsSubplan, InSubplan))
            )
            self._boolean_subplan_pair_budget.charge(
                membership_pairs,
            )

            def bindings(row_index: int, row: Row) -> Mapping[str, Value]:
                values = {
                    subplan.binding: self._subplan_value(
                        subplan,
                        row,
                        partial.relations[index],
                    )
                    for index, subplan in enumerate(
                        closed_subplans,
                        start=1,
                    )
                }
                values.update(partial.row_bindings[row_index])
                return values

            # An uncorrelated binding's local cardinality check is demanded by
            # any consumer row, including through a dead expression branch.
            # Its inherited errors remain eager. Correlated invocation errors
            # above are already gated by their particular outer row.
            demanded = smt.or_(
                *(row.present for row in partial.relations[0].rows)
            )
            outcomes.append(
                Outcome(
                    partial.enabled,
                    transform(partial.relations[0], bindings),
                    smt.or_(
                        *partial.inherited_errors,
                        *partial.correlated_errors,
                        *(
                            smt.and_(demanded, error)
                            for error in partial.cardinality_errors
                        ),
                        *(
                            (local_error(partial.relations[0]),)
                            if local_error is not None
                            else ()
                        ),
                    ),
                    partial.decisions,
                    partial.choices,
                )
            )
        return RelationFamily(
            tuple(outcomes),
        )

    def _evaluate_subplan(
        self,
        subplan: Subplan,
    ) -> SubplanFamily:
        if isinstance(subplan, ScalarSubplan):
            if subplan.dependencies:
                raise RelationError(
                    "a correlated scalar subplan must be evaluated per outer row"
                )
            return self._evaluate_scalar_subplan(subplan)
        assert isinstance(subplan, (ExistsSubplan, InSubplan))
        return SubplanFamily(
            tuple(
                SubplanOutcome(outcome, smt.FALSE)
                for outcome in self.node(subplan.root).outcomes
            )
        )

    def _subplan_value(
        self,
        subplan: Subplan,
        outer_row: Row,
        relation: Relation,
    ) -> Value:
        if isinstance(subplan, ScalarSubplan):
            return relation.rows[0].values[subplan.binding]
        assert isinstance(subplan, (ExistsSubplan, InSubplan))
        matches = []
        unknowns = []
        captures = {name: outer_row.values[name] for name in subplan.dependencies}
        for inner_row in relation.rows:
            match = inner_row.present
            if subplan.predicate is not None:
                scope = ChainMap(inner_row.values, captures)
                match = smt.and_(
                    match,
                    self.scalar.is_true(
                        self.scalar.evaluate(
                            subplan.predicate,
                            scope,
                        )
                    ),
                )
            if isinstance(subplan, InSubplan):
                outer_value = outer_row.values[subplan.lookup.column]
                inner_value = (inner_row.values[subplan.output.column] if subplan.element is None
                               else self.scalar.evaluate(subplan.element, scope))
                if subplan.nullable:
                    unknowns.append(smt.and_(match, smt.or_(outer_value.is_null, inner_value.is_null)))
                match = smt.and_(
                    match,
                    smt.not_(outer_value.is_null),
                    smt.not_(inner_value.is_null),
                    smt.eq(outer_value.value, inner_value.value),
                )
            matches.append(match)
        matched = smt.or_(*matches)
        return Value("Bool", smt.and_(smt.not_(matched), smt.or_(*unknowns)), matched)

    def _lateral_apply(self, node: LateralApply) -> RelationFamily:
        left = self._input(node.id, 0, node.left)
        columns = tuple(self.schemas[node.id].values())
        output = []

        def child(scope, guard, overrides, bindings):
            return Evaluator(
                self.snapshot, self.database, self.scalar, node_overrides=overrides,
                choice_scope=f"{self.choice_scope}:lateral:{node.id}:{scope}", outer_bindings=bindings,
                node_observer=self._invocation_observer(self.node_observer, guard),
                project_input_observer=self._invocation_observer(self.project_input_observer, guard),
                _context=self._context, _correlated_pair_budget=self._correlated_pair_budget,
                _boolean_subplan_pair_budget=self._boolean_subplan_pair_budget,
            )

        demanded = smt.or_(*(smt.and_(o.enabled, r.present) for o in left.outcomes for r in o.relation.rows))
        shared = {}
        if demanded != smt.FALSE:
            closed = child("closed", demanded, {}, {})
            for frontier in self._context.lateral_closed_inputs[node.id]:
                family = closed.node(frontier)
                if (len(family.outcomes) != 1 or family.outcomes[0].enabled != smt.TRUE
                        or family.outcomes[0].decisions or family.outcomes[0].choices):
                    raise RelationError("dependent join closed input has shared relational choices")
                shared[frontier] = family
        work_per_row = max(1, sum(len(f.outcomes[0].relation.rows) for f in shared.values()))
        for i, outcome in enumerate(left.outcomes):
            rows, errors, enabled = [], [outcome.error], [outcome.enabled]
            local_choices = []
            bodies = []
            for j, outer in enumerate(outcome.relation.rows):
                if outer.present == smt.FALSE:
                    continue
                self._correlated_pair_budget.charge(work_per_row)
                values = {bind: outer.values[name] for bind, name in node.bindings}
                invocation = child(f"{i}:{j}", smt.and_(outcome.enabled, outer.present), shared, values)
                alternatives = invocation.node(node.right).outcomes
                selections, possible, choices = invocation._invocation_choices(alternatives)
                local_choices.extend(choices)
                for selected, inner in zip(selections, alternatives):
                    bodies.append(inner.relation)
                    demand = smt.and_(outer.present, selected)
                    errors.append(smt.and_(demand, inner.error))
                    construction.require_rows(len(rows) + len(inner.relation.rows), "dependent join output")
                    rows.extend(Row(smt.and_(demand, row.present), row.values | outer.values)
                                for row in inner.relation.rows)
                enabled.append(smt.or_(smt.not_(outer.present), possible))
            key = key_facts.lateral_key(outcome.relation, bodies)
            output.append(replace(
                outcome,
                enabled=smt.and_(*enabled),
                relation=Relation(columns, tuple(rows), null_safe_unique_key=key),
                choices=merge_choices(outcome.choices, tuple(local_choices)),
                error=smt.or_(*errors),
            ))
        return RelationFamily(tuple(output))

    def _invocation_choices(self, alternatives: tuple[Outcome, ...]):
        """Select one complete body outcome for this occurrence of the outer row."""
        if not alternatives:
            raise RelationError("correlated body has no outcomes")
        if len(alternatives) == 1:
            only, = alternatives
            return (smt.TRUE,), only.enabled, only.choices
        # Decisions internal to each alternative already satisfy DAG sharing.
        # The closed inputs are choice-free. A separate bounded selector per
        # invocation avoids enumerating a product across all outer rows.
        selector = self.scalar.script.fresh_constant(f"{self.choice_scope}:body", smt.INT)
        self.scalar.script.register_quantified_choice(selector, len(alternatives))
        selections = tuple(smt.eq(selector, smt.int_value(i)) for i in range(len(alternatives)))
        possible = smt.or_(*(smt.and_(s, o.enabled) for s, o in zip(selections, alternatives)))
        choices = (BoundedChoice(selector, len(alternatives)), *(c for o in alternatives for c in o.choices))
        return selections, possible, choices

    def _evaluate_bound_subplan_rows(
        self,
        subplan: Subplan,
        outer: Relation,
        outer_outcome_index: int,
        outer_outcome_enabled: smt.Term,
    ) -> Iterator[tuple[Value, smt.Term, smt.Term, tuple[BoundedChoice, ...]]]:
        scalar_body = isinstance(subplan, ScalarSubplan)
        result_type = subplan.output.type if scalar_body else BOOL
        scope_kind = "correlated_scalar" if scalar_body else "correlated_boolean"
        outer_binds = self.subplan_outer_binds[subplan.binding]
        shared = {}
        closed_rows = 0
        for node_id in self._context.subplan_closed_inputs[subplan.binding]:
            family = self.node(node_id)
            outcome = self._deterministic_correlated_outcome(subplan, family.outcomes, "closed input")
            shared[node_id] = family
            closed_rows += len(outcome.relation.rows)
        self._correlated_pair_budget.charge(len(outer.rows) * max(1, closed_rows))
        for row_index, outer_row in enumerate(outer.rows):
            if outer_row.present == smt.FALSE:
                yield self.scalar.null(result_type), smt.TRUE, smt.FALSE, ()
                continue
            assert subplan.dependencies
            child = Evaluator(
                self.snapshot,
                self.database,
                self.scalar,
                node_overrides=shared,
                choice_scope=(
                    f"{self.choice_scope}:{scope_kind}:"
                    f"{subplan.binding}:outcome:{outer_outcome_index}:"
                    f"row:{row_index}"
                ),
                outer_bindings={
                    bind.id: outer_row.values[bind.dependency]
                    for bind in outer_binds
                },
                node_observer=self._invocation_observer(
                    self.node_observer,
                    smt.and_(outer_outcome_enabled, outer_row.present),
                ),
                project_input_observer=self._invocation_observer(
                    self.project_input_observer,
                    smt.and_(outer_outcome_enabled, outer_row.present),
                ),
                _context=self._context,
                _correlated_pair_budget=self._correlated_pair_budget,
                _boolean_subplan_pair_budget=self._boolean_subplan_pair_budget,
            )
            body = child.node(subplan.root)
            if scalar_body:
                alternatives = self._scalarize_subplan(subplan, body).outcomes
            else:
                self._boolean_subplan_pair_budget.charge(sum(len(o.relation.rows) for o in body.outcomes))
                alternatives = tuple(SubplanOutcome(o, smt.FALSE) for o in body.outcomes)
            selections, possible, choices = child._invocation_choices(tuple(a.outcome for a in alternatives))
            value = self.scalar.null(result_type)
            errors = []
            for selected, alternative in zip(selections, alternatives):
                outcome = alternative.outcome
                candidate = self._subplan_value(subplan, outer_row, outcome.relation)
                value = candidate if selected == smt.TRUE else self._select_value(selected, candidate, value)
                errors.append(smt.and_(selected, smt.or_(outcome.error, alternative.cardinality_error)))
            yield (value, smt.or_(smt.not_(outer_row.present), possible),
                   smt.and_(outer_row.present, smt.or_(*errors)), choices)

    @staticmethod
    def _invocation_observer(
        observer: NodeObserver | None,
        invocation_enabled: smt.Term,
    ) -> NodeObserver | None:
        """Hide diagnostic node outcomes for invocations absent in a witness."""

        if observer is None:
            return None

        def observe(
            scope: str,
            node: str,
            family: RelationFamily,
        ) -> None:
            observer(
                scope,
                node,
                RelationFamily(
                    tuple(
                        Outcome(
                            smt.and_(invocation_enabled, outcome.enabled),
                            outcome.relation,
                            outcome.error,
                            outcome.decisions,
                            outcome.choices,
                        )
                        for outcome in family.outcomes
                    )
                ),
            )

        return observe

    @staticmethod
    def _deterministic_correlated_outcome(
        subplan: Subplan,
        outcomes: tuple[Outcome, ...],
        description: str,
    ) -> Outcome:
        if (
            len(outcomes) != 1
            or outcomes[0].enabled != smt.TRUE
            or outcomes[0].decisions
            or outcomes[0].choices
        ):
            kind = "scalar" if isinstance(subplan, ScalarSubplan) else "Boolean"
            raise RelationError(
                f"correlated {kind} subplan {subplan.binding!r} "
                f"{description} has per-invocation relational choices"
            )
        return outcomes[0]

    def _evaluate_scalar_subplan(
        self,
        subplan: ScalarSubplan,
    ) -> SubplanFamily:
        return self._scalarize_subplan(subplan, self.node(subplan.root))

    def _scalarize_subplan(
        self,
        subplan: ScalarSubplan,
        family: RelationFamily,
    ) -> SubplanFamily:
        binding = subplan.binding
        column = Column(binding, subplan.output.type, True)
        outcomes: list[SubplanOutcome] = []
        for outcome in family.outcomes:
            selected = self.scalar.null(subplan.output.type)
            for row in outcome.relation.rows:
                candidate = row.values[subplan.output.column]
                if isinstance(
                    candidate.average_metadata,
                    (DecimalAverageState, IntegralAverageState),
                ):
                    raise RelationError(
                        f"scalar subplan {binding!r} exposes an intermediate AVG state"
                    )
                selected = self._select_value(row.present, candidate, selected)
            present_count = smt.add(
                *(
                    smt.ite(row.present, smt.ONE, smt.ZERO)
                    for row in outcome.relation.rows
                )
            )
            outcomes.append(
                SubplanOutcome(
                    Outcome(
                        outcome.enabled,
                        Relation(
                            (column,),
                            (
                                Row(
                                    smt.TRUE,
                                    {binding: selected},
                                    Occurrence("scalar_subplan", binding),
                                ),
                            ),
                        ),
                        outcome.error,
                        outcome.decisions,
                        outcome.choices,
                    ),
                    smt.lt(smt.ONE, present_count),
                )
            )
        return SubplanFamily(tuple(outcomes))

    @staticmethod
    def _select_value(
        condition: smt.Term,
        selected: Value,
        fallback: Value,
    ) -> Value:
        if selected.type != fallback.type:
            raise RelationError(
                "scalar subplan candidate types disagree: "
                f"{selected.type!r} and {fallback.type!r}"
            )
        try:
            return select_scalar(((condition, selected),), fallback)
        except ValueTransportError as error:
            raise RelationError(str(error)) from error

    def _join(
        self,
        node: Join,
        left: Relation,
        right: Relation,
        *,
        output_columns: tuple[Column, ...] | None = None,
        compact_left_schema: Mapping[str, Column] | None = None,
        encoding: Literal["auto", "baseline", "compact"] = "auto",
    ) -> Relation:
        """Select an exact encoding; baseline and forced compact share inputs.

        IR validation supplies compatible keys, a Boolean residual, unambiguous
        input names, and the correctly NULL-extended output schema. Family
        choices/errors are lifted by the caller, outside either row encoding.
        """

        if encoding not in {"auto", "baseline", "compact"}:
            raise RelationError(f"unknown join encoding {encoding!r}")
        left = _live_join_input(left)
        right = _live_join_input(right)
        matching_rows = len(left.rows) * len(right.rows)
        construction.require_row_pairs(matching_rows, "join matching")
        admission = (
            None
            if encoding == "baseline"
            else self._admit_direct_unique_rhs(
                node, right, left_schema=compact_left_schema,
            )
        )
        # A grouped relation is unique within one task. Across a stage
        # boundary use only the key carried by the actual routed input.
        staged = self.snapshot.stage_graph is not None and self.snapshot.semantic_mode is None
        if encoding == "auto" and (self.database.logical_key_compaction or staged):
            context = self._context if self.snapshot.stage_graph is None else None
            side = key_facts.unique_lookup_side(node, left, right, context)
            if side == "right":
                admission = _DirectUniqueRhs(node, right)
            elif side == "left":
                reversed_node = replace(
                    node, left=node.right, right=node.left,
                    kind="inner" if node.kind == "inner" else "left",
                    keys=tuple(JoinKey(k.right, k.left, k.equal_nulls) for k in node.keys))
                return self._compact_direct_unique_rhs_join(
                    _DirectUniqueRhs(reversed_node, left), right, self._join_conditions(reversed_node, right, left),
                    self._columns(node.id) if output_columns is None else output_columns)
        if encoding == "compact" and admission is None:
            raise RelationError("compact join requires a provenance-checked unique RHS")
        columns = self._columns(node.id) if output_columns is None else output_columns
        if admission is not None:
            construction.require_rows(len(left.rows), "join output")
            return self._compact_direct_unique_rhs_join(
                admission,
                left,
                self._join_conditions(node, left, right),
                columns,
            )
        layout = join_kernel.shape(node.kind)
        construction.require_rows(
            layout.candidate_count(len(left.rows), len(right.rows)), "join output",
        )
        emissions = join_kernel.reference_rows(
            layout,
            tuple(row.present for row in left.rows),
            tuple(row.present for row in right.rows),
            self._join_conditions(node, left, right),
        )
        rows = tuple(
            self._join_emission(node, left, right, columns, emission)
            for emission in emissions
        )
        key = key_facts.join_key(node.kind, left.null_safe_unique_key, right.null_safe_unique_key)
        partition = key_facts.join_partition_key(node.kind, left.task_partition_key, right.task_partition_key)
        names = tuple(column.name for column in columns)
        return Relation(columns, rows, null_safe_unique_key=key_facts.retained_key(key, names),
                        task_partition_key=key_facts.retained_key(partition, names))

    def _join_emission(
        self,
        node: Join,
        left: Relation,
        right: Relation,
        columns: tuple[Column, ...],
        emission: join_kernel.Emission,
    ) -> Row:
        """Attach payload and exact routing provenance to one kernel emission.

        A matched guard implies both input presences: union their facts.
        A one-sided guard implies only the retained input's presence: retain
        only its facts. Occurrence tags deliberately match those two cases.
        """

        inputs = tuple(
            source.rows[index]
            for source, index in ((left, emission.left), (right, emission.right))
            if index is not None
        )
        values = {name: value for row in inputs for name, value in row.values.items()}
        for column in columns:
            if column.name not in values:
                values[column.name] = self.scalar.null(column.type)
        role = (
            "join_match"
            if len(inputs) == 2
            else f"join_{node.kind}_{'left' if emission.left is not None else 'right'}"
        )
        return Row(
            emission.present,
            values,
            derived_occurrence(role, node.id, *(row.occurrence for row in inputs)),
            frozenset().union(*(row.partition_facts for row in inputs)),
        )

    def _join_conditions(
        self,
        node: Join,
        left: Relation,
        right: Relation,
    ) -> tuple[tuple[smt.Term, ...], ...]:
        """SQL-TRUE keys and residual only; neither input presence is included."""

        conditions: list[tuple[smt.Term, ...]] = []
        for left_row in left.rows:
            pair_conditions: list[smt.Term] = []
            for right_row in right.rows:
                values = dict(left_row.values) | dict(right_row.values)
                key_matches = tuple(
                    (
                        self.scalar.not_distinct(
                            left_row.values[key.left], right_row.values[key.right],
                        )
                        if key.equal_nulls
                        else self.scalar.is_true(
                            self.scalar.equal(
                                left_row.values[key.left], right_row.values[key.right],
                            )
                        )
                    )
                    for key in node.keys
                )
                pair_conditions.append(
                    smt.and_(
                        *key_matches,
                        self.scalar.is_true(self.scalar.evaluate(node.predicate, values)),
                    )
                )
            conditions.append(tuple(pair_conditions))
        return tuple(conditions)

    def _admit_direct_unique_rhs(
        self,
        node: Join,
        right: Relation,
        *,
        left_schema: Mapping[str, Column] | None = None,
    ) -> _DirectUniqueRhs | None:
        right_node = direct_unique_rhs_scan(self._context, node, left_schema)
        if right_node is None:
            return None
        expected_columns = tuple(self.schemas[right_node.id].values())
        if right.columns != expected_columns:
            return None

        source = self.database.relations[right_node.table]
        expected_outputs = {column.name for column in expected_columns}
        seen_slots: set[int] = set()
        for row in right.rows:
            if row.present == smt.FALSE:
                continue
            if set(row.values) != expected_outputs:
                return None
            occurrence = row.occurrence
            if not (
                occurrence is not None
                and occurrence.operation == "table"
                and occurrence.node == right_node.table
                and occurrence.ordinal is not None
                and not occurrence.inputs
            ):
                return None
            slot = occurrence.ordinal
            if slot in seen_slots or not 0 <= slot < len(source.rows):
                return None
            seen_slots.add(slot)
            source_row = source.rows[slot]
            if not _syntactically_implies(row.present, source_row.present):
                return None
            for mapping in right_node.columns:
                expected = source_row.values[mapping.source]
                if right_node.storage is not None and expected.type in {"String", "Utf8"}:
                    expected = stored_text_value(expected, right_node.storage)
                if row.values.get(mapping.output) != expected:
                    return None
        return _DirectUniqueRhs(node, right)

    def _compact_direct_unique_rhs_join(
        self,
        admission: _DirectUniqueRhs,
        left: Relation,
        conditions: tuple[tuple[smt.Term, ...], ...],
        columns: tuple[Column, ...],
    ) -> Relation:
        """One slot per LHS, valid only after uniqueness/provenance admission.

        RHS selectors intentionally omit LHS presence. An absent output's
        payload is unobservable; stable selectors let routed copies coalesce.
        """

        node, right = admission.node, admission.right
        rhs_selectors = tuple(
            tuple(smt.and_(row.present, condition) for row, condition in zip(right.rows, pair_conditions))
            for pair_conditions in conditions
        )
        rows: list[Row] = []
        for left_index, left_row in enumerate(left.rows):
            matched = smt.and_(
                left_row.present,
                smt.or_(*rhs_selectors[left_index]),
            )
            selected: dict[str, Value] = {}
            for column in right.columns:
                value = self.scalar.null(column.type)
                for right_index, right_row in enumerate(right.rows):
                    if rhs_selectors[left_index][right_index] == smt.FALSE:
                        continue
                    value = self._select_value(
                        rhs_selectors[left_index][right_index],
                        right_row.values[column.name],
                        value,
                    )
                selected[column.name] = value
            rows.append(
                Row(
                    matched if node.kind == "inner" else left_row.present,
                    dict(left_row.values) | selected,
                    derived_occurrence(
                        f"join_{node.kind}_unique_rhs",
                        node.id,
                        left_row.occurrence,
                    ),
                    left_row.partition_facts,
                )
            )
        partition = key_facts.join_partition_key(node.kind, left.task_partition_key, right.task_partition_key)
        return Relation(columns, tuple(rows),
                        null_safe_unique_key=left.null_safe_unique_key if self.database.logical_key_compaction else None,
                        task_partition_key=key_facts.retained_key(partition, tuple(c.name for c in columns)))

    def _columns(self, node_id: str) -> tuple[Column, ...]:
        return tuple(self.schemas[node_id].values())


def _aggregate_key_classes(
    keys: tuple[str, ...],
    rows: tuple[Row, ...],
) -> tuple[tuple[int, ...], ...]:
    """Partition candidates whose complete group-key terms are identical."""

    key_values = tuple(
        tuple(row.values[key] for key in keys)
        for row in rows
    )
    term_ids = iter(smt.structural_ids(
        tuple(
            term
            for values in key_values
            for value in values
            for term in (value.is_null, value.value)
        )
    ))
    class_by_signature: dict[tuple[tuple[str, int, int], ...], int] = {}
    classes: list[list[int]] = []
    for row_index, values in enumerate(key_values):
        signature = tuple(
            (value.type, next(term_ids), next(term_ids))
            for value in values
        )
        class_index = class_by_signature.get(signature)
        if class_index is None:
            class_index = len(classes)
            class_by_signature[signature] = class_index
            classes.append([])
        classes[class_index].append(row_index)
    return tuple(tuple(members) for members in classes)


def _retained_order(
    order: tuple[SortOrder, ...] | None,
    output: tuple[str, ...],
) -> tuple[SortOrder, ...] | None:
    if order is None:
        return None
    available = set(output)
    return order if all(item.column in available for item in order) else None


def _projected_order(
    order: tuple[SortOrder, ...] | None,
    project: Project,
) -> tuple[SortOrder, ...] | None:
    if order is None:
        return None
    aliases: dict[str, list[str]] = {}
    for projection in project.columns:
        expression = projection.expression
        if expression.kind == "column" and expression.column is not None:
            aliases.setdefault(expression.column, []).append(projection.output)

    result: list[SortOrder] = []
    for item in order:
        outputs = aliases.get(item.column, ())
        if not outputs:
            return None
        column = item.column if item.column in outputs else outputs[0]
        result.append(
            SortOrder(
                column,
                item.ascending,
                item.nulls_first,
                item.comparison,
            )
        )
    return tuple(result)


def _strip_integral_average_certificates(
    family: RelationFamily,
) -> RelationFamily:
    if not any(
        isinstance(value.average_metadata, IntegralAverageCertificate)
        for outcome in family.outcomes
        for row in outcome.relation.rows
        for value in row.values.values()
    ):
        return family
    return map_family(
        family,
        lambda relation: replace(
            relation,
            rows=tuple(
                replace(
                    row,
                    values={
                        name: (
                            replace(value, average_metadata=None)
                            if isinstance(
                                value.average_metadata,
                                IntegralAverageCertificate,
                            )
                            else value
                        )
                        for name, value in row.values.items()
                    },
                )
                for row in relation.rows
            ),
            null_safe_unique_key=relation.null_safe_unique_key,
            task_partition_key=relation.task_partition_key,
        ),
    )
