"""Evaluate logical operators over shared symbolic rows.

Evaluator owns plan traversal, subplan invocations and operator composition.
Each operator consumes and returns a family of executions. The established
row, family and comparison APIs remain available from this module.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Iterator, Literal, Mapping

from . import construction, join as join_kernel, keys as key_facts, ordering, smt
from .aggregate_evaluation import AggregateEvaluator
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
from .ir import (
    Aggregate, Column, EmptySource, Expr, Filter, Join, JoinKey, LateralApply, Limit, MarkJoin,
    OuterBind, PlanNode, PointLookup, Project, ScalarSubplan, Scan, Snapshot, Sort, SortOrder, Subplan, UnionAll,
    expression_columns, has_bound_body, plan_node_inputs,
)
from .join_extrema import extrema_input
from .limit import limit_family, ordered_slice_bag, slice_can_avoid
from .observation import bag_equal, compressed_rank, live_row_indices, relations_equal, sequence_equal
from .outcomes import FamilyMismatch, MismatchBranch
from .project_evaluation import ProjectEvaluator
from .rows import (
    BoundedChoice, ExecutionProduct, NodeObserver, Occurrence, Outcome, PartitionFact, Relation, RelationFamily, Row,
    combine_families, derived_occurrence, map_family, merge_choices, single,
)
from .scalar import Encoder as ScalarEncoder, IntegralAverageCertificate, Value
from .sorting import merge_family, prefer_nested_ordinals, preserves_union_slots, sort_family, visitation_family
from .subplan_evaluation import (
    BindingProduct, ConsumerInput, SubplanFamily, SubplanOutcome, bind_closed, binding_value, scalarize,
)
from .types import BOOL
from .value_transport import select_scalar

if TYPE_CHECKING:
    from .logical_scalar import ResultConcats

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
class _UniqueLookup:
    """A checked key certifies at most one matching RHS row for each probe."""

    node: Join
    right: Relation
    # Slot presence before partitioning, only for a checked catalog key.
    source_guards: tuple[smt.Term, ...] = ()

    def routing_facts(self, conditions: tuple[smt.Term, ...]) -> frozenset[PartitionFact]:
        """Recover the matched source slot's task for a broadcast probe.

        With an exact stored key at most one *global* slot can both exist
        and match, even before routing. On an INNER result one of them
        must. Its routing bit therefore equals the OR of the guarded bits.
        This implication does not hold on an outer miss or a local key.
        """
        if self.node.kind != "inner" or not self.source_guards:
            return frozenset()
        rows = self.right.rows
        if len(conditions) != len(rows) or len(self.source_guards) != len(rows):
            raise RelationError("lookup provenance must align with the matched source slots")
        if any(len(row.partition_facts) != 1 for row in rows):
            return frozenset()
        facts = tuple(next(iter(row.partition_facts)) for row in rows)
        if any(f.value != facts[0].value for f in facts):
            return frozenset()
        task = smt.or_(*(smt.and_(present, matches, fact.term)
                         for present, matches, fact in zip(self.source_guards, conditions, facts)))
        return frozenset((PartitionFact(task, facts[0].value),))


@dataclass(frozen=True, slots=True)
class _DelayedCrossPlan:
    """A private Cross-spine proposal; the complete Filter stays authoritative."""

    factors: tuple[str, ...]
    seed: str
    schedule: tuple[tuple[Join, tuple[JoinKey, ...]], ...]
    local_conjuncts: Mapping[str, tuple[Expr, ...]]
    columns: tuple[Column, ...]


def _live_join_rows(relation: Relation) -> Relation:
    """Erase join slots whose presence guard is literally false."""

    indices = live_row_indices(relation.rows)
    return (
        relation
        if len(indices) == len(relation.rows)
        else Relation(
            relation.columns,
            tuple(relation.rows[index] for index in indices),
            null_safe_unique_key=relation.null_safe_unique_key,
            task_partition_key=relation.task_partition_key,
            matched_key=relation.matched_key,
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
        _correlated_pair_budget: construction.PairBudget | None = None,
        _boolean_subplan_pair_budget: construction.PairBudget | None = None,
        project_input_observer: NodeObserver | None = None,
        result_concats: ResultConcats | None = None,
    ) -> None:
        self.database = database
        self.scalar = scalar
        self.result_concats = result_concats
        if _context is None:
            try:
                _context = analyze_snapshot(snapshot)
            except AnalysisError as error:
                raise RelationError(str(error)) from error
        elif _context.snapshot is not snapshot:
            raise RelationError(
                "an evaluator context may only be shared by one snapshot"
            )
        self.snapshot = _context.snapshot
        self._context = _context
        self.nodes = _context.nodes
        self.schemas = _context.schemas
        self.cache: dict[str, RelationFamily] = dict(node_overrides or {})
        self.node_overrides = frozenset((node_overrides or {}).keys())
        self.edge_inputs = edge_inputs or {}
        self.choice_scope = choice_scope
        self.aggregates = AggregateEvaluator(_context, database, scalar, choice_scope)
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
            else construction.PairBudget("correlated subplan evaluation")
        )
        self._boolean_subplan_pair_budget = (
            _boolean_subplan_pair_budget
            if _boolean_subplan_pair_budget is not None
            else construction.PairBudget("Boolean subplan evaluation")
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
        """Dispatch a node once. Cache and observation belong to node()."""
        if isinstance(node, EmptySource):
            return single(Relation((), (Row(smt.TRUE, {}, Occurrence("empty", node.id)),)))
        if isinstance(node, Scan):
            return self._scan(node)
        if isinstance(node, PointLookup):
            return self._point_lookup(node)
        if isinstance(node, OuterBind):
            return self._outer_bind(node)
        if isinstance(node, Project):
            return self._project(node)
        if isinstance(node, Filter):
            return self._filter(node)
        if isinstance(node, Limit):
            return self._limit(node)
        if isinstance(node, Sort):
            return self._sort(node)
        if isinstance(node, Aggregate):
            source = None
            # A support projection belongs only to this reduction. An observer
            # or a different consumer must still see the complete join bag.
            if (self.snapshot.stage_graph is None and not self.snapshot.plan.subplans
                    and self.node_observer is None and self.project_input_observer is None
                    and not self.edge_inputs and not self.node_overrides and node.input not in self.cache):
                source = extrema_input(node, self._context, self.node, self._key_matches, self.scalar.null)
            if source is None:
                source = self._input(node.id, 0, node.input)
            return self.aggregates.evaluate(node, source)
        if isinstance(node, LateralApply):
            return self._lateral_apply(node)
        if isinstance(node, MarkJoin):
            left = self._input(node.id, 0, node.left)
            right = self._input(node.id, 1, node.right)
            return combine_families((left, right), lambda inputs: self._mark_join(node, *inputs))
        if isinstance(node, Join):
            left = self._input(node.id, 0, node.left)
            right = self._input(node.id, 1, node.right)

            def joined(inputs):
                result = self._join(node, *inputs)
                # Literal false guards cannot contribute to an aggregate,
                # a sort alternative or a later join. Keep all family errors.
                if self.database.logical_key_compaction and self.snapshot.stage_graph is None:
                    return _live_join_rows(result)
                return result

            return combine_families((left, right), joined)
        if isinstance(node, UnionAll):
            return self._union_all(node)
        raise AssertionError(f"unknown plan node {type(node).__name__}")

    def _scan(self, node: Scan) -> RelationFamily:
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
                    self.scalar.text_literals.record_storage(value)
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
        relation = Relation(columns, tuple(rows), null_safe_unique_key=unique)
        if node.error_on_nonempty:
            # The first delivered batch initializes the UDF before it sees
            # any value, even when every input column is NULL.
            error = smt.or_(*(row.present for row in source.rows))
            family = RelationFamily((Outcome(smt.TRUE, relation, error),))
        elif node.open_error is not None:
            error = self.scalar.is_true(self.scalar.evaluate(node.open_error, {}))
            family = RelationFamily((Outcome(smt.TRUE, relation, error),))
        else:
            family = single(relation)
        if node.pushed_limit is not None and not self.defer_pushed_limits:
            raise RelationError(
                "pushed scan limits must be evaluated per column-source task"
            )
        return family

    def _point_lookup(self, node: PointLookup) -> RelationFamily:
        target = self.database.relations[node.table]
        columns = tuple(self.schemas[node.id].values())

        def lookup(probes: Relation) -> Relation:
            construction.require_rows(len(probes.rows) * len(target.rows), "point lookup candidates")
            rows = []
            for probe in probes.rows:
                for row in target.rows:
                    equal = (self.scalar.not_distinct(probe.values[key.input], row.values[key.source])
                             for key in node.keys)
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

    def _outer_bind(self, node: OuterBind) -> RelationFamily:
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

    def _project(self, node: Project) -> RelationFamily:
        source = self._input(node.id, 0, node.input)
        effects = self._context.project_effects[node.id]
        if effects.totality is not None:
            if self.project_input_observer is None:
                raise RelationError("guarded Project needs a mandatory totality observer")
            # Observe actual routed inputs before projecting a value or
            # erasing an audited guard, including inputs across stage edges.
            self.project_input_observer(self.choice_scope, node.id, source)
        concats = self.result_concats.required(node.id, source) if self.result_concats else frozenset()
        if concats and (
            effects.has_errors or effects.totality is not None or effects.has_windows or self.snapshot.plan.subplans
        ):
            raise RelationError("result-concat demand needs an isolated Project")
        window_prefix = (self.snapshot.stage_graph is not None and node.logical_window and bool(effects.row_windows)
                         and any(isinstance(self.nodes[p], Limit) for p in self._context.parents[node.id]))
        project = ProjectEvaluator(node, self._columns(node.id), effects, self.scalar, self.choice_scope, concats,
                                   window_prefix=window_prefix)
        inputs = self._consumer_inputs(node.id, source)
        return RelationFamily(tuple(project.evaluate(item, i) for i, item in enumerate(inputs)))

    def _sort(self, node: Sort) -> RelationFamily:
        source = self._input(node.id, 0, node.input)
        # Even two-row sorts on N union inputs can generate 2**N
        # combinations. Enumeration would also duplicate all upstream
        # choices and prevent a single comparison of complete schedules.
        first = source.outcomes[0]
        logical_union = self.snapshot.stage_graph is None and any(
            isinstance(parent := self.nodes[key], UnionAll) and not parent.ordered
            for key in self._context.parents[node.id]
        )
        compact = prefer_nested_ordinals(source, union_input=logical_union)
        family = sort_family(
            source,
            node.order,
            self.scalar.script,
            f"{self.choice_scope}:sort:{node.id}",
            nested=(compact and bool(first.choices)) or self._context.multiplies_sort_choices(node, compact=compact),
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

    def _limit(self, node: Limit) -> RelationFamily:
        return limit_family(
            self._input(node.id, 0, node.input),
            node.count,
            node.offset,
            self.scalar.script,
            f"{self.choice_scope}:limit:{node.id}",
            ensure_at_most_one=node.ensure_at_most_one,
        )

    def _union_input(self, node: UnionAll, index: int, uses: Counter[str]) -> RelationFamily:
        # A private full sort on a logical bag input has no visible
        # positions. Preserve real nodes for observers, shared uses,
        # subplans, and any supplied physical edges or node overrides.
        child = node.inputs[index].node
        source = self.nodes.get(child)
        if (not node.ordered and isinstance(source, Sort) and uses[child] == 1
                and self.snapshot.stage_graph is None and not self.snapshot.plan.subplans
                and self.node_observer is None and self.project_input_observer is None
                and not self.edge_inputs and not self.node_overrides
                and self._context.parents[child] == {node.id}):
            family = self.node(source.input)
            if preserves_union_slots(family, source):
                return family
        return self._input(node.id, index, child)

    def _union_all(self, node: UnionAll) -> RelationFamily:
        uses = Counter(item.node for item in node.inputs)
        sources = tuple(self._union_input(node, i, uses) for i in range(len(node.inputs)))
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

        def retain(source: ConsumerInput) -> Outcome:
            # Filtering keeps physical payload, order, provenance and key facts.
            # Holes invalidate the compact prefix. Virtual columns do not escape.
            relation = source.outcome.relation
            rows = tuple(
                replace(row, present=smt.and_(row.present, self.scalar.is_true(
                    self.scalar.evaluate(node.predicate, source.values(index, row)),
                )))
                for index, row in enumerate(relation.rows)
            )
            return replace(source.outcome, relation=replace(relation, rows=rows, present_prefix=False))

        return RelationFamily(tuple(map(retain, self._consumer_inputs(node.id, source))))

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
                matched_key=None,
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

    def _consumer_inputs(self, node_id: str, source: RelationFamily) -> Iterator[ConsumerInput]:
        """Resolve scalar, EXISTS and IN bindings for a Filter or Project."""
        subplans = self.subplans_by_consumer.get(node_id, ())
        if not subplans:
            for outcome in source.outcomes:
                yield ConsumerInput(outcome)
            return

        # A closed root can still have an EXISTS or IN predicate that
        # refers to the current row. Only the body is evaluated once.
        closed = tuple(plan for plan in subplans if not has_bound_body(plan))
        bound = tuple(plan for plan in subplans if has_bound_body(plan))
        families = tuple(self._closed_subplan(plan) for plan in closed)
        products = [
            self._bind_outer_rows(bound, index, outcome)
            for index, outcome in enumerate(source.outcomes)
        ]
        for family in families:
            products = bind_closed(products, family)
        for product in products:
            yield product.bind(closed, self.scalar, self._boolean_subplan_pair_budget)

    def _closed_subplan(self, plan: Subplan) -> SubplanFamily:
        if plan.binding not in self.subplan_families:
            family = self.node(plan.root)
            self.subplan_families[plan.binding] = (
                scalarize(self.scalar, plan, family) if isinstance(plan, ScalarSubplan)
                else SubplanFamily(tuple(SubplanOutcome(o, smt.FALSE) for o in family.outcomes))
            )
        return self.subplan_families[plan.binding]

    def _bind_outer_rows(
        self, bound: tuple[Subplan, ...], index: int, outcome: Outcome,
    ) -> BindingProduct:
        bindings: list[dict[str, Value]] = [{} for _ in outcome.relation.rows]
        enabled = [outcome.enabled]
        errors = []
        choices = []
        for plan in bound:
            invocations = self._evaluate_bound_subplan_rows(plan, outcome.relation, index, outcome.enabled)
            for row, (value, possible, error, local_choices) in enumerate(invocations):
                bindings[row][plan.binding] = value
                enabled.append(possible)
                errors.append(error)
                choices.extend(local_choices)

        execution = ExecutionProduct(
            smt.and_(*enabled), (outcome.relation,), (outcome.error,),
            outcome.decisions, merge_choices(outcome.choices, tuple(choices)),
        )
        return BindingProduct(execution, tuple(bindings), tuple(errors))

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
                alternatives = scalarize(self.scalar, subplan, body).outcomes
            else:
                self._boolean_subplan_pair_budget.charge(sum(len(o.relation.rows) for o in body.outcomes))
                alternatives = tuple(SubplanOutcome(o, smt.FALSE) for o in body.outcomes)
            selections, possible, choices = child._invocation_choices(tuple(a.outcome for a in alternatives))
            value = self.scalar.null(result_type)
            errors = []
            for selected, alternative in zip(selections, alternatives):
                outcome = alternative.outcome
                candidate = binding_value(self.scalar, subplan, outer_row, outcome.relation)
                value = candidate if selected == smt.TRUE else select_scalar(((selected, candidate),), value)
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
        left = _live_join_rows(left)
        right = _live_join_rows(right)
        matching_rows = len(left.rows) * len(right.rows)
        construction.require_row_pairs(matching_rows, "join matching")
        admission = (
            None
            if encoding == "baseline"
            else self._admit_direct_unique_rhs(
                node, right, left_schema=compact_left_schema,
            )
        )
        columns = self._columns(node.id) if output_columns is None else output_columns
        # A grouped relation is unique within one task. Across a stage
        # boundary use only the key carried by the actual routed input.
        staged = self.snapshot.stage_graph is not None and self.snapshot.semantic_mode is None
        if encoding == "auto" and (self.database.logical_key_compaction or staged):
            context = self._context if self.snapshot.stage_graph is None else None
            side = key_facts.unique_lookup_side(node, left, right, context)
            if side == node.kind:  # LEFT on a unique left input or RIGHT on a unique right input.
                if context is not None and admission is None:
                    return self._preserved_lookup(node, left, right, columns)
            elif side == "right":
                admission = admission or _UniqueLookup(node, right)
            elif side == "left":
                reversed_node = self._reverse_lookup(node, "inner" if node.kind == "inner" else "left")
                return self._lookup_rows(
                    self._admit_direct_unique_rhs(reversed_node, left) or _UniqueLookup(reversed_node, left),
                    right, self._join_conditions(reversed_node, right, left), columns)
        if encoding == "compact" and admission is None:
            raise RelationError("compact join requires a provenance-checked unique RHS")
        if admission is not None:
            construction.require_rows(len(left.rows), "join output")
            return self._lookup_rows(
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

    @staticmethod
    def _reverse_lookup(node: Join, kind: str) -> Join:
        return replace(node, left=node.right, right=node.left, kind=kind,
                       keys=tuple(replace(k, left=k.right, right=k.left) for k in node.keys))

    def _preserved_lookup(self, node: Join, left: Relation, right: Relation, columns) -> Relation:
        """One matched pair per probe plus every unmatched preserved row.

        A preserved row can match many probes. The anti-join test needs
        the entire column of the match matrix, including probe presences.
        No uniqueness fact about a probe holds on the padded rows.
        """
        construction.require_rows(len(left.rows) + len(right.rows), "outer lookup output")
        reverse = node.kind == "left"
        probe, stored = (right, left) if reverse else (left, right)
        inner = self._reverse_lookup(node, "inner") if reverse else replace(node, kind="inner")
        conditions = self._join_conditions(inner, probe, stored)
        matches = self._lookup_rows(_UniqueLookup(inner, stored), probe, conditions, columns)
        rows = list(matches.rows)
        for j, row in enumerate(stored.rows):
            any_match = smt.or_(*(smt.and_(p.present, test[j])
                                  for p, test in zip(probe.rows, conditions, strict=True)))
            miss = join_kernel.Emission(smt.and_(row.present, smt.not_(any_match)),
                                        j if reverse else None, None if reverse else j)
            rows.append(self._join_emission(node, left, right, columns, miss))
        partition = key_facts.join_partition_key(node.kind, left.task_partition_key, right.task_partition_key)
        names = tuple(c.name for c in columns)
        key = key_facts.retained_key(probe.null_safe_unique_key, names)
        return Relation(columns, tuple(rows), task_partition_key=key_facts.retained_key(partition, names),
                        matched_key=key_facts.MatchedKey(node.id, key) if key else None)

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

    def _key_matches(self, key: JoinKey, left: Row, right: Row) -> smt.Term:
        lhs, rhs = left.values[key.left], right.values[key.right]
        return self.scalar.is_true(self.scalar.equal(lhs, rhs, equal_nan=key.equal_nan, null_safe=key.equal_nulls))

    def _mark_join(self, node: MarkJoin, left: Relation, right: Relation) -> Relation:
        """Evaluate IN within the matched group, without emitting right rows.

        Missing rows and rows outside the group contribute FALSE even when
        a mark key is NULL. Within a tuple FALSE dominates UNKNOWN. Across
        tuples TRUE dominates UNKNOWN. The empty disjunction is FALSE.
        """
        left, right = _live_join_rows(left), _live_join_rows(right)
        construction.require_row_pairs(len(left.rows) * len(right.rows), "mark join matching")
        construction.require_rows(len(left.rows), "mark join output")
        rows = []
        for probe in left.rows:
            candidates = []
            for item in right.rows:
                group = smt.and_(item.present, *(self._key_matches(k, probe, item) for k in node.keys))
                # With zero mark keys only the group test remains (EXISTS).
                comparisons = (
                    self.scalar.membership_equal(probe.values[k.left], item.values[k.right],
                                                 mark=True, equal_nan=k.equal_nan)
                    for k in node.mark_keys
                )
                candidates.append(self.scalar.conjunction((Value(BOOL, smt.FALSE, group), *comparisons)))
            mark = self.scalar.disjunction(tuple(candidates))
            rows.append(Row(probe.present, {**probe.values, node.output: mark},
                            derived_occurrence("mark_join", node.id, probe.occurrence), probe.partition_facts))
        return Relation(self._columns(node.id), tuple(rows), null_safe_unique_key=left.null_safe_unique_key,
                        task_partition_key=left.task_partition_key)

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
                key_matches = tuple(self._key_matches(key, left_row, right_row) for key in node.keys)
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
    ) -> _UniqueLookup | None:
        right_node = direct_unique_rhs_scan(self._context, node, left_schema)
        if right_node is None:
            return None
        expected_columns = tuple(self.schemas[right_node.id].values())
        if right.columns != expected_columns:
            return None

        source = self.database.relations[right_node.table]
        expected_outputs = {column.name for column in expected_columns}
        seen_slots: set[int] = set()
        guards = []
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
            guards.append(source_row.present)
            if not _syntactically_implies(row.present, source_row.present):
                return None
            for mapping in right_node.columns:
                expected = source_row.values[mapping.source]
                if right_node.storage is not None and expected.type in {"String", "Utf8"}:
                    expected = stored_text_value(expected, right_node.storage)
                if row.values.get(mapping.output) != expected:
                    return None
        # direct_unique_rhs_scan checks one complete, non-null stored
        # key with no coercions. Local uniqueness alone cannot tell us
        # whether a match in another task is possible.
        return _UniqueLookup(node, right, tuple(guards) if len(guards) == len(right.rows) else ())

    def _lookup_rows(
        self,
        admission: _UniqueLookup,
        left: Relation,
        conditions: tuple[tuple[smt.Term, ...], ...],
        columns: tuple[Column, ...],
    ) -> Relation:
        """One result per present LHS at most, after uniqueness admission.

        For routed copies selectors omit LHS presence so they can coalesce.
        For small logical match slots include it to normalize chains of
        equality. On an absent left row the output and payload are unobservable.
        """

        node, right = admission.node, admission.right
        separate_misses = self._separate_misses(node, left)
        match_only = node.kind == "inner" or separate_misses
        combine_keys = (self.snapshot.stage_graph is None and match_only
                        and bool(node.keys) and len(right.rows) <= 8)
        rows: list[Row] = []
        for left_index, left_row in enumerate(left.rows):
            selectors = tuple(
                join_kernel.match_presence(left_row.present, row.present, test)
                if combine_keys else smt.and_(row.present, test)
                for row, test in zip(right.rows, conditions[left_index], strict=True)
            )
            matched = (join_kernel.any_match(selectors) if combine_keys
                       else smt.and_(left_row.present, smt.or_(*selectors)))
            # The checked RHS key gives at most one matching row.
            candidates = tuple(
                (guard, row) for guard, row in zip(reversed(selectors), reversed(right.rows))
                if guard != smt.FALSE
            )
            selected = {
                column.name: select_scalar(
                    tuple((guard, row.values[column.name]) for guard, row in candidates),
                    self.scalar.null(column.type),
                )
                for column in right.columns
            }
            rows.append(
                Row(
                    matched if match_only else left_row.present,
                    dict(left_row.values) | selected,
                    derived_occurrence(
                        f"join_{node.kind}_unique_rhs",
                        node.id,
                        left_row.occurrence,
                    ),
                    left_row.partition_facts | admission.routing_facts(conditions[left_index]),
                )
            )
            if separate_misses:
                # Adjacent alternatives preserve the driving order. Exactly
                # one survives on a present probe, even on a NULL-safe key.
                miss = join_kernel.Emission(smt.and_(left_row.present, smt.not_(matched)), left_index, None)
                rows.append(self._join_emission(node, left, right, columns, miss))
        partition = key_facts.join_partition_key(node.kind, left.task_partition_key, right.task_partition_key)
        names = tuple(c.name for c in columns)
        unique = left.null_safe_unique_key if self.database.logical_key_compaction else None
        return Relation(columns, tuple(rows),
                        null_safe_unique_key=key_facts.retained_key(unique, names),
                        task_partition_key=key_facts.retained_key(partition, names))

    def _separate_misses(self, node: Join, left: Relation) -> bool:
        """Cost hint only. The next join still evaluates both alternatives."""
        if (node.kind != "left" or len(left.rows) > 16 or self.snapshot.stage_graph is not None
                or not self.database.logical_key_compaction):
            return False
        consumers = self._context.parents[node.id]
        if len(consumers) != 1:
            return False
        consumer = self.nodes[next(iter(consumers))]
        if not isinstance(consumer, Join) or consumer.kind != "inner":
            return False
        padding = self.schemas[node.right]
        return any(not key.equal_nulls and (key.left in padding or key.right in padding) for key in consumer.keys)

    def _columns(self, node_id: str) -> tuple[Column, ...]:
        return tuple(self.schemas[node_id].values())


def _retained_order(
    order: tuple[SortOrder, ...] | None,
    output: tuple[str, ...],
) -> tuple[SortOrder, ...] | None:
    if order is None:
        return None
    available = set(output)
    return order if all(item.column in available for item in order) else None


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
