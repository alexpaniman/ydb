"""Validated, read-only plan facts shared by every invocation and stage task.

Analysis has no symbolic rows, caches, observers or solver state. An analyzed
plan belongs to one snapshot; consumers receive only the facts they need.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import cache
from itertools import combinations
from types import MappingProxyType
from typing import Mapping

from . import decimal
from .bounds import RowBound, table_rows
from .dataflow import demanded_columns
from .distinct_unwrap import demanded_keys
from .physical_scalar import broadcast_guard, drained_join_guards, returned_join_guards
from .ir import (
    Aggregate, Column, EmptySource, Expr, Filter, Join, LateralApply, Limit, MarkJoin, OuterBind, PlanNode, Project,
    PointLookup, Scan, Snapshot, Sort, Subplan, UnionAll, WINDOW_PARTITION_KINDS, WINDOW_ORDERED_KINDS, WINDOW_ROWS_KINDS,
    _closed_probe_input, _plan_descendants, _total_probe_expression, has_bound_body, plan_node_inputs,
    prepare_snapshot, stage_input_slots, stage_task_counts,
)


class AnalysisError(ValueError):
    """A well-formed plan needs a relational behavior outside the model."""


def source_table_sets(snapshot, roots):
    """Base table identities scanned or looked up below each given root."""
    catalog = snapshot.table_map()
    nodes = snapshot.plan.node_map()
    for root in roots:
        subtree = (nodes[k] for k in _plan_descendants(nodes, root))
        names = {catalog[n.table].derived_from or n.table for n in subtree if isinstance(n, (Scan, PointLookup))}
        if names:
            yield tuple(sorted(names))


@dataclass(frozen=True, slots=True)
class ValidatedPlan:
    """Schema/admission checks precede cross-plan schema comparison and analysis."""

    snapshot: Snapshot
    schemas: Mapping[str, Mapping[str, Column]] = field(init=False)

    def __post_init__(self) -> None:
        snapshot, schemas = prepare_snapshot(self.snapshot)
        object.__setattr__(self, "snapshot", snapshot)
        object.__setattr__(self, "schemas", MappingProxyType({
            key: MappingProxyType(value) for key, value in schemas.items()
        }))

    @property
    def output_schema(self) -> tuple[Column, ...]:
        root = self.schemas[self.snapshot.plan.root]
        return tuple(root[name] for name in self.snapshot.plan.output)


@dataclass(frozen=True, slots=True)
class TotalityChecks:
    """Physical input columns that require independent reachability proofs."""

    non_null: tuple[str, ...]
    scalar_counts: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class ProjectEffects:
    """Validated relational leaves and eager errors, in projection order.

    These are syntactic facts, not discharged obligations: totality still needs
    its observer, and error conditions still use the actual routed input rows.
    """

    partition_windows: tuple[Expr, ...]
    ranks: tuple[Expr, ...]
    row_windows: tuple[Expr, ...]
    totality: TotalityChecks | None
    null_error_sources: tuple[str, ...]
    checked_concats: tuple[Expr, ...]
    demanded_count: str | None = None

    @property
    def has_windows(self) -> bool:
        return bool(self.partition_windows or self.ranks or self.row_windows)

    @property
    def has_errors(self) -> bool:
        """Errors to evaluate on present rows, including demanded guards."""
        return bool(self.null_error_sources or self.checked_concats or self.demanded_count is not None)

    def preserves_input_order(self, node: Project) -> bool:
        # Rank and ROWS select an internal visitation order. Neither that
        # order nor the order entering a logical Window is public.
        return not (node.logical_window or self.ranks or self.row_windows)


@dataclass(frozen=True, slots=True)
class AnalyzedPlan:
    snapshot: Snapshot
    nodes: Mapping[str, PlanNode]
    schemas: Mapping[str, Mapping[str, Column]]
    parents: Mapping[str, frozenset[str]]
    decimal_sum_state_producers: frozenset[tuple[str, str]]
    decimal_sum_state_consumers: frozenset[tuple[str, str]]
    subplans_by_consumer: Mapping[str, tuple[Subplan, ...]]
    subplan_outer_binds: Mapping[str, tuple[OuterBind, ...]]
    subplan_closed_inputs: Mapping[str, tuple[str, ...]]
    project_effects: Mapping[str, ProjectEffects]
    lateral_closed_inputs: Mapping[str, tuple[str, ...]]

    def demanded_columns(self, *, skip_predicates=()):
        return demanded_columns(self.snapshot.plan, self.nodes, self.schemas, skip_predicates=skip_predicates)

    def multiplies_sort_choices(self, node: Sort, *, compact: bool) -> bool:
        """A cost hint only. Reusing an enumerated family multiplies alternatives."""
        graph = self.snapshot.stage_graph
        if graph is not None and compact:
            producers = {e.producer for e in graph.edges if e.kind == "merge"}
            if any(s.id in producers and node.id in s.nodes for s in graph.stages):
                return True
        if node.phase != "intermediate" and not (graph is None and compact):
            return False
        pending = list(self.parents[node.id])
        seen = set()
        while pending:
            parent = pending.pop()
            if isinstance(self.nodes[parent], (Sort, UnionAll)):
                return True
            if parent not in seen:
                seen.add(parent)
                pending.extend(self.parents[parent])
        return False

    def logical_result_ordered(self) -> bool:
        """Recover the logical evaluator's root observation without constructing rows."""
        if self.snapshot.stage_graph is not None:
            raise AnalysisError("logical result order requires a logical snapshot")
        if self.snapshot.unordered_result:
            return False
        node = self.nodes[self.snapshot.plan.root]
        while isinstance(node, (Project, Filter, OuterBind, Limit)):
            if isinstance(node, Project) and not self.project_effects[node.id].preserves_input_order(node):
                return False
            node = self.nodes[node.input]
        if isinstance(node, Sort):
            return True
        if isinstance(node, UnionAll):
            return node.ordered
        if isinstance(node, (Scan, EmptySource, PointLookup, Join, MarkJoin, LateralApply, Aggregate)):
            return False
        raise AnalysisError(f"unknown logical result order for {type(node).__name__}")


def analyze_snapshot(snapshot: Snapshot) -> AnalyzedPlan:
    """Validate once, then derive facts without permitting downstream mutation."""

    return analyze_validated(ValidatedPlan(snapshot))


def analyze_validated(validated: ValidatedPlan) -> AnalyzedPlan:
    """Derive invocation facts after schema compatibility has been established."""

    snapshot = validated.snapshot
    nodes = snapshot.plan.node_map()
    parents: dict[str, set[str]] = {node_id: set() for node_id in nodes}
    for parent in snapshot.plan.nodes:
        for child in plan_node_inputs(parent):
            parents[child].add(parent.id)
    frozen_parents = {node_id: frozenset(items) for node_id, items in parents.items()}
    demanded = drained_join_guards(snapshot, nodes) | returned_join_guards(snapshot, nodes)
    if (guard := broadcast_guard(snapshot, nodes)) is not None:
        demanded = demanded | {guard}
    if not demanded and (keys := demanded_keys(snapshot, nodes)) is not None:
        demanded = frozenset((keys.project,))
    effects = {node.id: project_effects(node, demanded=node.id in demanded)
               for node in snapshot.plan.nodes if isinstance(node, Project)}
    _reject_correlated_limit_fanout(snapshot, nodes, frozen_parents, effects)
    producers, consumers = _decimal_sum_state_lineages(snapshot, nodes, frozen_parents)

    by_consumer: dict[str, list[Subplan]] = {}
    bound_roots = {}
    for subplan in snapshot.plan.subplans:
        for consumer in subplan.consumers:
            by_consumer.setdefault(consumer, []).append(subplan)
        if has_bound_body(subplan):
            bound_roots[subplan.binding] = subplan.root
    lateral_roots = {node.id: node.right for node in nodes.values() if isinstance(node, LateralApply)}
    outer_binds, subplan_inputs, lateral_inputs = {}, {}, {}
    if bound_roots or lateral_roots:
        # A nested apply binds its right body locally. Its left input can
        # still carry a parameter supplied by an enclosing invocation.
        def children(node):
            return (node.left,) if isinstance(node, LateralApply) else plan_node_inputs(node)

        independent = {}
        for node_id in validated.schemas:
            node = nodes[node_id]
            independent[node_id] = not isinstance(node, OuterBind) and all(independent[i] for i in children(node))

        def inputs(root):
            closed, captures, visited, pending = [], [], set(), [root]
            while pending:
                current = pending.pop()
                if current in visited:
                    continue
                visited.add(current)
                if independent[current]:
                    closed.append(current)
                    continue
                node = nodes[current]
                if isinstance(node, OuterBind):
                    captures.append(node)
                pending.extend(children(node))
            return tuple(closed), tuple(captures)

        for binding, root in bound_roots.items():
            subplan_inputs[binding], outer_binds[binding] = inputs(root)
        for owner, root in lateral_roots.items():
            lateral_inputs[owner], _ = inputs(root)
    return AnalyzedPlan(
        snapshot,
        MappingProxyType(nodes),
        validated.schemas,
        MappingProxyType(frozen_parents),
        producers,
        consumers,
        MappingProxyType({key: tuple(value) for key, value in by_consumer.items()}),
        MappingProxyType(outer_binds),
        MappingProxyType(subplan_inputs),
        MappingProxyType(effects),
        MappingProxyType(lateral_inputs),
    )


def project_effects(node: Project, *, demanded: bool = False) -> ProjectEffects:
    """Classify a Project once for the evaluator and its totality observer.

    With certified demand, failing a guard is an observable query error.
    Otherwise its failure must be proved unreachable on the actual input.
    """
    expressions = tuple(column.expression for column in node.columns)
    counts = tuple(c.require_at_most_one for c in node.columns if c.require_at_most_one is not None)
    unwraps = tuple(c.expression.column for c in node.columns if c.require_total)
    totality = None
    if demanded:
        if not ((len(counts) == 1 and not unwraps) or (not counts and unwraps)):
            raise AnalysisError("a demand proof must cover one scalar count or the required unwraps")
    elif counts or unwraps:
        totality = TotalityChecks(unwraps, tuple(sorted(set(counts))))

    return ProjectEffects(
        partition_windows=tuple(_partition_windows(expressions)),
        ranks=tuple(expression for expression in expressions if expression.kind in WINDOW_ORDERED_KINDS),
        row_windows=tuple(expression for expression in expressions if expression.kind in WINDOW_ROWS_KINDS),
        totality=totality,
        null_error_sources=tuple(c.expression.column for c in node.columns if c.error_on_null),
        checked_concats=tuple(expression for expression in expressions if expression.kind == "checked_concat"),
        demanded_count=counts[0] if demanded and counts else None,
    )


def _partition_windows(expressions):
    for expression in expressions:
        if expression.kind in WINDOW_PARTITION_KINDS:
            yield expression
        else:
            yield from _partition_windows(expression.args)


def _decimal_sum_state_lineages(
    snapshot: Snapshot,
    nodes: Mapping[str, PlanNode],
    parents: Mapping[str, frozenset[str]],
) -> tuple[
    frozenset[tuple[str, str]],
    frozenset[tuple[str, str]],
]:
    """Return the exact private intermediate/final SUM certificate pairs."""

    exposed_roots = {
        snapshot.plan.root,
        *(subplan.root for subplan in snapshot.plan.subplans),
    }
    producers: set[tuple[str, str]] = set()
    consumers: set[tuple[str, str]] = set()
    for producer in snapshot.plan.nodes:
        if (
            not isinstance(producer, Aggregate)
            or producer.phase != "intermediate"
            or producer.distinct_all
            or producer.id in exposed_roots
            or len(parents[producer.id]) != 1
        ):
            continue
        consumer = nodes[next(iter(parents[producer.id]))]
        if (
            not isinstance(consumer, Aggregate)
            or consumer.phase != "final"
            or consumer.input != producer.id
            or consumer.keys != producer.keys
            or consumer.distinct_all
        ):
            continue

        for producer_trait in producer.aggregates:
            if (
                producer_trait.function != "sum"
                or producer_trait.distinct
                or producer_trait.unwrap
                or not decimal.is_type(producer_trait.output_type)
                or producer_trait.output in consumer.keys
            ):
                continue
            uses = tuple(
                trait
                for trait in consumer.aggregates
                if trait.input == producer_trait.output
            )
            if len(uses) != 1:
                continue
            consumer_trait = uses[0]
            if (
                consumer_trait.function != "sum"
                or consumer_trait.distinct
                or consumer_trait.unwrap
                or consumer_trait.output_type != producer_trait.output_type
                or not decimal.is_type(consumer_trait.output_type)
            ):
                continue
            producers.add((producer.id, producer_trait.output))
            consumers.add((consumer.id, consumer_trait.output))
    return frozenset(producers), frozenset(consumers)


def _reject_correlated_limit_fanout(
    snapshot: Snapshot,
    nodes: Mapping[str, PlanNode],
    parents: Mapping[str, frozenset[str]],
    project_effects: Mapping[str, ProjectEffects],
) -> None:
    """Fail closed when two Limit branches observe one latent stream order."""

    cache: dict[str, frozenset[str]] = {}
    ordered: dict[str, bool] = {}
    inert_limits = _order_insensitive_limits(snapshot, nodes)

    def has_sequence(node_id: str) -> bool:
        if node_id not in ordered:
            node = nodes[node_id]
            if isinstance(node, Sort):
                result = True
            elif isinstance(node, Project):
                result = project_effects[node.id].preserves_input_order(node) and has_sequence(node.input)
            elif isinstance(node, (Filter, OuterBind, Limit)):
                result = has_sequence(node.input)
            else:
                result = False
            ordered[node_id] = result
        return ordered[node_id]

    def reachable_limits(node_id: str) -> frozenset[str]:
        if node_id not in cache:
            limits = (
                {node_id}
                if isinstance(nodes[node_id], Limit) and node_id not in inert_limits
                else set()
            )
            if not isinstance(nodes[node_id], (Sort, Aggregate, Join, MarkJoin, UnionAll)):
                for parent in parents[node_id]:
                    limits.update(reachable_limits(parent))
            cache[node_id] = frozenset(limits)
        return cache[node_id]

    for child, consumers in parents.items():
        if snapshot.stage_graph is None and has_sequence(child):
            continue
        for left, right in combinations(sorted(consumers), 2):
            left_limits = reachable_limits(left)
            right_limits = reachable_limits(right)
            if left_limits - right_limits and right_limits - left_limits:
                distinct = (left_limits - right_limits) | (right_limits - left_limits)
                raise AnalysisError(
                    f"shared stream {child!r} feeds independently ordered Limit "
                    f"branches {', '.join(sorted(distinct))}; correlated fan-out "
                    "is not modeled"
                )


def takes_one(node: PlanNode) -> bool:
    if isinstance(node, Limit) and not node.ensure_at_most_one and node.offset is None:
        count = node.count
    elif isinstance(node, Sort) and node.limit is not None:
        count = node.limit
    else:
        return False
    return node.phase == "undefined" and count.kind == "literal" and count.value == 1


def closed_single_pick(root, nodes, calls) -> Limit | Sort | None:
    """Trace one Take or TopSort through total maps and subsequent full sorts.

    The producer is a single repeatable scan. A sort below the selection
    determines which rows are eligible. A full sort above it can only see
    zero or one row. Keep the actual choice node so callers can check sharing.
    """
    node = nodes[root]
    while True:
        if isinstance(node, Project) and not node.logical_window and node.id not in calls:
            if any(not _total_probe_expression(c.expression) or c.error_on_null or c.require_total
                   or c.require_at_most_one is not None for c in node.columns):
                return None
        elif not (isinstance(node, Sort) and node.phase == "undefined" and node.limit is None):
            break
        node = nodes[node.input]
    if not takes_one(node) or not _closed_probe_input(node.input, nodes, calls, allow_full_sort=True):
        return None
    scan = nodes[node.input]
    while isinstance(scan, (Project, Filter, Sort)):
        scan = nodes[scan.input]
    return node if isinstance(scan, Scan) else None


def exhausting_limits(validated: ValidatedPlan, row_bound: RowBound) -> frozenset[str]:
    """Logical Takes that must request end-of-input if their result is drained.

    A cap equal to the maximum output may still stop before an error.
    Require strict headroom here even when every successful row fits.
    """
    snapshot = validated.snapshot
    if snapshot.stage_graph is not None:
        return frozenset()
    return _order_insensitive_limits(snapshot, snapshot.plan.node_map(), row_bound, require_end=True)


def _order_insensitive_limits(
    snapshot: Snapshot, nodes: Mapping[str, PlanNode], row_bound: RowBound | None = None, *, require_end=False,
) -> frozenset[str]:
    """Certify Take that cannot select rows, even across stage transfers.

    Bounds count successful rows across *all* tasks. Broadcast is the only
    connection that duplicates that total; every other connection only moves
    rows. Unknown cardinalities stay unknown. This is deliberately stronger
    than a per-task bound, so it never assumes a correct shuffle or gather.
    """

    maximum_of_interest = max((node.count.value for node in nodes.values() if isinstance(node, Limit)), default=0) + 1
    tables = snapshot.table_map()
    tasks = dict.fromkeys(nodes, 1)
    copies: dict[tuple[str, int], int] = {}
    if snapshot.stage_graph is not None:
        graph = snapshot.stage_graph
        counts = stage_task_counts(snapshot)
        incoming = {(edge.consumer, edge.consumer_input): edge for edge in graph.edges}
        for stage in graph.stages:
            tasks.update(dict.fromkeys(stage.nodes, counts[stage.id]))
            for slot, (parent, ordinal, _child) in enumerate(stage_input_slots(snapshot.plan, stage)):
                edge = incoming[stage.id, slot]
                copies[parent, ordinal] = counts[stage.id] if edge.kind == "broadcast" else 1

    def input_bound(node: PlanNode, slot: int = 0) -> int | None:
        source = bound(plan_node_inputs(node)[slot])
        return None if source is None else source * copies.get((node.id, slot), 1)

    @cache
    def bound(node_id: str) -> int | None:
        node = nodes[node_id]
        if isinstance(node, EmptySource):
            return tasks[node_id]
        if isinstance(node, Scan) and row_bound is not None:
            # A source partitions one database relation across its tasks.
            # Count a broadcast only at the consuming input above.
            return table_rows(row_bound, tables[node.table])
        if isinstance(node, Aggregate):
            # Each nonempty (key, flush epoch) requires at least one input.
            return tasks[node_id] if node.at_most_one_row_per_task else input_bound(node)
        if isinstance(node, (Project, Filter, OuterBind, Sort, Limit)):
            source = input_bound(node)
            if isinstance(node, Limit):
                maximum = node.count.value * tasks[node_id]
                return maximum if source is None else min(source, maximum)
            return source
        if isinstance(node, Join) and node.kind in {"cross", "inner", "left"}:
            left, right = input_bound(node), input_bound(node, 1)
            if left is not None and right is not None:
                # The sum of task-local products cannot exceed the product
                # of the two totals, including broadcast copies. Each left
                # row contributes either matches or one padded row.
                if node.kind == "left":
                    right = max(1, right)
                return min(maximum_of_interest, left * right)
        return None

    def covered(node: Limit) -> bool:
        if node.count.value == 0:
            return not require_end
        maximum = input_bound(node)
        if maximum is None:
            return False
        if node.offset is not None and node.offset.value != 0:
            # A positive Skip/Take over an empty input must still ask for
            # its first row. No successful row can be lost to the Skip.
            return require_end and maximum == 0
        return maximum < node.count.value if require_end else maximum <= node.count.value

    return frozenset(n.id for n in nodes.values() if isinstance(n, Limit) and covered(n))
