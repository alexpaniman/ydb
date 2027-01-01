"""Evaluate logical and task-local windows on one execution.

A frame can require a nondeterministic order even when the final answer is
a bag. Preserve the choice and its legality alongside every computed value.
Calls with a shared order must use the same positions and peer groups.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Mapping, NamedTuple

from . import construction, keys as key_facts, ordering, smt, window as window_kernel
from .analysis import ProjectEffects
from .errors import RelationError
from .ir import Expr, Project, SortOrder, WINDOW_FRAME_KINDS, WindowFrame
from .rows import BoundedChoice, Relation, Row, merge_choices
from .scalar import Encoder as ScalarEncoder, Value


def _unordered(source: Relation) -> Relation:
    """The internal window order is private. The rows and keys survive."""
    return replace(source, sequence=False, order=None, ordinals=None, present_prefix=False)


class WindowResult(NamedTuple):
    """Values and the exact schedule under which they are observable."""

    relation: Relation
    values: tuple[Mapping[Expr, Value], ...]
    enabled: smt.Term
    choices: tuple[BoundedChoice, ...]


@dataclass(frozen=True, slots=True)
class WindowEvaluator:
    scalar: ScalarEncoder
    choice_scope: str
    window_prefix: bool = False

    def evaluate(
        self, node: Project, source: Relation, effects: ProjectEffects, index: int,
    ) -> WindowResult:
        """Attach every window result to the same legal visitation order."""
        if effects.ranks and effects.row_windows:
            raise RelationError("cannot combine two window schedules at the same Project")
        if effects.ranks or effects.row_windows:
            compute = self.rank_values if effects.ranks else self.rows_values
            result = compute(node, source, effects.ranks or effects.row_windows, index)
            if not effects.partition_windows:
                return result
            # Deterministic reductions and ANSI Rank may share a Project.
            values = tuple(dict(row) for row in result.values)
            source, enabled, choices = result.relation, result.enabled, result.choices
        else:
            values = tuple({} for _ in source.rows)
            enabled, choices = smt.TRUE, ()
        for window in effects.partition_windows:
            self._add_partition_values(window, source, values)
        return WindowResult(source, values, enabled, choices)

    def _add_partition_values(
        self, window: Expr, source: Relation, values: tuple[dict[Expr, Value], ...],
    ) -> None:
        if not source.rows:
            return
        if not window.partition_by:
            # Even an all-NULL input gives every row the same global reduction.
            value = self.whole_partition_value(window, source, source.rows[0])
            for row_values in values:
                row_values[window] = value
            return
        pairs = len(source.rows) ** 2
        operation = window.kind.replace("_", " ")
        construction.require_row_pairs(pairs, operation)
        comparisons = pairs * len(window.partition_by)
        budget = 5 * construction.MAX_RELATION_ROW_PAIRS
        if comparisons > budget:
            raise RelationError(
                f"{operation} requires {comparisons} partition-key comparisons, "
                f"exceeding the {budget} comparison construction bound"
            )
        for row_values, row in zip(values, source.rows, strict=True):
            row_values[window] = self.whole_partition_value(window, source, row)

    def rank_values(
        self,
        node: Project,
        source: Relation,
        ranks: tuple[Expr, ...],
        outcome_index: int,
    ) -> WindowResult:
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
                active = (window_kernel.first_peers(present, keys, partitions, self.scalar.same_group)
                          if dense else present)
                peer_ranks[spec] = window_kernel.rank_values(
                    active, keys, partitions, lambda a, b: ordering.key_less(a, b, order), self.scalar.same_group)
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
                    self.scalar.script, f"{self.choice_scope}:row_number:{node.id}:{outcome_index}",
                    source.rows, candidate_order=order)
                # Each per-partition tie permutation extends to a global order
                # on the same keys. Ranking those positions removes gaps.
                allowed = ordering.ordinal_constraints(source.rows, positions, order or None)
            consecutive = window_kernel.rank_values(
                present, positions, partitions, smt.lt, self.scalar.same_group)
            return consecutive, allowed, variables

        for call in ranks:
            order = call.order_by
            assert order is not None and call.partition_by is not None
            ordering.require_order_columns(source.columns, order, "window rank")
            partitions = tuple(tuple(row.values[k] for k in call.partition_by) for row in source.rows)
            frame = call.window_frame if call.kind in WINDOW_FRAME_KINDS else None

            # Admission requires one shared definition for moving reductions
            # and ROW_NUMBER, so both see exactly the same peer permutation.
            if numbers is None and call.uses_peer_order:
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
                            self.scalar.same_group, ascending=key.ascending, nulls_first=key.nulls_first,
                            binary64=self.scalar.binary64)
                    else:
                        positions = numbers if frame.unit == "rows" else rank_values(call, partitions)
                        members = window_kernel.frame_members(
                            frame, present, partitions, positions, self.scalar.same_group)
                inputs = tuple(row.values[call.window_input] for row in source.rows)
                values = tuple(window_kernel.reduce_frame(
                    call.kind.removeprefix("window_frame_"), call.result_type, call.nullable,
                    inputs, selection, self.scalar.integral_integer_average,
                ) for selection in members)
            for row_values, value in zip(relational_values, values):
                row_values[call] = value
        return WindowResult(
            _unordered(source),
            tuple(relational_values),
            enabled,
            choices,
        )

    def rows_values(
        self,
        node: Project,
        source: Relation,
        windows: tuple[Expr, ...],
        outcome_index: int,
    ) -> WindowResult:
        """Evaluate running Decimal reductions on one task.

        One native Window shares its order across functions. Separate legacy
        definitions have independent peer permutations. A consuming local
        LIMIT must use the very permutation that computed the running values.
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
        published = _unordered(source)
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
                # Sorting all rows by the window keys gives a legal order
                # within each partition. A visible prefix must also order
                # the partitions themselves, just as BuildSortKeys does.
                order = window.order_by
                if self.window_prefix:
                    order = (SortOrder(partition, True, True), *(k for k in order if k.column != partition))
                    ordering.require_order_columns(source.columns, order, "running Window prefix")
                ordinals, window_choices = ordering.fresh_ordinals(
                    self.scalar.script,
                    f"{self.choice_scope}:window_rows:{node.id}:"
                    f"{outcome_index}:{window.execution_order}:ordinal",
                    source.rows,
                    candidate_order=order,
                )
                if self.window_prefix:
                    enabled.append(ordering.ordinal_constraints(source.rows, ordinals, order))
                    published = replace(source, sequence=True, order=order, ordinals=ordinals, present_prefix=False)
                else:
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
                self.scalar.same_group,
            )
            for row_values, value in zip(relational_values, values):
                row_values[window] = value
        return WindowResult(
            published,
            tuple(relational_values),
            smt.and_(*enabled),
            choices,
        )

    def whole_partition_value(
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
            self.scalar.same_group,
            self.scalar.integral_integer_average,
        )
