"""Evaluate one Project on one possible execution of its input.

The caller observes the actual input before any guard can be erased. Runtime
errors belong to the same execution as the values that produce them. Window
columns depend on the complete input relation. Ordinary scalar columns only
need the current row, including its virtual subplan bindings.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

from . import keys, smt
from .analysis import ProjectEffects
from .errors import RelationError
from .ir import Column, Project, SortOrder
from .rows import Outcome, Relation, Row, merge_choices
from .scalar import Encoder
from .subplan_evaluation import ConsumerInput
from .window_evaluation import WindowEvaluator


@dataclass(frozen=True, slots=True)
class ProjectEvaluator:
    node: Project
    columns: tuple[Column, ...]
    effects: ProjectEffects
    scalar: Encoder
    choice_scope: str
    result_concats: frozenset[str] = frozenset()
    window_prefix: bool = False

    def evaluate(self, source: ConsumerInput, index: int) -> Outcome:
        outcome = source.outcome
        windows = None
        if self.effects.has_windows:
            # A window never binds a subplan here. Already evaluated subplans
            # below its input retain their choices and errors.
            schedule = WindowEvaluator(self.scalar, self.choice_scope, window_prefix=self.window_prefix).evaluate(
                self.node, outcome.relation, self.effects, index,
            )
            outcome = replace(
                outcome,
                enabled=smt.and_(outcome.enabled, schedule.enabled),
                relation=schedule.relation,
                choices=merge_choices(outcome.choices, schedule.choices),
            )
            windows = schedule.values
            if len(windows) != len(outcome.relation.rows):
                raise RelationError("window values must align with input rows")

        rows = []
        failures = []
        for i, row in enumerate(outcome.relation.rows):
            visible = source.values(i, row)
            projected = {}
            for column in self.node.columns:
                if column.output in self.result_concats:
                    value, failure = self.scalar.result_concat(column.expression, visible)
                    failures.append(smt.and_(row.present, failure))
                else:
                    value = self.scalar.evaluate(column.expression, visible, windows[i] if windows is not None else None)
                    if column.error_on_null:
                        value = replace(value, is_null=smt.FALSE)
                projected[column.output] = value
            rows.append(Row(row.present, projected, row.occurrence, row.partition_facts))

        if self.effects.has_errors:
            failures.append(self._errors(outcome.relation))
        return replace(
            outcome,
            relation=self._output(outcome.relation, tuple(rows)),
            error=smt.or_(outcome.error, *failures),
        )

    def _errors(self, source: Relation) -> smt.Term:
        """Check failures on the original physical columns before projection."""
        count = self.effects.demanded_count
        return smt.or_(
            *(smt.and_(row.present, smt.lt(smt.ONE, row.values[count].value))
              for row in source.rows if count is not None),
            *(smt.and_(row.present, row.values[name].is_null)
              for row in source.rows for name in self.effects.null_error_sources),
            *(smt.and_(row.present, self.scalar.checked_concat_failure(expression, row.values))
              for row in source.rows for expression in self.effects.checked_concats),
        )

    def _output(self, source: Relation, rows: tuple[Row, ...]) -> Relation:
        """Only direct column aliases can carry order, uniqueness or partition facts."""
        ordered = self.window_prefix or self.effects.preserves_input_order(self.node)
        return Relation(
            self.columns,
            rows,
            sequence=ordered and source.sequence,
            order=_projected_order(source.order, self.node) if ordered else None,
            ordinals=source.ordinals if ordered else None,
            present_prefix=ordered and source.present_prefix,
            null_safe_unique_key=keys.projected_key(source.null_safe_unique_key, self.node),
            task_partition_key=keys.projected_key(source.task_partition_key, self.node),
        )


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
        result.append(replace(item, column=column))
    return tuple(result)
