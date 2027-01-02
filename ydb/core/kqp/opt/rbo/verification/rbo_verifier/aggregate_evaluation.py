"""Evaluate grouping, partial state, visitation order and aggregate schedules.

The plan checks have already resolved every overload. This layer determines
membership, legal visitation and state flow. The aggregate kernels compute
values for those choices.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Callable, Mapping

from . import aggregate as aggregate_kernel, construction, decimal, floating, keys as key_facts, ordering, smt
from .aggregate_types import stable_companion
from .analysis import AnalyzedPlan
from .database import Database
from .effects import row_source
from .errors import RelationError, RowConstructionLimit
from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import Aggregate, AggregateTrait, Column
from .rows import (
    BoundedChoice, Occurrence, Outcome, Relation, RelationFamily, Row, common_partition_facts,
    derived_occurrence, map_family, merge_choices,
)
from .scalar import DecimalSumState, Encoder as ScalarEncoder, IntegralAverageState, Value
from .sorting import visitation_family
from .types import FLOAT_TYPES, INTEGER_TYPES, is_exact_group_type
from .value_transport import validated_decimal_sum_state as _validated_decimal_sum_state


@dataclass(frozen=True, slots=True)
class FloatingSchedule:
    """Total reductions share a tree. Each extremum may return any tied payload."""

    merges: tuple[smt.Term, ...]
    reverse_sum: tuple[smt.Term, ...]
    choose_peer: Callable[[], smt.Term]
    independent: Mapping[str, _DistinctVisit] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class _DistinctVisit:
    source: Relation
    members: tuple[smt.Term, ...]
    schedule: FloatingSchedule


@dataclass
class AggregateEvaluator:
    """Apply one validated Aggregate to a family of input executions."""

    context: AnalyzedPlan
    database: Database
    scalar: ScalarEncoder
    choice_scope: str

    def evaluate(self, node: Aggregate, source: RelationFamily) -> RelationFamily:
        if node.uses_floating_schedule:
            return self.floating_family(node, source)
        if any(trait.function == "some" for trait in node.aggregates):
            if node.phase == "intermediate":
                from .some_selection import selection
                selected = selection(self.context.snapshot)
                assert selected is not None  # Checked by stage admission.
                size = len(self.database.relations[selected.table.name].rows)
                if selected.needs_schedule(size):
                    raise RowConstructionLimit(
                        "split SOME with nullable arguments exceeds the two-row shared order audit bound")
            # All lanes see the same visit order. Enumerate tiny bags and
            # use bounded symbolic ordinals for larger ones, as for LIMIT.
            source = ordering.as_sequence_family(source, self.scalar.script, f"{self.choice_scope}:some:{node.id}")
        if node.has_floating_keys(self.context.schemas[node.input]):
            # Choosing the returned key payload needs no permutation of
            # the whole group. Keep any SOME visitation above intact.
            return RelationFamily(tuple(self._floating_outcome(node, outcome) for outcome in source.outcomes))
        return map_family(
            source,
            lambda relation: self.reduce(node, relation),
        )

    def _floating_outcome(self, node: Aggregate, outcome: Outcome, original: Relation | None = None) -> Outcome:
        """Allocate shared reduction trees and independent tied-payload choices."""
        size = len(outcome.relation.rows)
        totals = [t for t in node.aggregates if t.floating_reduction and t.function in {"sum", "avg"}]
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
            return FloatingSchedule(merges, reverse, lambda: choose("peer", length))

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
            outcome = replace(outcome, relation=self.reduce(node, outcome.relation, schedule))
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
    def pad_average_states(relation: Relation, traits: tuple[AggregateTrait, ...]) -> Relation:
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

    def _only_extremum_choices(self, node: Aggregate) -> bool:
        """Tied winners are selectable directly in a terminal unordered group.

        For any visit, each winning occurrence is a member of its extreme
        class. Conversely, in the original order one independent preferred
        slot per group and extremum realizes every such tuple of winners.
        No DISTINCT mask, intermediate flush or later operator may see
        the omitted visit. The compact integer AVG and its proper-subtotal
        check depend only on the multiset, including for partial states.
        """
        ctx = self.context
        snapshot = ctx.snapshot
        if (snapshot.stage_graph is not None or snapshot.plan.subplans or node.may_flush
                or row_source(ctx.nodes, snapshot.plan.root) is not node
                or any(not is_exact_group_type(ctx.schemas[node.input][k].type) for k in node.keys)):
            return False
        return all(not t.distinct and not t.unwrap
                   and (stable_companion(t) or t.integral_average
                        or t.floating_reduction and t.function in {"min", "max"})
                   for t in node.aggregates)

    def _independent_groups(self, node: Aggregate) -> tuple[str, ...]:
        """Which raw group keys can separate independent visitation orders?

        A logical Welford fold reads only its own group's subsequence.
        The compact integer mean and its domain test use just that group's
        multiset. No tree, flush or tied-payload choice may span the groups.
        """
        snapshot = self.context.snapshot
        if (snapshot.stage_graph is not None or snapshot.plan.subplans or node.phase != "undefined"
                or not node.keys or node.has_floating_keys(self.context.schemas[node.input])):
            return ()
        deviations = [t for t in node.aggregates if t.function == "stddev_samp"]
        if (len(deviations) != 1 or not integral_deviation_input(deviations[0])
                or any(t.function != "stddev_samp" and not integral_average_input(t, allow_distinct=True)
                       for t in node.aggregates)):
            return ()
        return tuple(k for k in node.keys if self.context.schemas[node.input][k].type in INTEGER_TYPES)

    def floating_family(self, node: Aggregate, source: RelationFamily) -> RelationFamily:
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
                source = map_family(source, lambda r: self.pad_average_states(r, padded))
        # A DISTINCT set has no input ordering. Visiting an arbitrary
        # permutation and keeping the first occurrence of each class can
        # realize every representative and every order of representatives.
        if source.sequence and all(t.distinct for t in node.aggregates if t.uses_floating_schedule):
            source = map_family(source, lambda r: Relation(r.columns, r.rows))
        original = source
        if not self._only_extremum_choices(node):
            source = visitation_family(source, self.scalar.script, f"{self.choice_scope}:visit:{node.id}",
                                       independent_keys=self._independent_groups(node))
        return RelationFamily(tuple(self._floating_outcome(node, visit, raw.relation)
                                    for visit, raw in zip(source.outcomes, original.outcomes, strict=True)))

    def _floating_partials(self, node: Aggregate, outcome: Outcome, schedule: FloatingSchedule) -> Outcome:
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
        relation = Relation(tuple(self.context.schemas[node.id].values()), tuple(replace(
            row, values={name: value for name, value in row.values.items() if name != epoch_name},
        ) for row in rows))
        return replace(outcome, enabled=smt.and_(outcome.enabled, domain), relation=relation,
                       choices=merge_choices(outcome.choices, choices))

    def reduce(self, node: Aggregate, source: Relation, schedule: FloatingSchedule | None = None) -> Relation:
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
            tuple(self.context.schemas[node.id].values()),
            rows,
            null_safe_unique_key=key_facts.aggregate_unique_key(node),
            task_partition_key=key_facts.aggregate_partition_key(
                node,
                source.task_partition_key,
            ),
        )

    def _distinct_group_members(self, node: Aggregate, source: Relation,
                                schedule: FloatingSchedule | None = None) -> dict[str, tuple[smt.Term, ...]]:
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
                earlier = (smt.and_(present[j], self.same_group(node, row, rows[j]),
                                    self.scalar.aggregate_equal(row.values[name], rows[j].values[name]))
                           for j in range(index))
                first.append(smt.and_(present[index], smt.not_(smt.or_(*earlier))))
            members[name] = tuple(first)
        return members

    def _grouped_aggregate_rows(
        self,
        node: Aggregate,
        source: Relation,
        schedule: FloatingSchedule | None = None,
    ) -> tuple[Row, ...]:
        row_count = len(source.rows)
        directional_pair_count = row_count * row_count
        classes = key_classes(node.keys, source.rows)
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
                    smt.and_(row.present, self.same_group(node, candidate, row))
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
        schedule: FloatingSchedule | None = None,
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
            (left_index, right_index): self.same_group(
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

    def _group_keys(
        self, node: Aggregate, source: Relation, matches: tuple[smt.Term, ...],
        candidate: Row | None, schedule: FloatingSchedule | None,
    ) -> dict[str, Value]:
        if candidate is None:
            return {}
        keys = {key: candidate.values[key] for key in node.keys}
        # A physical combiner may have added a flush epoch to the keys.
        # The evaluated row includes that private field, the input schema does not.
        floating_keys = tuple(name for name, value in keys.items() if value.type in FLOAT_TYPES)
        if not floating_keys or len(source.rows) < 2:
            return keys
        if schedule is None:
            raise RelationError("floating group keys require a choice of representative")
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
                keys[key] = Value(value.type, value.is_null, smt.ite(take, row.values[key].value, value.value))
        return keys

    def _aggregate_values(
        self,
        node: Aggregate,
        source: Relation,
        matches: tuple[smt.Term, ...],
        candidate: Row | None,
        distinct_members: dict[str, tuple[smt.Term, ...]] | None = None,
        schedule: FloatingSchedule | None = None,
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
                    guards = tuple(smt.and_(included, self.same_group(node, candidate, row))
                                   for included, row in zip(guards, visit.source.rows, strict=True))
                values[trait.output] = self._aggregate_value(
                    node, trait, visit.source, guards, guards, visit.schedule)
                continue
            ordered = (trait.function == "stddev_samp" or
                       trait.floating_reduction and trait.function in {"sum", "avg"})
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
        schedule: FloatingSchedule | None = None,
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
            if trait.binary64_average and not final_mean and trait.state.source_type in INTEGER_TYPES:
                # Membership and DISTINCT have already inspected the
                # original integers. Different integers can round to
                # the same Double and must still contribute twice.
                if any(v.type != trait.state.source_type or v.average_metadata is not None
                       or v.binary64_state is not None for v in values):
                    raise RelationError("scheduled integer AVG requires its original raw inputs")
                promote = self.scalar.arithmetic_proof.promote_integer
                values = tuple(Value("Double", v.is_null, promote(v.value, v.type, "Double"))
                               for v in values)
            if schedule is None or any(v.type != trait.output_type or v.average_metadata is not None
                                       or (v.binary64_state is not None and not final_mean) for v in values):
                raise RelationError("floating reduction requires scheduled inputs of the same type")
            if trait.function in {"min", "max"}:
                return aggregate_kernel.floating_extremum(trait, values, non_null, schedule.choose_peer())
            reverse = schedule.reverse_sum if trait.function == "sum" else ()
            return aggregate_kernel.binary64_total(trait, values, non_null, self.scalar.binary64, schedule.merges,
                                                   reverse, phase=node.phase)
        if trait.function == "some":
            return aggregate_kernel.some(trait, values, non_null, source.ordinals)
        if trait.interval_sum and node.phase == "intermediate":
            from .stage_validation import interval_sum_source
            scan, increment = interval_sum_source(self.context.snapshot.plan.node_map(), node)
            # Use the entire scan, including rows assigned to other tasks.
            size = len(self.database.relations[scan.table].rows)
            return aggregate_kernel.interval_partial(values, non_null, size, increment)
        if (
            trait.function == "sum"
            and decimal.is_type(trait.output_type)
            and (node.id, trait.output) in self.context.decimal_sum_state_consumers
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
                (node.id, trait.output) in self.context.decimal_sum_state_producers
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

    def same_group(self, node: Aggregate, left: Row, right: Row) -> smt.Term:
        return smt.and_(
            *(
                self.scalar.same_group(left.values[key], right.values[key])
                for key in node.keys
            )
        )


def key_classes(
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
