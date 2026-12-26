"""Encode a permutation of entire symbolic rows with a sorting network.

The shared comparator works on a packed payload. It must move every field
of a row together, including NULL, aggregate state and choice metadata."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, TypeAlias

from . import construction, floating, keys as key_facts, ordering, smt, sort_network
from .errors import RelationError
from .ir import Column, SortOrder
from .observation import live_row_indices
from .rows import (
    BoundedChoice, Occurrence, Outcome, PartitionFact, Relation, RelationFamily, Row, common_partition_facts,
    live_row_count, merge_choices,
)
from .scalar import DecimalAverageState, IntegralAverageState, Value
from .types import is_decimal_type, smt_sort


@dataclass(frozen=True, slots=True)
class _DecimalAverageStateLayout:
    sum_type: str
    sum_lane: int
    count_lane: int
    finite_abs_bound: int
    count_bound: int


@dataclass(frozen=True, slots=True)
class _IntegralAverageStateLayout:
    count_lane: int
    minimum_lane: int
    maximum_lane: int
    total_lane: int
    positive_total_lane: int
    count_bound: int


_SortingAverageStateLayout: TypeAlias = (
    _DecimalAverageStateLayout | _IntegralAverageStateLayout
)


@dataclass(frozen=True, slots=True)
class _SortingNetworkColumnLayout:
    column: Column
    null_lane: int
    value_lane: int
    decimal_finite_abs_bound: int | None
    average_metadata: _SortingAverageStateLayout | None = None
    binary64_state: tuple[type[floating.State], tuple[int, ...]] | None = None


@dataclass(frozen=True, slots=True)
class _SortingNetworkLayout:
    lane_sorts: tuple[str, ...]
    columns: tuple[_SortingNetworkColumnLayout, ...]
    occurrence: Occurrence | None
    partition_facts: frozenset[PartitionFact]

    def fields(self, row: Row) -> tuple[smt.Term, ...]:
        lanes: list[smt.Term] = [row.present]
        for column in self.columns:
            value = row.values[column.column.name]
            lanes.extend((value.is_null, value.value))
            state_layout = column.average_metadata
            if isinstance(state_layout, _DecimalAverageStateLayout):
                state = value.average_metadata
                if not isinstance(state, DecimalAverageState):
                    raise RelationError(
                        "sorting network row lost its Decimal avg state"
                    )
                lanes.extend((state.sum, state.count))
            elif isinstance(state_layout, _IntegralAverageStateLayout):
                state = value.average_metadata
                if not isinstance(state, IntegralAverageState):
                    raise RelationError(
                        "sorting network row lost its integral avg state"
                    )
                lanes.extend((state.count, state.minimum, state.maximum, state.total, state.positive_total))
            if column.binary64_state is not None:
                state = value.binary64_state
                if type(state) is not column.binary64_state[0]:
                    raise RelationError("sorting network row lost its binary64 physical state")
                lanes.extend(floating.state_terms(state))
        return tuple(lanes)

    @staticmethod
    def value(
        read: Callable[[int], smt.Term],
        column: _SortingNetworkColumnLayout,
    ) -> Value:
        average_state = None
        state_layout = column.average_metadata
        if isinstance(state_layout, _DecimalAverageStateLayout):
            average_state = DecimalAverageState(
                sum_type=state_layout.sum_type,
                sum=read(state_layout.sum_lane),
                count=read(state_layout.count_lane),
                finite_abs_bound=state_layout.finite_abs_bound,
                count_bound=state_layout.count_bound,
            )
        elif isinstance(state_layout, _IntegralAverageStateLayout):
            average_state = IntegralAverageState(
                count=read(state_layout.count_lane),
                minimum=read(state_layout.minimum_lane),
                maximum=read(state_layout.maximum_lane),
                total=read(state_layout.total_lane),
                positive_total=read(state_layout.positive_total_lane),
                count_bound=state_layout.count_bound,
            )
        binary64_state = None
        if column.binary64_state is not None:
            kind, lanes = column.binary64_state
            binary64_state = floating.unpack_state(kind, tuple(read(lane) for lane in lanes))
        return Value(
            column.column.type,
            read(column.null_lane),
            read(column.value_lane),
            column.decimal_finite_abs_bound,
            average_state,
            binary64_state=binary64_state,
        )

    def row(self, read: Callable[[int], smt.Term]) -> Row:
        return Row(
            read(0),
            {c.column.name: self.value(read, c) for c in self.columns},
            self.occurrence,
            self.partition_facts,
        )


@dataclass(frozen=True, slots=True)
class _SortingNetworkRowCodec:
    """Pack one complete semantic row into one exact SMT datatype value."""

    layout: _SortingNetworkLayout
    product: smt.ProductSort

    @classmethod
    def create(
        cls,
        relation: Relation,
        script: smt.Script,
        hint: str,
    ) -> "_SortingNetworkRowCodec":
        layout = network_layout(relation)
        return cls(
            layout,
            script.fresh_product_sort(hint, layout.lane_sorts),
        )

    def pack(self, row: Row) -> smt.Term:
        return self.product.pack(*self.layout.fields(row))

    def key_row(
        self,
        payload: smt.Term,
        order: tuple[SortOrder, ...],
    ) -> Row:
        by_name = {
            column.column.name: column
            for column in self.layout.columns
        }
        return Row(
            self.product.select(payload, 0),
            {
                item.column: self.layout.value(lambda lane: self.product.select(payload, lane), by_name[item.column])
                for item in order
            },
        )

    def unpack(self, payload: smt.Term) -> Row:
        return self.layout.row(lambda lane: self.product.select(payload, lane))


@dataclass(frozen=True, slots=True)
class _SortingNetworkItem:
    payload: smt.Term
    tie_rank: smt.Term


def network_cost(row_count: int) -> int:
    return (
        0
        if row_count <= 1
        else sort_network.comparator_count(row_count)
    )


def network_payload_cells(relation: Relation) -> int:
    row_count = live_row_count(relation)
    if row_count <= 1:
        return 0
    try:
        lane_count = len(network_layout(relation).lane_sorts)
    except RelationError:
        # The ordinal encoding may still represent this relation exactly.
        return construction.MAX_SORT_NETWORK_PAYLOAD_CELLS + 1
    return row_count * lane_count


def network_layout(relation: Relation) -> _SortingNetworkLayout:
    rows = tuple(
        relation.rows[index]
        for index in live_row_indices(relation.rows)
    )
    if not rows:
        raise RelationError("sorting network row layout requires a live row")

    lane_sorts: list[str] = [smt.BOOL]
    columns: list[_SortingNetworkColumnLayout] = []
    for column in relation.columns:
        try:
            values = tuple(row.values[column.name] for row in rows)
        except KeyError as error:
            raise RelationError(
                f"sorting network row is missing column {column.name!r}"
            ) from error
        if any(value.type != column.type for value in values):
            raise RelationError(
                f"sorting network mixed scalar types for column {column.name!r}"
            )
        value_sort = smt_sort(column.type)
        if any(
            value.is_null.sort != smt.BOOL
            or value.value.sort != value_sort
            for value in values
        ):
            raise RelationError(
                f"sorting network mixed SMT lane sorts for column {column.name!r}"
            )

        null_lane = len(lane_sorts)
        value_lane = null_lane + 1
        lane_sorts.extend((smt.BOOL, value_sort))
        finite_bounds = tuple(
            value.decimal_finite_abs_bound
            for value in values
        )
        finite_abs_bound = (
            None
            if any(bound is None for bound in finite_bounds)
            else max(
                bound
                for bound in finite_bounds
                if bound is not None
            )
        )

        states = tuple(value.average_metadata for value in values)
        present_states = tuple(state for state in states if state is not None)
        if present_states and len(present_states) != len(states):
            raise RelationError(
                "sorting network mixed AVG state and scalar values"
            )
        average_state_layout = None
        if present_states:
            first_state = present_states[0]
            if any(
                type(state) is not type(first_state)
                for state in present_states[1:]
            ):
                raise RelationError("sorting network mixed AVG state layouts")
            if isinstance(first_state, DecimalAverageState):
                decimal_states = tuple(
                    state
                    for state in present_states
                    if isinstance(state, DecimalAverageState)
                )
                if any(
                    state.sum_type != first_state.sum_type
                    or state.sum.sort != first_state.sum.sort
                    or state.count.sort != first_state.count.sort
                    for state in decimal_states[1:]
                ):
                    raise RelationError(
                        "sorting network mixed Decimal avg state layouts"
                    )
                if (
                    not is_decimal_type(first_state.sum_type)
                    or first_state.sum.sort != smt_sort(first_state.sum_type)
                    or first_state.count.sort != smt.INT
                    or any(
                        type(state.finite_abs_bound) is not int
                        or state.finite_abs_bound < 0
                        or type(state.count_bound) is not int
                        or state.count_bound < 0
                        for state in decimal_states
                    )
                ):
                    raise RelationError(
                        "sorting network Decimal avg state has an invalid layout"
                    )
                sum_lane = len(lane_sorts)
                count_lane = sum_lane + 1
                lane_sorts.extend((first_state.sum.sort, first_state.count.sort))
                average_state_layout = _DecimalAverageStateLayout(
                    first_state.sum_type,
                    sum_lane,
                    count_lane,
                    max(state.finite_abs_bound for state in decimal_states),
                    max(state.count_bound for state in decimal_states),
                )
            elif isinstance(first_state, IntegralAverageState):
                integral_states = tuple(
                    state
                    for state in present_states
                    if isinstance(state, IntegralAverageState)
                )
                if (
                    any(
                        state.count.sort != smt.INT
                        or state.minimum.sort != smt.INT
                        or state.maximum.sort != smt.INT
                        or state.total.sort != smt.INT
                        or state.positive_total.sort != smt.INT
                        or type(state.count_bound) is not int
                        or state.count_bound < 0
                        for state in integral_states
                    )
                ):
                    raise RelationError(
                        "sorting network integral avg state has an invalid layout"
                    )
                count_lane = len(lane_sorts)
                minimum_lane = count_lane + 1
                maximum_lane = count_lane + 2
                total_lane = maximum_lane + 1
                positive_total_lane = total_lane + 1
                lane_sorts.extend((smt.INT,) * 5)
                average_state_layout = _IntegralAverageStateLayout(
                    count_lane,
                    minimum_lane,
                    maximum_lane,
                    total_lane,
                    positive_total_lane,
                    max(state.count_bound for state in integral_states),
                )
            else:
                raise RelationError(
                    "sorting network received unsupported AVG metadata"
                )

        binary64_layout = None
        binary64_states = tuple(value.binary64_state for value in values)
        if any(state is not None for state in binary64_states):
            first = binary64_states[0]
            if (not isinstance(first, (floating.VarianceState, floating.AverageState))
                    or any(type(state) is not type(first) for state in binary64_states)):
                raise RelationError("sorting network mixed binary64 physical state layouts")
            if any(value.average_metadata is not None or value.decimal_sum_state is not None for value in values):
                raise RelationError("binary64 physical state cannot carry legacy aggregate metadata")
            fields = floating.state_terms(first)
            binary64_layout = type(first), tuple(range(len(lane_sorts), len(lane_sorts) + len(fields)))
            lane_sorts.extend(smt.INT for _ in fields)
        columns.append(
            _SortingNetworkColumnLayout(
                column,
                null_lane,
                value_lane,
                finite_abs_bound,
                average_state_layout,
                binary64_layout,
            )
        )

    occurrence = (
        rows[0].occurrence
        if all(row.occurrence == rows[0].occurrence for row in rows[1:])
        else None
    )
    return _SortingNetworkLayout(
        tuple(lane_sorts),
        tuple(columns),
        occurrence,
        common_partition_facts(rows),
    )


def network_family(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    script: smt.Script,
    decision: str,
    producer_groups: tuple[tuple[int, ...], ...] | None = None,
    *,
    deterministic_ties: bool = False,
    preserve_input_order: bool = False,
) -> RelationFamily:
    """Sort exactly with a compact, fixed-topology compare-exchange network.

    One finite permutation rank travels with each candidate row. SQL keys
    dominate that rank; the rank only chooses among exact ties. A certified
    complete unique key permits fixed concrete ranks because present rows
    cannot tie. Otherwise all and only tie-respecting sequences are represented.
    Present rows dominate absent rows, so the fixed output slots form a present
    prefix that ordered Limit can slice without constructing every row pair.

    Merge additionally orders the ranks along each producer's semantic
    sequence. Fixed producer orders use a chain; symbolic producer orders use
    one exact constraint per unordered pair. Both leave precisely the legal
    cross-producer interleavings.
    """

    ordering.require_order_columns(source.columns, order, "sort")
    if preserve_input_order and (not source.sequence or order or producer_groups is not None or deterministic_ties):
        raise RelationError("input-order materialization requires only one represented sequence")
    if deterministic_ties and any(
        not key_facts.order_covers_unique_key(outcome.relation, order)
        for outcome in source.outcomes
    ):
        raise RelationError(
            "deterministic sorting-network ties require a unique key"
        )
    outcomes: list[Outcome] = []
    for outcome_index, source_outcome in enumerate(source.outcomes):
        relation = source_outcome.relation
        columns = {column.name for column in relation.columns}
        missing = [item.column for item in order if item.column not in columns]
        if missing:
            raise RelationError(f"sort columns are absent: {', '.join(missing)}")

        live_indices = live_row_indices(relation.rows)
        rows = tuple(relation.rows[index] for index in live_indices)
        if not rows:
            outcomes.append(
                Outcome(
                    source_outcome.enabled,
                    Relation(
                        relation.columns,
                        (),
                        sequence=True,
                        order=order,
                        present_prefix=True,
                        null_safe_unique_key=relation.null_safe_unique_key,
                        task_partition_key=relation.task_partition_key,
                    ),
                    source_outcome.error,
                    source_outcome.decisions,
                    source_outcome.choices,
                )
            )
            continue
        if len(rows) == 1:
            outcomes.append(
                Outcome(
                    source_outcome.enabled,
                    Relation(
                        relation.columns,
                        rows,
                        sequence=True,
                        order=order,
                        present_prefix=True,
                        null_safe_unique_key=relation.null_safe_unique_key,
                        task_partition_key=relation.task_partition_key,
                    ),
                    source_outcome.error,
                    source_outcome.decisions,
                    source_outcome.choices,
                )
            )
            continue

        compact_index = {
            source_index: index
            for index, source_index in enumerate(live_indices)
        }
        tie_ranks: list[smt.Term] = []
        tie_choices: list[BoundedChoice] = []
        if preserve_input_order:
            tie_ranks.extend(
                smt.int_value(index) if relation.ordinals is None else relation.ordinals[index]
                for index in live_indices
            )
        elif deterministic_ties:
            tie_ranks.extend(
                smt.int_value(row_index) for row_index in range(len(rows))
            )
        else:
            for row_index in range(len(rows)):
                rank = script.fresh_constant(
                    f"{decision}:network:{outcome_index}:tie:{row_index}",
                    smt.INT,
                )
                tie_ranks.append(rank)
                tie_choices.append(BoundedChoice(rank, len(rows)))
            script.register_quantified_choices(
                (rank, len(rows))
                for rank in tie_ranks
            )

        constraints = [] if deterministic_ties or preserve_input_order else [smt.distinct(*tie_ranks)]
        if producer_groups is not None and not deterministic_ties:
            input_ordinals = relation.ordinals
            for group in producer_groups:
                members = tuple(
                    index
                    for index in group
                    if index in compact_index
                )
                concrete = (
                    input_ordinals is None
                    or all(
                        input_ordinals[index].operation == "int"
                        for index in members
                    )
                )
                if concrete:
                    ordered = (
                        members
                        if input_ordinals is None
                        else tuple(sorted(
                            members,
                            key=lambda index: input_ordinals[index].atom,
                        ))
                    )
                    if input_ordinals is not None:
                        ordinal_values = tuple(
                            input_ordinals[index].atom
                            for index in ordered
                        )
                        if len(set(ordinal_values)) != len(ordinal_values):
                            raise RelationError(
                                "merge producer input ordinals must be distinct"
                            )
                    constraints.extend(
                        smt.lt(
                            tie_ranks[compact_index[left]],
                            tie_ranks[compact_index[right]],
                        )
                        for left, right in zip(ordered, ordered[1:])
                    )
                    continue

                assert input_ordinals is not None
                for position, left in enumerate(members):
                    for right in members[position + 1 :]:
                        input_left = input_ordinals[left]
                        input_right = input_ordinals[right]
                        # Match the producer's symbolic order whenever both
                        # rows exist. Equal input ordinals carry no order,
                        # exactly as in the ordinal Merge representation.
                        constraints.append(
                            smt.or_(
                                smt.not_(smt.and_(
                                    relation.rows[left].present,
                                    relation.rows[right].present,
                                )),
                                smt.eq(input_left, input_right),
                                smt.eq(
                                    smt.lt(input_left, input_right),
                                    smt.lt(
                                        tie_ranks[compact_index[left]],
                                        tie_ranks[compact_index[right]],
                                    ),
                                ),
                            )
                        )

        codec = _SortingNetworkRowCodec.create(
            relation,
            script,
            f"{decision}:network:{outcome_index}:row",
        )
        before = script.fresh_defined_function(
            f"{decision}:network:{outcome_index}:before",
            (
                codec.product,
                smt.INT,
                codec.product,
                smt.INT,
            ),
            smt.BOOL,
            lambda parameters: _sorting_network_before(
                codec.key_row(parameters[0], order),
                parameters[1],
                codec.key_row(parameters[2], order),
                parameters[3],
                order,
            ),
        )
        items = [
            _SortingNetworkItem(codec.pack(row), rank)
            for row, rank in zip(rows, tie_ranks)
        ]
        padded_size = sort_network.padded_size(len(items))
        padding = _SortingNetworkItem(
            codec.pack(Row(smt.FALSE, rows[0].values)),
            smt.ZERO,
        )
        items.extend(padding for _ in range(padded_size - len(items)))
        for left_index, right_index, ascending in sort_network.comparators(
            len(rows)
        ):
            left = items[left_index]
            right = items[right_index]
            swap = (
                before(
                    right.payload,
                    right.tie_rank,
                    left.payload,
                    left.tie_rank,
                )
                if ascending
                else before(
                    left.payload,
                    left.tie_rank,
                    right.payload,
                    right.tie_rank,
                )
            )
            items[left_index] = _select_sorting_network_item(
                swap,
                right,
                left,
            )
            items[right_index] = _select_sorting_network_item(
                swap,
                left,
                right,
            )

        outcomes.append(
            Outcome(
                smt.and_(source_outcome.enabled, *constraints),
                Relation(
                    relation.columns,
                    tuple(
                        codec.unpack(item.payload)
                        for item in items[: len(rows)]
                    ),
                    sequence=True,
                    order=order,
                    present_prefix=True,
                    null_safe_unique_key=relation.null_safe_unique_key,
                    task_partition_key=relation.task_partition_key,
                ),
                source_outcome.error,
                source_outcome.decisions,
                merge_choices(
                    source_outcome.choices,
                    tuple(tie_choices),
                ),
            )
        )
    if not outcomes:
        raise RelationError("sorting network produced no outcomes")
    return RelationFamily(tuple(outcomes))


def _sorting_network_before(
    left: Row,
    left_tie_rank: smt.Term,
    right: Row,
    right_tie_rank: smt.Term,
    order: tuple[SortOrder, ...],
) -> smt.Term:
    """Whether one candidate precedes another in the network's total order."""

    both_present = smt.and_(left.present, right.present)
    return smt.or_(
        smt.and_(left.present, smt.not_(right.present)),
        smt.and_(
            both_present,
            smt.or_(
                ordering.row_less(left, right, order),
                smt.and_(
                    _sort_keys_equal(left, right, order),
                    smt.lt(left_tie_rank, right_tie_rank),
                ),
            ),
        ),
    )


def _sort_keys_equal(
    left: Row,
    right: Row,
    order: tuple[SortOrder, ...],
) -> smt.Term:
    return smt.and_(
        *(
            ordering.ordered_value_equal(
                left.values[item.column],
                right.values[item.column],
                item,
            )
            for item in order
        )
    )


def _select_sorting_network_item(
    condition: smt.Term,
    when_true: _SortingNetworkItem,
    when_false: _SortingNetworkItem,
) -> _SortingNetworkItem:
    if condition == smt.TRUE:
        return when_true
    if condition == smt.FALSE:
        return when_false
    return _SortingNetworkItem(
        smt.ite(
            condition,
            when_true.payload,
            when_false.payload,
        ),
        smt.ite(condition, when_true.tie_rank, when_false.tie_rank),
    )
