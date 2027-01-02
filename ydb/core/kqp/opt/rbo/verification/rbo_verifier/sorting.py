"""Encode sort, merge and aggregate visitation as families of executions.

The strategy picks between enumeration, bounded ordinals and networks.
Merge must also preserve the relative order of each producer's stream."""

from __future__ import annotations

from dataclasses import replace
from itertools import permutations
from math import factorial
from typing import Iterator

from . import construction, keys as key_facts, ordering, smt, sort_network_rows, sort_strategy
from .errors import RelationError
from .ir import Sort, SortOrder
from .limit import covers_all_slots
from .observation import live_row_indices
from .rows import BoundedChoice, Outcome, Relation, RelationFamily, live_row_count, map_family, merge_choices


def _choose_sort_encoding(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    *,
    compact_prefix: bool,
    requested: sort_strategy.Encoding,
    nested: bool = False,
) -> sort_strategy.Plan:
    """Measure the input without allocating symbols; delegate policy decisions."""

    if not order:
        raise RelationError("sort order must not be empty")
    ordering.require_order_columns(source.columns, order, "sort")
    unique_order = all(
        key_facts.order_covers_unique_key(outcome.relation, order)
        for outcome in source.outcomes
    )
    live_counts = tuple(live_row_count(outcome.relation) for outcome in source.outcomes)
    trivial = all(count <= 1 for count in live_counts)
    costs = sort_strategy.Costs(
        row_pairs=sum(construction.unordered_pairs(count) for count in live_counts),
        comparators=sum(sort_network_rows.network_cost(count) for count in live_counts),
        payload_cells=sum(
            sort_network_rows.network_payload_cells(outcome.relation)
            for outcome in source.outcomes
        ),
        key_columns=len(order),
        unique_order=unique_order,
        enumerated=(len(source.outcomes) == 1 and ordering.use_enumerated_sequences(source)
                    and (not nested or requested == "enumerated")),
        trivial=trivial,
        largest_input=max(live_counts),
        # The modeled StageGraph has two producer tasks. This is a cost hint,
        # not a Sort semantic assumption: a compact prefix reduces Merge work.
        merge_pairs=(
            max((construction.unordered_pairs(2 * count) for count in live_counts), default=0)
            if compact_prefix else 0
        ),
    )
    limits = sort_strategy.Limits(
        construction.MAX_RELATION_ROW_PAIRS, construction.MAX_SORT_NETWORK_COMPARATORS,
        construction.MAX_SORT_NETWORK_PAYLOAD_CELLS, construction.MAX_SORT_NETWORK_KEY_COLUMNS,
    )
    try:
        return sort_strategy.choose(costs, limits, requested)
    except ValueError as error:
        raise RelationError(str(error)) from error


def prefer_nested_ordinals(source: RelationFamily, *, union_input: bool = False) -> bool:
    """Avoid multiplying permutations of a complete, successful input."""
    item = source.outcomes[0]
    minimum = 2 if union_input else 3
    return len(source.outcomes) == 1 and len(item.relation.rows) >= minimum and item.error == smt.FALSE


def preserves_union_slots(source: RelationFamily, sort: Sort) -> bool:
    """Can an unordered union use the input rows of this nested Sort?

    The ordinal encodings retain every row in the same slot. Every
    legal input admits a tie-respecting order. If all rows fit, sorting
    can add only positions that the unordered union never reads. Keep
    encodings that physically permute the slots on the reference path.
    """
    if sort.phase != "undefined" or not prefer_nested_ordinals(source, union_input=True):
        return False
    slots = len(source.outcomes[0].relation.rows)
    if sort.limit is not None and not covers_all_slots(sort.limit, slots):
        return False
    plan = _choose_sort_encoding(source, sort.order, compact_prefix=False, requested="auto", nested=True)
    return plan.encoding in {"trivial", "unique", "ordinals", "priorities"}


def sort_family(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    script: smt.Script,
    decision: str,
    *,
    compact_prefix: bool = False,
    nested: bool = False,
    encoding: sort_strategy.Encoding = "auto",
) -> RelationFamily:
    """All tie-respecting sequences, with an independently selected exact encoding.

    Enumerated permutations are the tiny-domain reference. Bounded ordinals,
    free tie priorities and compare-exchange networks represent the same
    sequence language. A unique key permits deterministic predecessor ranks.
    """

    # Local TopSort permutations multiply across producers at Merge.
    # Bounded ordinals avoid copying those combinations into a later
    # union, merge or sort. Keep tiny terminal orders quantifier-free.
    plan = _choose_sort_encoding(source, order, compact_prefix=compact_prefix, requested=encoding, nested=nested)
    if plan.encoding == "trivial":
        return map_family(source, lambda relation: Relation(
            relation.columns, relation.rows, sequence=True, order=order,
            null_safe_unique_key=relation.null_safe_unique_key,
            task_partition_key=relation.task_partition_key,
        ))
    if plan.encoding in {"unique", "priorities"}:
        return _ranked_family(source, order, script, decision, unique=plan.encoding == "unique")
    if plan.encoding == "enumerated":
        return _enumerated_sort_family(source, order, decision)
    if plan.encoding == "network":
        return sort_network_rows.network_family(source, order, script, decision, deterministic_ties=plan.unique_order)
    return _ordinal_sort_family(source, order, script, decision)


def _ordinal_sort_family(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    script: smt.Script,
    decision: str,
) -> RelationFamily:
    """Constrain each live row to one tie-respecting ordinal permutation."""

    outcomes: list[Outcome] = []
    for source_outcome in source.outcomes:
        relation = source_outcome.relation
        columns = {column.name for column in relation.columns}
        missing = [item.column for item in order if item.column not in columns]
        if missing:
            raise RelationError(f"sort columns are absent: {', '.join(missing)}")
        ordinals, choices = ordering.fresh_ordinals(
            script,
            f"{decision}:ordinal",
            relation.rows,
            candidate_order=order,
        )
        outcomes.append(
            Outcome(
                smt.and_(
                    source_outcome.enabled,
                    ordering.ordinal_constraints(relation.rows, ordinals, order),
                ),
                Relation(
                    relation.columns,
                    relation.rows,
                    sequence=True,
                    order=order,
                    ordinals=ordinals,
                    null_safe_unique_key=relation.null_safe_unique_key,
                    task_partition_key=relation.task_partition_key,
                ),
                source_outcome.error,
                source_outcome.decisions,
                merge_choices(source_outcome.choices, choices),
            )
        )
    return RelationFamily(tuple(outcomes))


def _ranked_family(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    script: smt.Script,
    decision: str,
    *,
    unique: bool,
) -> RelationFamily:
    """Order by strict predecessor count, then by a free priority and slot.

    Equal keys have identical predecessor sets. Distinct present keys
    have strictly increasing counts. Every tie permutation has a priority
    assignment and equal priorities fall back to input slot. Consumers
    observe relative order and compress gaps when slicing the sequence.
    A certified unique key needs no tie choices.
    """

    outcomes: list[Outcome] = []
    for source_outcome in source.outcomes:
        relation = source_outcome.relation
        if unique and not key_facts.order_covers_unique_key(relation, order):
            raise RelationError("unique order does not cover its certified key")
        live_indices = live_row_indices(relation.rows)
        choices = ()
        enabled = source_outcome.enabled
        if not unique:
            priorities, slots = ordering.fresh_ordinals(script, f"{decision}:priority", relation.rows)
            choices = tuple(replace(choice, candidate=smt.ZERO) for choice in slots)
            enabled = smt.and_(enabled, *(clause for choice in choices for clause in choice.range_constraints()))
            radix = smt.int_value(len(live_indices))
        less = ordering.row_comparator(order)
        ordinals = [smt.ZERO] * len(relation.rows)
        for slot, index in enumerate(live_indices):
            row = relation.rows[index]
            predecessor_count = smt.add(
                *(
                    smt.ite(
                        smt.and_(
                            relation.rows[other].present,
                            less(relation.rows[other], row),
                        ),
                        smt.ONE,
                        smt.ZERO,
                    )
                    for other in live_indices
                    if other != index
                )
            )
            if unique:
                ordinals[index] = smt.ite(row.present, predecessor_count, smt.ZERO)
            else:
                rank = smt.add(smt.mul(predecessor_count, radix), priorities[index])
                ordinals[index] = smt.add(smt.mul(rank, radix), smt.int_value(slot))
        outcomes.append(
            Outcome(
                enabled,
                Relation(
                    relation.columns,
                    relation.rows,
                    sequence=True,
                    order=order,
                    ordinals=tuple(ordinals),
                    null_safe_unique_key=relation.null_safe_unique_key,
                    task_partition_key=relation.task_partition_key,
                ),
                source_outcome.error,
                source_outcome.decisions,
                merge_choices(source_outcome.choices, choices),
            )
        )
    return RelationFamily(tuple(outcomes))


def _enumerated_sort_family(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    decision: str,
) -> RelationFamily:
    outcomes: list[Outcome] = []
    for source_outcome in source.outcomes:
        relation = source_outcome.relation
        columns = {column.name for column in relation.columns}
        missing = [item.column for item in order if item.column not in columns]
        if missing:
            raise RelationError(f"sort columns are absent: {', '.join(missing)}")
        for choice, permutation in enumerate(permutations(range(len(relation.rows)))):
            rows = tuple(relation.rows[index] for index in permutation)
            outcomes.append(
                Outcome(
                    smt.and_(source_outcome.enabled, ordering.rows_sorted(rows, order)),
                    Relation(
                        relation.columns,
                        rows,
                        sequence=True,
                        order=order,
                        null_safe_unique_key=relation.null_safe_unique_key,
                        task_partition_key=relation.task_partition_key,
                    ),
                    source_outcome.error,
                    source_outcome.decisions_with(decision, choice),
                    source_outcome.choices,
                )
            )
    return RelationFamily(tuple(outcomes))


# Sorting networks on two through four rows. A two-row input split
# into two partial arms already has four slots at the final merge.
_VISIT_COMPARATORS = {
    2: ((0, 1),),
    3: ((0, 1), (1, 2), (0, 1)),
    4: ((0, 1), (2, 3), (0, 2), (1, 3), (1, 2)),
}


def _small_visit(source: Outcome, script: smt.Script, decision: str) -> Outcome:
    """Visit an unordered bag in any order, with absent rows at the end.

    Sort by presence. When both rows are present the comparator may
    exchange them freely. To realize any desired order, assign its ranks
    to the input rows and make each switch imitate sorting by that rank
    within the present class. Conversely each switch only swaps whole
    rows, so no setting can add, drop or splice an occurrence.
    """
    relation = source.relation
    layout = sort_network_rows.network_layout(relation)
    rows = [layout.fields(relation.rows[i]) for i in live_row_indices(relation.rows)]
    choices = []
    for step, (i, j) in enumerate(_VISIT_COMPARATORS[len(rows)]):
        bit = script.fresh_constant(f"{decision}:swap:{step}", smt.INT)
        choices.append(BoundedChoice(bit, 2, smt.ZERO))
        a, b = rows[i], rows[j]
        swap = smt.and_(b[0], smt.or_(smt.not_(a[0]), smt.eq(bit, smt.ONE)))
        rows[i] = (smt.or_(a[0], b[0]), *(smt.ite(swap, y, x) for x, y in zip(a[1:], b[1:], strict=True)))
        rows[j] = (smt.and_(a[0], b[0]), *(smt.ite(swap, x, y) for x, y in zip(a[1:], b[1:], strict=True)))
    script.register_quantified_choices((c.term, c.bound) for c in choices)
    result = replace(relation, rows=tuple(layout.row(row.__getitem__) for row in rows),
                     sequence=True, order=(), ordinals=None, present_prefix=True)
    return replace(source, relation=result, choices=merge_choices(source.choices, tuple(choices)))


def _group_visits(source: Outcome, script: smt.Script, decision: str, keys: tuple[str, ...]) -> Outcome | None:
    """Keep all orders inside blocks separated by literal integer group keys.

    Each permutation restricts to a permutation of each block. Conversely
    concatenating any such permutations realizes all those subsequences
    in one visit. Only the aggregate knows when this is sufficient.
    """
    relation = source.relation
    if (relation.sequence or relation.ordinals is not None or len(relation.rows) < 2
            or any(row.present != smt.TRUE for row in relation.rows)):
        return None
    fixed = tuple(k for k in keys if all(
        row.values[k].is_null == smt.FALSE and row.values[k].value.operation == "int" for row in relation.rows))
    if not fixed:
        return None
    blocks = {}
    for row in relation.rows:
        blocks.setdefault(tuple(row.values[k].value.atom for k in fixed), []).append(row)
    if len(blocks) == 1 or any(len(rows) > 1 and len(rows) not in _VISIT_COMPARATORS for rows in blocks.values()):
        return None
    visits, choices = [], []
    for i, rows in enumerate(blocks.values()):
        if len(rows) == 1:
            visits.extend(rows)
            continue
        block = replace(source, relation=replace(relation, rows=tuple(rows)), choices=())
        visit = _small_visit(block, script, f"{decision}:block:{i}")
        visits.extend(visit.relation.rows)
        choices.extend(visit.choices)
    result = replace(relation, rows=tuple(visits), sequence=True, order=(), present_prefix=True)
    return replace(source, relation=result, choices=merge_choices(source.choices, tuple(choices)))


def visitation_family(
    source: RelationFamily,
    script: smt.Script,
    decision: str,
    *,
    independent_keys: tuple[str, ...] = (),
) -> RelationFamily:
    """Materialize one shared aggregate input order, including physical state.

    Represented sequences keep their order. Small unordered inputs use
    scalar switches. Larger ones use one permutation rank per candidate
    and a bitonic payload network costing O(N log² N).
    """
    if source.sequence and all(outcome.relation.ordinals is None for outcome in source.outcomes):
        return source
    comparisons = sum(sort_network_rows.network_cost(live_row_count(outcome.relation)) for outcome in source.outcomes)
    payload_cells = sum(sort_network_rows.network_payload_cells(outcome.relation) for outcome in source.outcomes)
    if comparisons > construction.MAX_SORT_NETWORK_COMPARATORS or payload_cells > construction.MAX_SORT_NETWORK_PAYLOAD_CELLS:
        raise RelationError("aggregate visitation exceeds sorting-network construction audit bounds")
    if independent_keys and len(source.outcomes) == 1:
        visit = _group_visits(source.outcomes[0], script, decision, independent_keys)
        if visit is not None:
            return RelationFamily((visit,))
    if not source.sequence and all(live_row_count(o.relation) in _VISIT_COMPARATORS for o in source.outcomes):
        return RelationFamily(tuple(_small_visit(o, script, f"{decision}:{i}") for i, o in enumerate(source.outcomes)))
    return sort_network_rows.network_family(source, (), script, decision, preserve_input_order=source.sequence)


def _merge_network_producer_pairs(
    source: RelationFamily,
    groups: tuple[tuple[int, ...], ...],
) -> int:
    """Count symbolic producer-order pairs needed by a Merge network."""

    count = 0
    for outcome in source.outcomes:
        relation = outcome.relation
        if relation.ordinals is None:
            continue
        for group in groups:
            live = tuple(
                index
                for index in group
                if relation.rows[index].present != smt.FALSE
            )
            if any(
                relation.ordinals[index].operation != "int"
                for index in live
            ):
                count += construction.unordered_pairs(len(live))
    return count


def merge_family(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    groups: tuple[tuple[int, ...], ...],
    script: smt.Script,
    decision: str,
) -> RelationFamily:
    """Represent every sorted, producer-order-preserving interleaving."""

    ordering.require_order_columns(source.columns, order, "merge")
    indices = tuple(index for group in groups for index in group)
    row_count = len(source.outcomes[0].relation.rows) if source.outcomes else 0
    if sorted(indices) != list(range(row_count)):
        raise RelationError("merge producer groups do not partition the input rows")
    if any(
        len(outcome.relation.rows) != row_count
        for outcome in source.outcomes
    ):
        raise RelationError("merge outcomes have different row shapes")
    unique_order = all(
        key_facts.order_covers_unique_key(outcome.relation, order)
        for outcome in source.outcomes
    )
    pair_count = max(
        (
            construction.unordered_pairs(live_row_count(outcome.relation))
            for outcome in source.outcomes
        ),
        default=0,
    )
    unique_pair_count = sum(
        construction.unordered_pairs(live_row_count(outcome.relation))
        for outcome in source.outcomes
    )
    network_count = sum(
        sort_network_rows.network_cost(live_row_count(outcome.relation))
        for outcome in source.outcomes
    )
    payload_cells = sum(
        sort_network_rows.network_payload_cells(outcome.relation)
        for outcome in source.outcomes
    )
    producer_pair_count = _merge_network_producer_pairs(source, groups)
    network_fits = (
        network_count <= construction.MAX_SORT_NETWORK_COMPARATORS
        and payload_cells <= construction.MAX_SORT_NETWORK_PAYLOAD_CELLS
        and len(order) <= construction.MAX_SORT_NETWORK_KEY_COLUMNS
        and (
            unique_order
            or producer_pair_count <= construction.MAX_RELATION_ROW_PAIRS
        )
    )

    def use_network() -> RelationFamily:
        return sort_network_rows.network_family(
            source,
            order,
            script,
            decision,
            groups,
            deterministic_ties=unique_order,
        )

    if unique_order:
        if unique_pair_count <= construction.MAX_RELATION_ROW_PAIRS:
            return _ranked_family(source, order, script, decision, unique=True)
        if network_fits:
            return use_network()
        construction.require_row_pairs(
            unique_pair_count,
            "merge unique-order construction",
        )

    if pair_count > construction.MAX_RELATION_ROW_PAIRS:
        if network_fits:
            return use_network()
        construction.require_row_pairs(pair_count, "merge construction")

    interleavings = factorial(row_count)
    for group in groups:
        interleavings //= factorial(len(group))
    fixed_producer_orders = all(
        outcome.relation.ordinals is None
        or all(
            ordinal.operation == "int"
            for ordinal in outcome.relation.ordinals
        )
        for outcome in source.outcomes
    )
    if (
        fixed_producer_orders
        and interleavings * len(source.outcomes) <= construction.MAX_OUTCOME_ALTERNATIVES
    ):
        return _enumerated_merge_family(source, order, groups, decision)

    ordinal_pair_count = sum(
        construction.unordered_pairs(live_row_count(outcome.relation))
        + sum(
            (live := sum(
                outcome.relation.rows[index].present != smt.FALSE
                for index in group
            ))
            * (live - 1)
            for group in groups
        )
        for outcome in source.outcomes
    )
    if (
        ordinal_pair_count > construction.MAX_RELATION_ROW_PAIRS
        and network_fits
    ):
        return use_network()
    construction.require_row_pairs(
        ordinal_pair_count,
        "merge ordinal construction",
    )

    outcomes: list[Outcome] = []
    for source_outcome in source.outcomes:
        relation = source_outcome.relation
        if len(relation.rows) != row_count:
            raise RelationError("merge outcomes have different row shapes")
        columns = {column.name for column in relation.columns}
        missing = [item.column for item in order if item.column not in columns]
        if missing:
            raise RelationError(f"merge columns are absent: {', '.join(missing)}")

        ordinals, choices = ordering.fresh_ordinals(
            script,
            f"{decision}:ordinal",
            relation.rows,
        )
        constraints = [
            ordering.ordinal_constraints(relation.rows, ordinals, order)
        ]
        input_ordinals = relation.ordinals
        for group in groups:
            live_group = tuple(
                (position, index)
                for position, index in enumerate(group)
                if relation.rows[index].present != smt.FALSE
            )
            for left_position, left_index in live_group:
                for right_position, right_index in live_group:
                    if left_index == right_index:
                        continue
                    left_input = (
                        input_ordinals[left_index]
                        if input_ordinals is not None
                        else smt.int_value(left_position)
                    )
                    right_input = (
                        input_ordinals[right_index]
                        if input_ordinals is not None
                        else smt.int_value(right_position)
                    )
                    constraints.append(
                        smt.or_(
                            smt.not_(
                                smt.and_(
                                    relation.rows[left_index].present,
                                    relation.rows[right_index].present,
                                    smt.lt(left_input, right_input),
                                )
                            ),
                            smt.lt(ordinals[left_index], ordinals[right_index]),
                        )
                    )
        outcomes.append(
            Outcome(
                smt.and_(source_outcome.enabled, *constraints),
                Relation(
                    relation.columns,
                    relation.rows,
                    sequence=True,
                    order=order,
                    ordinals=ordinals,
                    null_safe_unique_key=relation.null_safe_unique_key,
                    task_partition_key=relation.task_partition_key,
                ),
                source_outcome.error,
                source_outcome.decisions,
                merge_choices(source_outcome.choices, choices),
            )
        )
    return RelationFamily(tuple(outcomes))


def _enumerated_merge_family(
    source: RelationFamily,
    order: tuple[SortOrder, ...],
    groups: tuple[tuple[int, ...], ...],
    decision: str,
) -> RelationFamily:
    outcomes: list[Outcome] = []
    for source_outcome in source.outcomes:
        relation = source_outcome.relation
        producer_groups = groups
        if relation.ordinals is not None:
            if any(ordinal.operation != "int" for ordinal in relation.ordinals):
                raise RelationError("enumerated merge requires concrete input ordinals")
            producer_groups = tuple(
                tuple(
                    sorted(
                        group,
                        key=lambda index: relation.ordinals[index].atom,
                    )
                )
                for group in groups
            )
        for choice, permutation in enumerate(_interleavings(producer_groups)):
            rows = tuple(relation.rows[index] for index in permutation)
            outcomes.append(
                Outcome(
                    smt.and_(source_outcome.enabled, ordering.rows_sorted(rows, order)),
                    Relation(
                        relation.columns,
                        rows,
                        sequence=True,
                        order=order,
                        null_safe_unique_key=relation.null_safe_unique_key,
                        task_partition_key=relation.task_partition_key,
                    ),
                    source_outcome.error,
                    source_outcome.decisions_with(decision, choice),
                    source_outcome.choices,
                )
            )
    return RelationFamily(tuple(outcomes))


def _interleavings(
    groups: tuple[tuple[int, ...], ...],
) -> Iterator[tuple[int, ...]]:
    def visit(
        prefix: tuple[int, ...],
        cursors: tuple[int, ...],
    ) -> Iterator[tuple[int, ...]]:
        if all(cursor == len(group) for cursor, group in zip(cursors, groups)):
            yield prefix
            return
        for index, group in enumerate(groups):
            cursor = cursors[index]
            if cursor == len(group):
                continue
            next_cursors = list(cursors)
            next_cursors[index] += 1
            yield from visit(prefix + (group[cursor],), tuple(next_cursors))

    yield from visit((), tuple(0 for _ in groups))
