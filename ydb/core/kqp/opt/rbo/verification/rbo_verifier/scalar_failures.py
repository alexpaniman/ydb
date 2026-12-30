"""Which possible scalar failures must be observed on these symbolic rows?

An unconsumed result may never run. Preserve its exclusion until a
successful path avoiding the checked lookup can be ruled out.
"""

from dataclasses import replace

from . import smt
from .family_comparison import successful_family_reachable
from .global_scalar import GlobalUse, global_use
from .ir import Filter, Join, Limit, Sort
from .limit import slice_can_avoid
from .logical_scalar import (
    ReturnedPage, _requires_read, blocking_filter, comparison_input, filtered_lookup, matched_failure, read_conditions,
    result_source,
)
from .outcomes import MismatchBranch
from .relation import Evaluator
from .returned_scalars import required_failures
from .rows import Relation, RelationFamily, combine_families
from .scalar_inputs import counted_scalar


def _can_avoid_failure(evaluator, checked, side, complete_output, page, global_page):
    """Return a successful escape condition, or None without a demand proof."""
    nodes = evaluator.nodes
    values = [c for c in checked.columns if c.require_at_most_one is not None]
    if len(values) != 1 or not counted_scalar(nodes, checked, values[0], evaluator.schemas, allow_group_keys=True):
        return None
    if page is None and not nodes[checked.input].keys:
        use = global_page or global_use(evaluator.snapshot, evaluator.schemas)
        if use is not None and use.guard == checked.id:
            probe = use.probe.plan.root

            def no_read(relation):
                if use.skip:
                    # Every returned probe carries this same checked value.
                    # Tie order cannot change whether the page is empty.
                    size = smt.add(*(smt.ite(row.present, smt.ONE, smt.ZERO) for row in relation.rows))
                    return smt.not_(smt.lt(smt.int_value(use.skip), size))
                return smt.not_(smt.or_(*(_requires_read(row, evaluator.scalar, use.conditions)
                                          for row in relation.rows)))

            return successful_family_reachable(
                evaluator.node(probe), evaluator.scalar.script, f"{side}:empty_probe:{probe}",
                no_read,
            )
    value, count = values[0].output, values[0].require_at_most_one
    if not any(c.output == count and c.expression.kind == "column" and c.expression.column == count
               for c in checked.columns):
        return None
    if page is not None:
        join = nodes.get(page.join)
        if (not isinstance(join, Join) or join.kind != "left"
                or join.right != checked.id or value not in page.visible):
            return None
        order = page.probe_order(evaluator.schemas[join.left])

        def fails(row):
            cell = row.values[count]
            return smt.and_(smt.not_(cell.is_null), smt.lt(smt.ONE, cell.value))

        return successful_family_reachable(
            evaluator.node(join.id), evaluator.scalar.script, f"{side}:returned_page:{join.id}",
            lambda relation: slice_can_avoid(relation, order, page.skip, page.count, fails))
    if lookup := filtered_lookup(evaluator.snapshot, checked, value):
        # Evaluate the original plan for its output. For demand only,
        # match probes with the producer *before* its filter. The MIN
        # of two rows could otherwise erase the failing match itself.
        join, test = lookup
        conditions = read_conditions(test.predicate, evaluator.schemas[checked.id][value], {})
        if conditions is None:
            return None
        matches = combine_families(
            (evaluator.node(join.left), evaluator.node(checked.id)),
            lambda pair: evaluator._join(replace(join, right=checked.id), *pair, encoding="baseline"),
        )
        return successful_family_reachable(
            matches, evaluator.scalar.script, f"{side}:unfiltered_matches:{join.id}",
            lambda relation: smt.not_(matched_failure(relation, count, evaluator.scalar, conditions)))
    current, visible, _ = result_source(nodes, evaluator.snapshot.plan, through_computed=True)
    if isinstance(current, (Sort, Limit)):
        current = blocking_filter(evaluator.snapshot)
        if current is None:
            return None
    test = current if isinstance(current, Filter) else None
    join, predicate = comparison_input(nodes, test) if test else (current, None)
    if not isinstance(join, Join) or join.kind != "left" or join.right != checked.id:
        return None
    conditions = ()
    if test is not None:
        conditions = read_conditions(predicate, evaluator.schemas[checked.id][value], evaluator.schemas[join.left])
        if conditions is None:
            return None
    elif not complete_output or value not in visible:
        # A returned value must be read even if its payload is NULL.
        # A terminal slice could keep only rows from other groups.
        return None

    def safe_probe(relation: Relation):
        return smt.not_(matched_failure(relation, count, evaluator.scalar, conditions))

    # A sort in the scalar input can introduce several possible visit orders.
    # Count the error as inevitable only if none can successfully avoid it.
    return successful_family_reachable(evaluator.node(join.id), evaluator.scalar.script,
                                       f"{side}:unconditional_probe:{join.id}", safe_probe)


def demanded_error(
    evaluator: Evaluator,
    result: RelationFamily,
    exclusions: list[MismatchBranch],
    side: str,
    *,
    complete_output: bool,
    page: ReturnedPage | None = None,
    global_page: GlobalUse | None = None,
) -> RelationFamily:
    """Turn a matched checked lookup into a query error, irrespective of timing.

    The producer may also enforce cardinality before any probe, so retain
    the exclusion unless some failing lookup is unconditionally consumed.
    """
    relevant = [(i, b, site.node) for i, b in enumerate(exclusions) if (site := b.scalar_guard)
                and site.side == side and site.logical_producer]
    if not relevant or evaluator.snapshot.plan.subplans:
        return result
    if len(relevant) > 1:
        if not complete_output or page is not None or global_page is not None:
            return result
        demanded = required_failures(evaluator, side, {node: g for _, g, node in relevant})
        if demanded is None:
            return result
        # A mandatory error already determines the complete result.
        # Otherwise retain every possible failure at an unused producer.
        for index, guard, _ in relevant:
            exclusions[index] = guard.unread_failure(demanded)
        return RelationFamily(tuple(replace(o, error=smt.or_(o.error, demanded)) for o in result.outcomes))
    index, guard, node = relevant[0]
    safe = _can_avoid_failure(evaluator, evaluator.nodes[node], side,
                              complete_output, page, global_page)
    if safe is None:
        return result
    demanded = smt.and_(guard.predicate, smt.not_(safe))
    # Do not let a conditional congruence assume a total producer from
    # discharging just the unused-key exclusion.
    # A keyed page may hide even a matched group. Its own reduction
    # must preserve the prefix through the last requested position.
    # A global page can miss the shared value only if it is empty.
    exclusions[index] = guard.unread_failure(demanded, paged=page is not None)
    return RelationFamily(tuple(replace(o, error=smt.or_(o.error, demanded)) for o in result.outcomes))
