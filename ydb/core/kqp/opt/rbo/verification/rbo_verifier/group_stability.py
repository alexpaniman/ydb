"""Check that the result of a reduction is independent of traversal order.

Use only facts attached to the validated input plan. Try a conservative
cardinality estimate first. For a small expression graph, the bag algebra
can refine sums and counts. Callers must still establish input bag equality.
"""

from dataclasses import replace
from functools import cache

from . import decimal
from .aggregate_stability import AggregateFacts, aggregate_units, stable_aggregate
from .bounds import table_rows
from .ir import Aggregate, EmptySource, Filter, Join, Limit, OuterBind, Project, Scan, Sort, UnionAll, plan_node_inputs
from .join import shape
from .logical_algebra import input_cardinality_bound


def order_independent_groups(context, bound, work_limit):
    """Cache per-group certificates for reductions that can visit the same bag in a different order."""
    snapshot = context.snapshot
    nodes = snapshot.plan.node_map()
    tables = snapshot.table_map()
    # The bag algebra visits input occurrences. Bound its optional use on a
    # compact diamond before asking for a more precise per-group certificate.
    visits = {}
    for key in context.schemas:
        visits[key] = min(work_limit + 1, 1 + sum(visits[k] for k in plan_node_inputs(nodes[key])))

    @cache
    def max_rows(key) -> int | None:
        # A compact self-join DAG can square its row count at each node.
        # An excessive count is unknown, never a smaller finite bound.
        if visits[key] > work_limit:
            return None
        n = nodes[key]
        if isinstance(n, Scan):
            return table_rows(bound, tables[n.table])
        if isinstance(n, EmptySource) or isinstance(n, Aggregate) and n.at_most_one_row_per_task:
            return 1
        if isinstance(n, (Project, Filter, Sort, Aggregate, OuterBind)):
            return max_rows(n.input)
        if isinstance(n, Limit):
            rows = max_rows(n.input)
            return n.count.value if rows is None else min(n.count.value, rows)
        if isinstance(n, UnionAll):
            sizes = [max_rows(a.node) for a in n.inputs]
            return None if None in sizes else sum(sizes)
        if isinstance(n, Join):
            return shape(n.kind).max_rows(max_rows(n.left), max_rows(n.right))
        return None

    @cache
    def stable_group(key):
        n = nodes[key]
        schema = context.schemas[n.input]
        if n.may_flush or n.has_floating_keys(schema):
            return False

        def stable(rows):
            for trait in n.aggregates:
                # Final AVG/variance consumes private multi-row accumulator
                # states. An integral AVG partial can also expose its rounded
                # numerator. The completed-value certificate cannot cover either.
                if ((n.phase == "final" and trait.state is not None)
                        or (n.phase == "intermediate" and trait.state is not None and trait.state.kind != "decimal")):
                    return False
                if (trait.unwrap and n.phase == "final" and not n.keys and trait.function == "sum"
                        and trait.output_type == "Uint64" and schema[trait.input].type == "Uint64"):
                    trait = replace(trait, unwrap=False)  # fixed empty-input coalesce
                dtype = decimal.parse_type(schema[trait.input].type)
                amount = 10**dtype.precision - 1 if dtype is not None else None
                magnitude = rows * amount if amount is not None and rows is not None else None
                units = aggregate_units(trait, magnitude=None, divisor=1, converted=None)
                facts = AggregateFacts(finite_sum_bound=magnitude, units=units,
                                       finite_input_bound=amount if n.phase == "undefined" else None)
                if not stable_aggregate(trait, rows, facts):
                    return False
            return True

        if stable(max_rows(n.input)):
            return True
        if visits[key] > work_limit:
            return False
        # The pre-evaluation algebra checks all aggregate traits without a
        # scan-order assumption. It also tracks narrower Decimal sums through
        # aliases, joins and earlier grouping stages.
        if n.phase == "undefined" and input_cardinality_bound(snapshot, key, bound, context.schemas) is not None:
            return True
        rows = input_cardinality_bound(snapshot, n.input, bound, context.schemas, group_columns=n.keys)
        return rows is not None and stable(rows)

    return stable_group
