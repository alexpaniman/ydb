"""Shared premises for changing the shape of a logical subquery.

These functions check local conditions on order, invocation fields and
empty groups. The caller must still check the full transformed plans.
"""

from dataclasses import replace
from itertools import count

from .analysis import _project_effects
from .ir import (
    Aggregate, Expr, Filter, Join, LateralApply, Limit, Project, Projection, Sort, UnionAll,
    _total_probe_expression, plan_node_inputs,
)


def copy_column(name, source):
    return Projection(name, Expr("column", column=source))


def projection_chain(nodes, node):
    wrappers = []
    while isinstance(node, Project):
        effects = _project_effects(node)
        if (node.logical_window or effects.ranks or effects.row_windows or effects.partition_windows
                or any(c.require_total or c.error_on_null or c.require_at_most_one is not None for c in node.columns)):
            return (), None
        wrappers.append(node)
        node = nodes[node.input]
    return reversed(wrappers), node


def empty_group_columns(traits, domain_fields):
    columns = list(domain_fields)
    for trait in traits:
        column = copy_column(trait.output, trait.output)
        if trait.function == "count":
            zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
            restored = Expr("if_present", (column.expression, Expr("bound", depth=0), zero), result_type="Uint64", nullable=False)
            column = replace(column, expression=restored)
        columns.append(column)
    return tuple(columns)


def is_scalar_group(group):
    return (isinstance(group, Aggregate) and not group.keys and group.phase == "undefined" and not group.distinct_all
            and all(not t.unwrap and t.function in {"count", "sum", "avg", "min", "max"}
                    and (t.function == "count" or t.output_nullable) for t in group.aggregates))


def grouped_aggregate(group, source, keys, input_schema):
    # Each produced group is nonempty. The left join will restore the
    # scalar aggregate's missing-row result for keys with no input.
    traits = tuple(t if t.function == "count" else replace(t, output_nullable=input_schema[t.input].nullable)
                   for t in group.aggregates)
    return replace(group, input=source, keys=keys, aggregates=traits)


def subquery_form(snapshot, nodes, keep, subplans):
    plan = replace(snapshot.plan, nodes=tuple(n for i, n in nodes.items() if i in keep), subplans=subplans)
    return replace(snapshot, plan=plan)


def fresh_names(validated):
    plan = validated.snapshot.plan
    used = {n.id for n in plan.nodes} | {s.binding for s in plan.subplans} | {
        name for schema in validated.schemas.values() for name in schema
    }
    ids = count()

    def fresh(label):
        name = f"$subquery.{label}.{next(ids)}"
        while name in used:
            name = f"$subquery.{label}.{next(ids)}"
        return name

    return fresh


def bag_consumer(node, *, checked_counts=False, total=_total_probe_expression):
    if isinstance(node, Project):
        return not node.logical_window and all(
            total(c.expression) and not c.error_on_null
            and not c.require_total and (checked_counts or c.require_at_most_one is None) for c in node.columns
        )
    if isinstance(node, (Join, Filter)):
        return total(node.predicate)
    if isinstance(node, Sort):
        return node.phase == "undefined" and node.limit is None
    if isinstance(node, Aggregate):
        return node.phase == "undefined" and all(t.function in {"count", "min", "max", "distinct"} and not t.unwrap
                                                 and t.state is None for t in node.aggregates)
    return isinstance(node, UnionAll)


def positive_prefix(limit):
    return (isinstance(limit, Limit) and limit.phase == "undefined" and not limit.ensure_at_most_one
            and limit.offset is None and limit.count.kind == "literal" and limit.count.value > 0)


def _singleton_prefix(limit, nodes):
    """A positive prefix cannot select between rows of a global aggregate."""
    if not positive_prefix(limit):
        return False
    _, group = projection_chain(nodes, nodes[limit.input])
    return is_scalar_group(group)


def _numbered_bag(project):
    """A keyed ROW_NUMBER chooses its own order among peers.

    With neither partition nor order keys it can observe the incoming
    sequence. Refuse mixed windows and projections with other effects.
    """
    ranks = [c.expression for c in project.columns if c.expression.kind == "window_row_number"]
    return (len(ranks) == 1 and bool(ranks[0].partition_by or ranks[0].order_by)
            and all(c.expression.kind in {"column", "window_row_number"} and not c.require_total
                    and not c.error_on_null and c.require_at_most_one is None for c in project.columns))


def bag_observed_nodes(validated, nodes, *, checked_counts=False, stable_group=None, total=_total_probe_expression,
                        bag_roots=(), allow_row_number=False, expand_lateral=False):
    # Every consumer of a replaced relation must tolerate a change in row
    # visitation. A single LIMIT, window or checked projection on any path
    # can expose it, including on a second use of a shared relation.
    safe = {validated.snapshot.plan.root: True}
    safe.update(dict.fromkeys(bag_roots, True))
    for ident in reversed(validated.schemas):
        # A count guard above the rewrite stays on its actual rows. The
        # independent signature comparison must also prove this guard total.
        node = nodes[ident]
        carries_bag = safe.get(ident, False)
        if carries_bag:
            if isinstance(node, Aggregate) and stable_group is not None:
                carries_bag = node.phase == "undefined" and stable_group(ident)
            elif isinstance(node, Limit) and stable_group is not None:
                carries_bag = _singleton_prefix(node, nodes)
            elif allow_row_number and isinstance(node, Project) and node.logical_window:
                carries_bag = _numbered_bag(node)
            elif expand_lateral and isinstance(node, LateralApply):
                # The caller must expand the invocation and prove the
                # entire resulting bag, including all producer checks.
                carries_bag = True
            else:
                carries_bag = bag_consumer(node, checked_counts=checked_counts, total=total)
        for child in plan_node_inputs(node):
            safe[child] = safe.get(child, True) and carries_bag
    return safe


def copy_origins(node, nodes, schemas):
    """Follow row-preserving column copies to a common producer."""
    fields = {k: k for k in schemas[node.id]}
    while isinstance(node, Project) and not node.logical_window:
        if any(c.expression.kind != "column" or c.error_on_null or c.require_total
               or c.require_at_most_one is not None for c in node.columns):
            break
        aliases = {c.output: c.expression.column for c in node.columns}
        fields = {k: aliases[v] for k, v in fields.items()}
        node = nodes[node.input]
    return node.id, fields
