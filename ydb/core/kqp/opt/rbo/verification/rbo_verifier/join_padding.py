"""Trace one consumer's strict non-NULL requirements back to outer joins.

A field in a requirement set must be present for a row to reach this
consumer. On a given visit we may discard padding that violates such a
requirement. Every step must preserve the surviving multiplicities and
must not suppress an error on the discarded rows. Requirements are local
to the visit, including when another consumer uses the same producer.
"""

from dataclasses import replace

from . import decimal
from .effects import row_local, total_probe_expression
from .ir import Aggregate, Filter, Join, Project
from .predicate_facts import required_by_filter
from .types import INTEGER_TYPES


def consumers(plan):
    """Start only at total filters and inner joins, never at an outer ON."""
    if not any(isinstance(n, Join) and n.kind in {"left", "right", "full"} for n in plan.nodes):
        return {}
    calls = {c for s in plan.subplans for c in s.consumers}
    result = {}
    for node in plan.nodes:
        if node.id in calls:
            continue
        if isinstance(node, Join) and node.kind == "inner":
            # A key matching Decimal NaNs can still reject NULL.
            keys = frozenset(name for k in node.keys if not k.equal_nulls for name in (k.left, k.right))
        elif isinstance(node, Filter):
            keys = frozenset()
        else:
            continue
        if total_probe_expression(node.predicate):
            required = keys | required_by_filter(node.predicate)
            if required:
                result[node.id] = required
    return result


def _total(expr):
    return total_probe_expression(expr, decimal_arithmetic=True)


def project_input(node: Project, required):
    """Only direct aliases of the input pass a requirement through the map."""
    if not required or not row_local(node, total=_total):
        return frozenset()
    return frozenset(c.expression.column for c in node.columns
                     if c.output in required and c.expression.kind == "column")


def group_input(node: Aggregate, required):
    """A missing group key rejects a whole group, never part of a group.

    Permit only total reductions. Ordinary aggregate results cannot
    identify a required input field. A DISTINCT output that copies a
    grouping key can. The ordinary group proof still checks stability.
    """
    if not required or node.phase != "undefined" or not node.keys:
        return frozenset()
    if node.distinct_all:
        return node.copied_keys(required)
    for trait in node.aggregates:
        if trait.unwrap or trait.state is not None or trait.distinct:
            return frozenset()
        if trait.function == "count":
            continue
        elif trait.function == "sum" and (trait.output_type in INTEGER_TYPES or decimal.is_type(trait.output_type)):
            continue
        else:
            return frozenset()
    return node.copied_keys(required)


def join_inputs(node, required, schemas):
    """Return a local join signature and the requirements for its two inputs."""
    empty = frozenset()
    if not required or not isinstance(node, Join) or schemas is None:
        return node, empty, empty
    left = required.intersection(schemas[node.left])
    right = required.intersection(schemas[node.right])
    if node.kind in {"left", "right", "full"} and (node.kind == "left" or left) and (node.kind == "right" or right):
        # Both preserved sides, if any, lose all their unmatched rows.
        # Stop here. Neither this join's keys nor its residual supply
        # any evidence about the padding of an earlier outer join.
        return replace(node, kind="inner"), empty, empty
    if total_probe_expression(node.predicate):
        if node.kind in {"inner", "cross"}:
            return node, left, right
        # A preserved row contributes only its own matches or padding.
        # Removing a row from the opposite side could create new padding.
        if node.kind == "left":
            return node, left, empty
        if node.kind == "right":
            return node, empty, right
    return node, empty, empty
