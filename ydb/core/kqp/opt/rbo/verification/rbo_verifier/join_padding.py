"""Trace one consumer's strict non-NULL requirements back to outer joins.

A field in a requirement set must be present for a row to reach this
consumer. On a given visit we may discard padding that violates such a
requirement. Every step must preserve the surviving multiplicities and
must not suppress an error on the discarded rows. Requirements are local
to the visit, including when another consumer uses the same producer.
"""

from dataclasses import replace

from . import decimal
from .aggregate_types import stable_companion
from .effects import row_local, total_probe_expression
from .ir import Aggregate, Filter, Join, Project, _conjuncts, _expression_kind_count
from .join import Payload, shape
from .predicate_facts import required_by_filter, required_for_value


_MATCH_ONLY = frozenset({"inner", "left_semi", "right_semi"})
_CONSUMERS = _MATCH_ONLY | {"left_anti", "right_anti"}


def _guaranteed(nodes, source):
    """Earlier SQL-TRUE tests of columns still carried by these exact rows."""
    pending, seen, facts = [source], set(), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        node = nodes[name]
        if isinstance(node, Filter) and total_predicate(node.predicate):
            facts.update(_conjuncts(node.predicate))
            pending.append(node.input)
        elif isinstance(node, Join):
            # A padded row need not satisfy any filter on the missing
            # input. A hidden port can even reuse a visible field name.
            for port, payload in zip((node.left, node.right), shape(node.kind).payloads, strict=True):
                if payload is Payload.PRESENT:
                    pending.append(port)
    return frozenset(facts)


def consumers(plan):
    """Collect conditions for a successful match, never for an outer ON."""
    if not any(isinstance(n, Join) and n.kind in {"left", "right", "full"} for n in plan.nodes):
        return {}
    calls = {c for s in plan.subplans for c in s.consumers}
    nodes = plan.node_map()
    result = {}
    for node in plan.nodes:
        if node.id in calls:
            continue
        if isinstance(node, Join) and node.kind in _CONSUMERS:
            # A key matching Decimal NaNs can still reject NULL.
            keys = frozenset(name for k in node.keys if not k.equal_nulls for name in (k.left, k.right))
        elif isinstance(node, Filter):
            keys = frozenset()
        else:
            continue
        if total_predicate(node.predicate):
            known = frozenset()
            if isinstance(node, Filter) and not plan.subplans and _expression_kind_count(node.predicate, "if"):
                known = _guaranteed(nodes, node.input)
            required = keys | required_by_filter(node.predicate, known)
            if required:
                result[node.id] = required
    return result


def total_predicate(expr):
    """Discarding padding must never hide an error on the discarded row."""
    return total_probe_expression(expr, decimal_arithmetic=True)


def project_input(node: Project, required):
    """A required output passes its strict requirements through a total map."""
    if not required or not row_local(node, total=total_predicate):
        return frozenset()
    return frozenset().union(*(required_for_value(c.expression) for c in node.columns if c.output in required))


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
        if not stable_companion(trait) and not (
                trait.function == "sum" and decimal.is_type(trait.output_type)
                and not trait.unwrap and trait.state is None and not trait.distinct):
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
    if total_predicate(node.predicate):
        # A semijoin emits a row only if a match exists. An antijoin
        # emits the opposite rows, so only its lookup input may discard
        # candidates that cannot match. A NULL probe can itself survive.
        if node.kind in _MATCH_ONLY or node.kind == "cross":
            return node, left, right
        if node.kind == "left_anti":
            return node, empty, right
        if node.kind == "right_anti":
            return node, left, empty
        # A preserved row contributes only its own matches or padding.
        # Removing a row from the opposite side could create new padding.
        if node.kind == "left":
            return node, left, empty
        if node.kind == "right":
            return node, empty, right
    return node, empty, empty
