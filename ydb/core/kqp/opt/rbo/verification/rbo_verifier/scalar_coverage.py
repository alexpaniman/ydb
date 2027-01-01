"""Sufficient conditions for a failing scalar group to reach the probe.

Matching a parameter tuple and demanding its value are separate questions.
The ordinary rewrite proof must include all mandatory read conditions. A
consumer timing hypothesis explicitly tests every matching group instead.
"""

from .dependent_domain import domain_keys
from .ir import (
    Aggregate, EmptySource, Expr, Filter, Join, Project, Scan, Snapshot, _closed_probe_input, _conjuncts,
)
from .scalar_decision import ReadConditions, ScalarDecision
from .scalar_inputs import lookup_survives_probe
from .subquery_rules import copy_origins, is_scalar_group


def lookup_forces_probe(lookup: Snapshot, probe_input: Snapshot, schemas, bound) -> bool:
    """Does a multirow lookup imply a probe even without an exclusion?"""
    nodes = probe_input.plan.node_map()
    probe = nodes[probe_input.plan.root]
    while isinstance(probe, Project):
        probe = nodes[probe.input]
    # EmptySource denotes the single empty tuple, e.g. SELECT 1.
    return isinstance(probe, EmptySource) or (is_scalar_group(probe) and bool(probe.aggregates)) or (
        isinstance(probe, Scan) and lookup_survives_probe(lookup, probe, (), schemas, bound))


def _present_columns(predicate: Expr):
    """Direct operands that must be present for a filter to accept a row."""
    for term in _conjuncts(predicate):
        if term.kind == "not" and term.args[0].kind == "not":
            term = term.args[0].args[0]
        if term.kind in {"exists", "eq", "lt", "lte", "gt", "gte"} and not term.null_safe:
            yield from (arg.column for arg in term.args if arg.kind == "column")


def _scan_keys(join, lookup, nodes, schemas):
    """Every contributor is itself a probe when the probe scans the full table."""
    root, aliases = copy_origins(nodes[join.left], nodes, schemas)
    probe = nodes[root]
    if (not isinstance(probe, Scan) or probe.table != lookup.table
            or probe.predicate is not None or probe.pushed_limit is not None):
        return None
    fields = {c.output: c.source for c in probe.columns}
    return ({c.output: c.source for c in lookup.columns},
            {name: fields[source] for name, source in aliases.items()})


def all_groups_probed(validated, join: Join, conditions: ReadConditions):
    """Trace each produced key to a probe that must consume its count.

    A nonempty group has a contributing row. Its parameter tuple comes
    from one probe occurrence, so all matched keys and presence facts
    must refer to that same occurrence.
    """
    nodes, schemas = validated.snapshot.plan.node_map(), validated.schemas
    if not _closed_probe_input(join.left, nodes, {}):
        return False
    path = []
    node = nodes[join.right]
    while isinstance(node, (Project, Filter, Aggregate)):
        path.append(node)
        node = nodes[node.input]
    if isinstance(node, Scan):
        matched = _scan_keys(join, node, nodes, schemas)
    elif isinstance(node, Join) and node.kind == "cross":
        matched = domain_keys(join, node, nodes, schemas)
    else:
        return False
    if matched is None:
        return False
    origins, probe = matched
    present = set()
    for step in reversed(path):
        if isinstance(step, Project):
            origins = {c.output: origins[c.expression.column] for c in step.columns
                       if c.expression.kind == "column" and c.expression.column in origins}
        elif isinstance(step, Aggregate):
            origins = {k: origins[k] for k in step.keys if k in origins}
        else:
            present.update(origins[k] for k in _present_columns(step.predicate) if k in origins)
    for key in join.keys:
        field = schemas[join.left][key.left]
        origin = probe[key.left]
        if origins.get(key.right) != origin:
            return False
        if not key.matches_copy(field, present=origin in present):
            return False
    # Domain membership can establish presence on this very probe.
    # Other conjuncts require the guarded row proof.
    if isinstance(conditions, ScalarDecision):
        conditions = conditions.gates
    if conditions is None:
        return False
    for term in conditions:
        if term.kind != "exists" or term.args[0].kind != "column":
            return False
        name = term.args[0].column
        if schemas[join.left][name].nullable and probe[name] not in present:
            return False
    return True
