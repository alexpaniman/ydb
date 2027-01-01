"""Sufficient conditions for a failing scalar group to reach the probe.

Matching a parameter tuple and demanding its value are separate questions.
The ordinary rewrite proof must include all mandatory read conditions. A
consumer timing hypothesis explicitly tests every matching group instead.
"""

from dataclasses import replace

from .dependent_domain import domain_keys
from .ir import (
    Aggregate, EmptySource, Expr, Filter, Join, Project, Scan, Snapshot, _closed_probe_input, _conjuncts,
)
from .predicate_facts import integer_comparison_interval
from .scalar_decision import ReadConditions, ScalarDecision
from .scalar_inputs import deduplicates, lookup_survives_probe
from .subquery_rules import copy_origins, is_key_only_group, is_scalar_group
from .types import INTEGER_TYPES, integer_bounds


def _key_interval(term, names, dtype):
    """The exact passing interval for a required integer key."""
    if term.kind not in {"eq", "lt", "lte", "gt", "gte"} or term.null_safe:
        return None
    left, right = term.args
    if (left.kind != "column" or left.column not in names or right.kind != "literal"
            or right.result_type != dtype or type(right.value) is not int):
        return None
    return integer_comparison_interval(dtype, term.kind, right.value)


def _misses_at_most_one(snapshot, root, probe, gate):
    """Two contributing rows cannot both be filtered out at this probe.

    Every operation from the lookup scan to root must be nonexpanding.
    Each surviving occurrence then has a distinct contributing scan row,
    even if projection hid the key. Bound the number of possible missed
    key values using a superset of the contributors' admissible keys.
    """
    if not isinstance(probe, Scan) or probe.predicate is not None or not probe.can_summarize_as_bag:
        return False
    nodes = snapshot.plan.node_map()
    base, parent = nodes[root], None
    while isinstance(base, (Project, Filter)) or deduplicates(base):
        parent, base = base, nodes[base.input]
    if not isinstance(base, Scan) or base.table != probe.table or not base.can_summarize_as_bag:
        return False
    table = snapshot.table_map()[base.table]
    unique = {k.columns[0] for k in table.unique_keys if len(k.columns) == 1}
    schema = table.column_map()
    for column in probe.columns:
        key = schema[column.source]
        if column.source not in unique or key.nullable or key.type not in INTEGER_TYPES:
            continue
        negated = gate.kind == "not"
        test = gate.args[0] if negated else gate
        interval = _key_interval(test, {column.output}, key.type)
        if interval is None:
            continue
        low, high = integer_bounds(key.type)
        # Only a direct scan filter can use these aliases unchanged.
        if isinstance(parent, Filter):
            aliases = {c.output for c in base.columns if c.source == column.source}
            for term in _conjuncts(parent.predicate):
                if bounds := _key_interval(term, aliases, key.type):
                    low, high = max(low, bounds[0]), min(high, bounds[1])
        overlap = max(0, min(high, interval[1]) - max(low, interval[0]))
        missed = overlap if negated else max(0, high - low) - overlap
        return missed <= 1
    return False


def lookup_forces_probe(lookup: Snapshot, probe_input: Snapshot, schemas, bound) -> bool:
    """Does a multirow lookup imply a probe even without an exclusion?"""
    nodes = probe_input.plan.node_map()
    probe = nodes[probe_input.plan.root]
    while isinstance(probe, Project):
        probe = nodes[probe.input]
    if isinstance(probe, Filter):
        return _misses_at_most_one(lookup, lookup.plan.root, nodes[probe.input], probe.predicate)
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


def _domain_scan_keys(join, body, nodes, schemas):
    """Trace a DISTINCT parameter tuple back to a second scan of the probe."""
    for side in (body.left, body.right):
        root, aliases = copy_origins(nodes[side], nodes, schemas)
        domain = nodes[root]
        if not is_key_only_group(domain):
            continue
        base, fields = copy_origins(nodes[domain.input], nodes, schemas)
        scan = nodes[base]
        if isinstance(scan, Scan) and (matched := _scan_keys(join, scan, nodes, schemas)):
            origins, probe = matched
            return {k: origins[fields[v]] for k, v in aliases.items()}, probe
    return None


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
    elif isinstance(node, Join) and node.kind in {"cross", "inner"}:
        # Restricting the product to matching pairs can only remove
        # parameter tuples. Every surviving tuple still needs an origin.
        matched = domain_keys(join, node, nodes, schemas) or _domain_scan_keys(join, node, nodes, schemas)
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


def failing_groups_match(validated, join: Join, group: Aggregate) -> bool:
    """Under consumer timing, every matched group checks its count."""
    if all_groups_probed(validated, join, ()):
        return True
    snapshot = validated.snapshot
    nodes = snapshot.plan.node_map()
    gate = nodes[join.left]
    if not isinstance(gate, Filter) or not _misses_at_most_one(
            snapshot, group.input, nodes[gate.input], gate.predicate):
        return False
    # A failing group has two contributors. At least one survives.
    # Check that this very occurrence matches on every parameter field.
    return all_groups_probed(validated, replace(join, left=gate.input), ())
