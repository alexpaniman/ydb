"""Propose replayable input limits for order-sensitive aggregate results.

The input shape is a search hint. Only a fresh proof of the complete pair
can establish a restricted result, including for different join trees,
shared scans, additional aggregates and the original terminal observation.
"""

from collections import defaultdict
from dataclasses import replace

from .aggregate_inputs import direct_group_columns, moment_requirements, stable_double_reduction
from .analysis import ValidatedPlan
from .bounds import KeyRowBound, TableRowBounds, table_rows
from .group_cardinality import trace_group_input
from .ir import Join, Scan, _plan_descendants, plan_node_inputs
from .restricted_proof import prove_restricted_pair
from .types import STRING_TYPES, integer_bounds


def scan_source(plan, nodes, root, column=None):
    """Trace one alias, or follow the left input to guess the driving scan."""
    while True:
        node, fields = trace_group_input(nodes, root, () if column is None else (column,))
        if column is not None:
            if not fields:
                return None
            column, = fields
        if isinstance(node, Join):
            root = node.left if column is None or column in plan.schemas[node.left] else node.right
            continue
        if not isinstance(node, Scan):
            return None
        if column is None:
            return node.table
        return next(((node.table, c.source) for c in node.columns if c.output == column), None)


def _integer_limits(limits, tables, arguments, drivers, *, distinct):
    """Try exact partial sums through 2**53 with one rounding at the root."""
    rows = max((table_rows(limits, tables[name]) for name in drivers), default=0)
    if rows < 3:
        return None
    # A proper subtree contains at most rows - 1 inputs. With DISTINCT each
    # sign contributes at most 1 + ... + (2**27 - 1) < 2**53 regardless of
    # duplicates. Otherwise keep at least the Int16 range and try a row cap.
    minimum = (1 << 27) - 1 if distinct else 1 << 15
    magnitude = max(minimum, (1 << 53) // (rows - 1))
    ranges = dict(limits.integer_ranges)
    widest = 0
    for table, field in sorted(arguments):
        domain = integer_bounds(tables[table].column_map()[field].type)
        if domain is None:
            return None
        low, end = domain
        original = ranges.get((table, field), (low, end - 1))
        lo, hi = max(-magnitude, original[0]), min(magnitude, original[1])
        if lo > hi:
            # Keep a caller's disjoint interval and try a row cap alone.
            lo, hi = original
        if (lo, hi) != original:
            ranges[table, field] = lo, hi
        widest = max(widest, -lo, hi)

    if distinct:
        return replace(limits, integer_ranges=ranges)
    caps = dict(limits.caps)
    maximum = (1 << 53) // max(1, widest) + 1
    for table in sorted(drivers):
        if maximum < table_rows(limits, tables[table]):
            caps[table] = maximum
    return replace(limits, integer_ranges=ranges, caps=caps)


def _key_limits(limits, plan, nodes, group, driver, maximum):
    """Propose a cap on rows of the driving table that can meet in a group.

    A sample deviation can vary with just three small values. Look for
    many-to-one joins and a cap per group on the driving table. A dimension
    key may connect a grouping field to that table through a lookup.
    """
    tables = plan.snapshot.table_map()
    keys = defaultdict(set)
    for name in group.keys:
        field = scan_source(plan, nodes, group.input, name)
        if field:
            keys[field[0]].add(field[1])

    caps = {(k.table, k.columns): k.maximum for k in limits.key_row_bounds}

    def suggest(table, fields, maximum):
        if not fields or tables[table].derived_from or maximum >= table_rows(limits, tables[table]):
            return
        columns = tables[table].column_map()
        if any(columns[c].type not in STRING_TYPES and integer_bounds(columns[c].type) is None for c in fields):
            return
        if any(set(key.columns) <= fields for key in tables[table].unique_keys):
            return
        key = table, tuple(sorted(fields))
        caps[key] = min(caps.get(key, maximum), maximum)

    links = defaultdict(set)
    for ident in sorted(_plan_descendants(nodes, group.input)):
        join = nodes[ident]
        if not isinstance(join, Join) or join.kind != "inner":
            continue
        lookup = defaultdict(set)
        for key in join.keys:
            lhs = scan_source(plan, nodes, join.left, key.left)
            rhs = scan_source(plan, nodes, join.right, key.right)
            if lhs and rhs:
                lookup[rhs[0]].add(rhs[1])
                if lhs[0] == driver:
                    if rhs[1] in keys[rhs[0]]:
                        keys[driver].add(lhs[1])
                    elif keys[rhs[0]]:
                        links[rhs[0]].add(lhs[1])
        for table, fields in lookup.items():
            suggest(table, fields, 1)
    if table_rows(limits, tables[driver]) > maximum:
        if not keys[driver] and links:
            dimension = min(links)
            suggest(dimension, keys[dimension], 1)
            keys[driver].update(links[dimension])
        suggest(driver, keys[driver], maximum)
    return replace(limits, key_row_bounds=tuple(KeyRowBound(t, c, m) for (t, c), m in sorted(caps.items())))


def _feeds_both_join_inputs(nodes, group):
    """Visit each consumer once. A second edge to a join reaches its other input."""
    consumers = defaultdict(list)
    for node in nodes.values():
        for child in plan_node_inputs(node):
            consumers[child].append(node)
    reached = {group.id}
    pending = [group.id]
    while pending:
        for node in consumers[pending.pop()]:
            if node.id not in reached:
                reached.add(node.id)
                pending.append(node.id)
            elif isinstance(node, Join) and node.kind in {"inner", "cross"}:
                return True
    return False


def _candidates(snapshot, limits):
    plan = ValidatedPlan(snapshot)
    nodes = snapshot.plan.node_map()
    tables = snapshot.table_map()
    inputs = moment_requirements(snapshot, include_deviation=True, include_partial=True)
    if not inputs:
        return
    deviation = next((e for e in inputs if e["function"] == "stddev_samp"), None)
    if deviation is None:
        # Small magnitudes alone cannot stabilize a sample deviation.
        drivers = {scan_source(plan, nodes, e["input"]) for e in inputs}
        fields = {scan_source(plan, nodes, e["input"], e["argument"]) for e in inputs}
        if (all(t and not tables[t].derived_from for t in drivers)
                and all(f and not tables[f[0]].derived_from for f in fields)):
            distinct = all(e.get("distinct") for e in inputs)
            yield "integer_ranges", _integer_limits(limits, tables, fields, drivers, distinct=distinct)

    # Try a group cap for the first deviation or an AVG with join fanout.
    # The full proof must also cover every other group and aggregate.
    group = nodes[(deviation or inputs[0])["node"]]
    driver = scan_source(plan, nodes, group.input)
    if not driver or tables[driver].derived_from:
        return
    # When the same aggregate feeds both arms, a cap of two can exclude
    # every match. Try reserving two rows or one for a distinct partner.
    # Only the full comparison can establish that a partner is necessary
    # and that both groups draw from the same capped key.
    shared = deviation is not None and _feeds_both_join_inputs(nodes, group)
    for maximum in ((4, 3, 2) if shared else (2,)):
        yield "key_rows", _key_limits(limits, plan, nodes, group, driver, maximum)


def first_proof(snapshots, limits, prove):
    """Use either side as a hint, but check each domain on the full comparison."""
    seen = [limits]
    for snapshot in snapshots:
        for kind, candidate in _candidates(snapshot, limits):
            if candidate is None or candidate in seen:
                continue
            seen.append(candidate)
            proof = prove(candidate)
            if proof is not None:
                return {kind: proof}
    return None


def double_group_proof(before, after, observation, bound, timeout_ms, solver):
    """Suggest a group cap for a matched Double expansion and prove the original pair again."""
    from .bundle import _logical_aggregate_pair
    from .double_reductions import match_double_groups

    _, left, right, _, _ = _logical_aggregate_pair(before, after, observation, bound, stable_avg_union=False)
    groups = match_double_groups(left, right, bound)
    if groups is None or not any(g.unstable for g in groups):
        return None

    # Two equal nonzero contributions allow only one sum. Otherwise
    # limit each group to one row, including the group with a NULL key.
    maximum = 2
    for matched in groups:
        nodes = matched.direct.snapshot.plan.node_map()
        source = nodes[matched.group.input]
        if any(t.output in matched.unstable and not stable_double_reduction(
                source, t, nodes, distinct=t.distinct, max_rows=2) for t in matched.group.aggregates):
            maximum = 1
            break

    direct = groups[0].direct.snapshot
    location = direct_group_columns(groups[0].group, direct.plan.node_map())
    if location is None:
        return None
    name, fixed = location
    table = direct.table_map()[name]
    if table.derived_from or table_rows(bound, table) <= maximum:
        return None
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    columns = table.column_map()
    keys = tuple(sorted(c for c in fixed if columns[c].type in STRING_TYPES
                        or integer_bounds(columns[c].type) is not None))
    if keys:
        caps = {(k.table, k.columns): k.maximum for k in limits.key_row_bounds}
        caps[name, keys] = min(maximum, caps.get((name, keys), maximum))
        candidate = replace(limits, key_row_bounds=tuple(KeyRowBound(t, c, m) for (t, c), m in sorted(caps.items())))
        kind = "key_rows"
    else:
        candidate = replace(limits, caps={**limits.caps, name: maximum})
        kind = "table_rows"
    if candidate == limits:
        return None
    proof = prove_restricted_pair(before, after, observation, candidate, timeout_ms, solver)
    return {kind: proof} if proof is not None else None


def restricted_proof(before, after, observation, bound, timeout_ms, solver, boundaries):
    """Start with the expanded join where grouping keys are usually visible."""
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound

    def prove(candidate):
        return prove_restricted_pair(before, after, observation, candidate, timeout_ms, solver,
                                     boundaries=boundaries)

    return first_proof((after, before), limits, prove)
