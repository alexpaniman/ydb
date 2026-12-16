"""Propose replayable input limits for order-sensitive aggregate results.

The input shape is a search hint. Only a fresh proof of the complete pair
can establish a restricted result, including for different join trees,
shared scans, additional aggregates and the original terminal observation.
"""

from collections import defaultdict
from dataclasses import replace
from math import isqrt

from .aggregate_inputs import moment_requirements
from .analysis import ValidatedPlan
from .bounds import KeyRowBound, TableRowBounds, rows_with_fixed_columns, table_rows
from .group_cardinality import scan_source
from .ir import Filter, Join, Project, Scan, _plan_descendants, expression_columns, plan_node_inputs
from .restricted_proof import prove_restricted_pair
from .types import STRING_TYPES, integer_bounds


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


def _group_fields(plan, nodes, group):
    grouped = defaultdict(set)
    for name in group.keys:
        if field := scan_source(plan, nodes, group.input, name):
            grouped[field[0]].add(field[1])
    return grouped


def _supported_key(table, fields):
    columns = table.column_map()
    return all(columns[k].type in STRING_TYPES or integer_bounds(columns[k].type) is not None for k in fields)


def _lookup_fields(plan, nodes, key, grouped):
    """Find stored fields fixed by a group or tested by a lookup filter."""
    right = nodes[key]
    tested = set()
    while isinstance(right, (Project, Filter)):
        if isinstance(right, Filter):
            for name in expression_columns(right.predicate):
                if field := scan_source(plan, nodes, right.input, name):
                    tested.add(field[1])
        right = nodes[right.input]
    if not isinstance(right, Scan):
        return None
    if right.predicate:
        names = expression_columns(right.predicate)
        tested.update(c.source for c in right.columns + right.predicate_columns if c.output in names)
    if grouped[right.table]:
        return right.table, grouped[right.table]
    columns = plan.snapshot.table_map()[right.table].column_map()
    return right.table, {k for k in tested if integer_bounds(columns[k].type) is not None}


def _average_keys(plan, nodes, group, driver):
    """Prefer a direct grouping key, then a grouped or filtered lookup."""
    grouped = _group_fields(plan, nodes, group)
    tables = plan.snapshot.table_map()
    if grouped[driver] and _supported_key(tables[driver], grouped[driver]):
        return (driver, tuple(sorted(grouped[driver]))), None

    options = []
    for ident in _plan_descendants(nodes, group.input):
        join = nodes[ident]
        if not isinstance(join, Join) or join.kind != "inner" or not join.keys:
            continue
        probes = [scan_source(plan, nodes, join.left, k.left) for k in join.keys]
        if not all(p and p[0] == driver for p in probes):
            continue
        lookup = _lookup_fields(plan, nodes, join.right, grouped)
        if not lookup:
            continue
        table, fields = lookup
        columns = tuple(sorted({p[1] for p in probes}))
        if (table == driver or tables[table].derived_from or not fields
                or not _supported_key(tables[table], fields) or not _supported_key(tables[driver], columns)):
            continue
        # Prefer more grouping fields for a finer cap on the lookup table.
        # A filter on one integer (for example a year) usually identifies
        # fewer lookup rows than a filter on several unrelated attributes.
        priority = -len(fields) if grouped[table] else len(fields)
        options.append((priority, (driver, columns), (table, tuple(sorted(fields)))))
    return min(options)[1:] if options else None


def _local_average_limits(snapshot, limits, ranged):
    """Try replacing a whole-table AVG cap with multiplicities on join keys."""
    from .logical_congruence import input_cardinality_bound

    changed = [t for t, n in ranged.caps.items() if limits.caps.get(t) != n]
    if len(changed) != 1:
        return None
    driver, = changed
    maximum = ranged.caps[driver]
    base = replace(ranged, caps=limits.caps)
    nodes, tables = snapshot.plan.node_map(), snapshot.table_map()
    inputs = moment_requirements(snapshot, include_deviation=True)
    if not inputs:
        return None
    # In a rollup the least specific group can receive the most rows.
    group = nodes[min(inputs, key=lambda e: len(e["keys"]))["node"]]
    plan = ValidatedPlan(snapshot)
    keys = _average_keys(plan, nodes, group, driver)
    if not keys:
        return None
    probe, lookup = keys

    def capped(*proposals):
        caps = {(k.table, k.columns): k.maximum for k in base.key_row_bounds}
        for key, size in proposals:
            caps[key] = min(size, caps.get(key, size))
        return replace(base, key_row_bounds=tuple(KeyRowBound(*k, n) for k, n in sorted(caps.items())))

    if lookup is None:
        return capped((probe, maximum))
    # Probe the same cardinality analysis with both multiplicities set
    # to one. A predicate can admit several values (e.g. twelve months).
    # Use this only to size the proposal. The full comparison below must
    # check every rollup, filter and join at the actual proposed limits.
    unit = capped((probe, 1), (lookup, 1))
    size = input_cardinality_bound(snapshot, group.input, unit, plan.schemas, group_columns=group.keys)
    if size is None:
        # A correlated lookup may need normalization by the pair proof.
        size = 1
    if not 0 < size <= maximum:
        return None
    budget = maximum // size
    left = rows_with_fixed_columns(base, tables[probe[0]], set(probe[1]))
    right = rows_with_fixed_columns(base, tables[lookup[0]], set(lookup[1]))
    if not left or not right:
        return None
    # Share the budget equally unless the caller already limits one side.
    per_lookup = min(right, max(isqrt(budget), budget // left))
    return capped((probe, budget // per_lookup), (lookup, per_lookup))


def _key_limits(limits, plan, nodes, group, driver, maximum):
    """Propose a cap on rows of the driving table that can meet in a group.

    A sample deviation can vary with just three small values. Look for
    many-to-one joins and a cap per group on the driving table. A dimension
    key may connect a grouping field to that table through a lookup.
    """
    tables = plan.snapshot.table_map()
    keys = _group_fields(plan, nodes, group)

    caps = {(k.table, k.columns): k.maximum for k in limits.key_row_bounds}

    def suggest(table, fields, maximum):
        if not fields or tables[table].derived_from or maximum >= table_rows(limits, tables[table]):
            return
        if not _supported_key(tables[table], fields):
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
                proofs = {kind: proof}
                if kind == "integer_ranges":
                    local = _local_average_limits(snapshot, limits, candidate)
                    if local is not None and local not in seen and (checked := prove(local)) is not None:
                        proofs["key_rows"] = checked
                return proofs
    return None


def double_group_proof(before, after, observation, bound, timeout_ms, solver):
    """Suggest a group cap for a matched Double expansion and prove the original pair again."""
    from .bundle import _logical_aggregate_pair
    from .double_reductions import match_double_groups

    _, left, right, _, _ = _logical_aggregate_pair(before, after, observation, bound, stable_avg_union=False)
    groups = match_double_groups(left, right, bound)
    if groups is None or not any(g.unstable for g in groups):
        return None

    # Two integers allow only one sum, as do two equal nonzero
    # Doubles. Otherwise try one row per group, including NULL keys.
    maximum = 2
    for matched in groups:
        trial = replace(matched.inputs, rows=min(2, matched.inputs.rows))
        if any(t.output in matched.unstable and not trial.stable(t) for t in matched.group.aggregates):
            maximum = 1
            break

    table, fixed = groups[0].inputs.table, groups[0].inputs.fixed
    name = table.name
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
