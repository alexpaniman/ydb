"""Find sufficient input bounds for comparisons with Decimal SUM and AVG.

The estimates here only propose inputs for the existing proof checker.
Every reported result must prove the original pair at its stated limits.
"""

from collections import defaultdict
from dataclasses import dataclass, replace
from math import isqrt

from . import decimal
from .analysis import ValidatedPlan
from .bounds import KeyRowBound, TableRowBounds, rows_with_fixed_columns, table_rows
from .group_cardinality import scan_source
from .ir import Aggregate, Filter, Join, Project, Scan, _conjuncts
from .restricted_proof import prove_restricted_pair, restricted_report
from .scalar_lookup import propose_dependencies
from .types import STRING_TYPES, integer_bounds


def _accumulator(trait):
    if trait.function == "avg" and trait.state is not None and trait.state.kind == "decimal":
        return decimal.parse_type(trait.state.sum_type)
    if trait.function == "sum":
        return decimal.parse_type(trait.output_type)
    return None


def _sum_inputs(snapshot, schemas):
    """Find stored amounts, and a group-size candidate even for computed amounts."""
    plan = snapshot.plan
    nodes = plan.node_map()
    tables = snapshot.table_map()
    amounts = {}
    sizes = []
    for group in plan.nodes:
        if not isinstance(group, Aggregate):
            continue
        for trait in group.aggregates:
            target = _accumulator(trait)
            if target is None:
                continue
            argument = decimal.parse_type(schemas[group.input][trait.input].type)
            if argument is not None:
                # All proper subtotals fit if a group has this many rows.
                sizes.append((10**target.precision - 1) // (10**argument.precision - 1) + 1)
            if trait.function == "avg":
                sizes.append((1 << 64) - 1)
            copies = 1
            name, node = trait.input, nodes[group.input]
            while not isinstance(node, Scan):
                if isinstance(node, Project):
                    alias = next((c.expression for c in node.columns if c.output == name), None)
                    # The magnitude budget for a + a is twice that of a.
                    # The projection's own precision can still give a better
                    # row limit, so retain the group-size candidate above.
                    if alias is not None and alias.kind == "add" and alias.args[0] == alias.args[1]:
                        copies *= 2
                        alias = alias.args[0]
                    if alias is None or alias.kind != "column":
                        break
                    name = alias.column
                elif isinstance(node, Join):
                    node = nodes[node.left if name in schemas[node.left] else node.right]
                    continue
                elif not isinstance(node, Filter):
                    break
                node = nodes[node.input]
            if not isinstance(node, Scan):
                continue
            table = tables[node.table]
            field = next((c.source for c in node.columns if c.output == name), None)
            if field is None or table.derived_from:
                continue
            source = decimal.parse_type(table.column_map()[field].type)
            if source and source.scale == target.scale:
                key = table.name, field
                maximum = (10**target.precision - 1) // copies
                if key in amounts:
                    maximum = min(maximum, amounts[key][1])
                amounts[key] = (10**source.precision - 1, maximum)
    return amounts, min(sizes, default=2)


def _join_keys(plan, nodes, selected):
    """Keep composite equalities together, before or after filter pushdown."""
    keys = set()
    for node in nodes.values():
        if not isinstance(node, (Join, Filter)):
            continue
        pairs = []
        if isinstance(node, Join):
            pairs.extend((scan_source(plan, nodes, node.left, k.left),
                          scan_source(plan, nodes, node.right, k.right)) for k in node.keys)
        for term in _conjuncts(node.predicate):
            if term.kind == "eq" and all(arg.kind == "column" for arg in term.args):
                root = node.input if isinstance(node, Filter) else node.id
                pairs.append(tuple(scan_source(plan, nodes, root, arg.column) for arg in term.args))
        # A fact table may also join several dimensions. Adding their
        # columns to the same key can leave the relevant fanout unbounded.
        by_partner = defaultdict(set)
        for left, right in pairs:
            for source, partner in ((left, right), (right, left)):
                if source and (source[0] in selected or (partner and partner[0] in selected)):
                    by_partner[source[0], partner and partner[0]].add(source[1])
        keys.update((table, tuple(sorted(fields))) for (table, _), fields in by_partner.items())
    return sorted(keys, key=lambda key: (key[0] not in selected, -len(key[1]), key))


def _group_source(plan, nodes, key):
    group = nodes[key]
    while isinstance(group, (Project, Filter)):
        group = nodes[group.input]
    if isinstance(group, Aggregate) and len(group.keys) == 1:
        return scan_source(plan, nodes, group.input, group.keys[0])
    return None


@dataclass(frozen=True)
class _SubtotalBudget:
    """Candidates only. Each restriction must pass the complete pair check."""
    tables: frozenset[str]
    absolute: int
    uniform: int
    fanout: int


def _subtotal_budget(plan, amounts, rows):
    """Estimate a product of grouped amounts plus non-repeated contributions.

    Try one amount per source table per SUM. An expression can combine
    several columns or repeat a value, so this is not a safety certificate.
    """
    nodes = plan.snapshot.plan.node_map()
    magnitude = {}
    for (table, _), (size, _) in amounts.items():
        magnitude[table] = max(size, magnitude.get(table, 0))
    repeated = set()
    for join in nodes.values():
        if not isinstance(join, Join) or join.kind != "cross":
            continue
        left, right = (_group_source(plan, nodes, key) for key in (join.left, join.right))
        if left and right and left[0] in magnitude and right[0] in magnitude:
            repeated.update((left[0], right[0]))
    if len(repeated) < 2:
        return None

    # At n rows per table, try quadratic*n² + linear*n <= capacity.
    # For a fixed row count, reserve the linear terms first and divide
    # the remaining room among the repeated amounts or their copies.
    quadratic = sum(magnitude[t] for t in repeated)
    linear = sum(magnitude.values()) - quadratic
    capacity = min(maximum for _, maximum in amounts.values())
    remaining = capacity - linear * rows
    if remaining < quadratic * rows:
        return None
    uniform = (isqrt(linear**2 + 4 * quadratic * capacity) - linear) // (2 * quadratic)
    absolute = remaining // (rows * len(repeated))
    fanout = remaining // (rows * quadratic)
    return _SubtotalBudget(frozenset(repeated), absolute, uniform, fanout)


def _group_ranges(plan, nodes, selected, limits, maximum):
    """A cross product repeats each subtotal once per group on the other side."""
    tables = plan.snapshot.table_map()
    ranges = dict(limits.integer_ranges)
    for join in nodes.values():
        if not isinstance(join, Join) or join.kind != "cross":
            continue
        for key in (join.left, join.right):
            source = _group_source(plan, nodes, key)
            if not source or source[0] not in selected:
                continue
            column = tables[source[0]].column_map()[source[1]]
            bounds = integer_bounds(column.type)
            width = maximum - int(column.nullable)
            if bounds is None or width <= 0:
                continue
            low, high = ranges.get(source, (bounds[0], bounds[1] - 1))
            if high - low + 1 > width:
                # Prefer IDs starting at zero, staying inside the caller's interval.
                start = max(low, min(0, high - width + 1))
                ranges[source] = (start, start + width - 1)
    return replace(limits, integer_ranges=ranges)


def _fanout_proof(plan, selected, limits, maximum, prove):
    """Try to limit copies of each amount while retaining the original table bounds."""
    nodes = plan.snapshot.plan.node_map()
    grouped = _group_ranges(plan, nodes, selected, limits, maximum)
    if grouped != limits and (proof := prove(grouped)):
        return {"integer_ranges": proof}

    tables = plan.snapshot.table_map()
    caps = {(k.table, k.columns): k.maximum for k in limits.key_row_bounds}
    attempts = 0
    for key in _join_keys(plan, nodes, selected):
        table, fields = tables[key[0]], key[1]
        if table.derived_from or maximum >= rows_with_fixed_columns(limits, table, set(fields)):
            continue
        columns = table.column_map()
        if any(columns[c].type not in STRING_TYPES and integer_bounds(columns[c].type) is None for c in fields):
            continue
        bounds = tuple(KeyRowBound(t, c, m) for (t, c), m in sorted({**caps, key: maximum}.items()))
        if proof := prove(replace(limits, key_row_bounds=bounds)):
            return {"key_rows": proof}
        attempts += 1
        if attempts == 4:
            break
    return {}


def explain(before, after, observation, bound, timeout_ms, solver, *, boundaries=()):
    """Retry a row-budget failure with a few bounded structural checks."""
    if before.stage_graph is not None or after.stage_graph is not None:
        return None

    # Inlining can hide the lookup that suggests a functional dependency.
    # Let either plan propose limits, but always check the original pair.
    # The two searches often start with the same few Decimal limits.
    rejected = []

    def prove(candidate):
        if candidate in rejected:
            return None
        proof = prove_restricted_pair(before, after, observation, candidate, timeout_ms, solver,
                                      boundaries=boundaries)
        if proof is None:
            rejected.append(candidate)
        return proof

    return restricted_sums(before, bound, prove) or restricted_sums(after, bound, prove)


def _row_limit_only(bound, limits, group_size, prove, label):
    """Try a product with a UNION ALL arm and a direct group of computed values."""
    # For unit coefficients a product of n rows per side and a further
    # n rows can fit if n*n + n < 10**35. This is only a candidate.
    # Larger coefficients and other plan shapes need their own checks.
    product = (isqrt(4 * (decimal.INF - 1) + 1) - 1) // 2
    for size in sorted({product, group_size, 2}, reverse=True):
        if size >= limits.default:
            continue
        proof = prove(replace(limits, default=size))
        if proof:
            reason = f"comparison involving {label} proved only at a smaller row bound"
            return restricted_report(bound, reason, {"uniform_rows": proof})
    return None


def restricted_sums(before, bound, prove):
    """Use one plan to generate candidates. Prove the full comparison for each."""
    functions = {t.function for n in before.plan.nodes if isinstance(n, Aggregate)
                 for t in n.aggregates if _accumulator(t)}
    if not functions:
        return None
    label = "Decimal " + " and ".join(sorted(f.upper() for f in functions))
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    plan = ValidatedPlan(before)
    amounts, group_size = _sum_inputs(before, plan.schemas)
    names = sorted({table for table, _ in amounts})
    # Keep search linear in the number of source tables and independent
    # of the requested row count. Never suggest an empty input domain.
    if not names:
        return _row_limit_only(bound, limits, group_size, prove, label)
    if len(names) > 8 or limits.default < 2:
        return None

    joined = any(isinstance(n, Join) for n in before.plan.nodes)
    subtotal = _subtotal_budget(plan, amounts, limits.default) if joined else None

    def absolute_sums(domain, selected, divisor, budget):
        caps = dict(domain.decimal_abs_sums)
        repeats = domain.default if joined else 1
        for key, (_, maximum) in amounts.items():
            if key[0] in selected:
                proposed = budget.absolute if budget else maximum // (repeats * divisor)
                if proposed:
                    caps[key] = min(proposed, caps.get(key, proposed))
        return replace(domain, decimal_abs_sums=caps)

    # Separate SUMs can each use the entire accumulator. Try that
    # domain before sharing capacity across several subtotals. Keep
    # the conservative fallback for other shapes and combined terms.
    def find_domain(domain):
        for divisor in (1, 4):
            if divisor > 1 and subtotal:
                # Keep the more conservative divisor for fallback row
                # limits if any product-specific candidate fails.
                candidate = absolute_sums(domain, subtotal.tables, divisor, subtotal)
                if candidate != domain and (proof := prove(candidate)):
                    return subtotal, divisor, proof
            candidate = absolute_sums(domain, names, divisor, None)
            if candidate != domain and (proof := prove(candidate)):
                return None, divisor, proof
        return None

    domain = limits
    found = find_domain(domain)
    if not found:
        domain = propose_dependencies(before, limits)
        if domain.dependencies != limits.dependencies and not prove(domain):
            found = find_domain(domain)
        if not found:
            return _row_limit_only(bound, limits, group_size, prove, label)
    budget, divisor, proof = found

    # Drop unnecessary tables from the absolute-sum premise. Always
    # rebuild from the user's domain so existing restrictions survive.
    selected = set(budget.tables if budget else names)
    for name in sorted(selected):
        if len(selected) == 1:
            break
        reduced = prove(absolute_sums(domain, selected - {name}, divisor, budget))
        if reduced:
            selected.remove(name)
            proof = reduced

    proofs = {"decimal_abs_sums": proof}
    # First try one contribution per row, then a two-table product.
    # The final addition can saturate after an exact proper subtotal.
    # Recheck each candidate, since extra terms or groups can invalidate it.
    capacity = min(maximum // (divisor * magnitude) for (table, _), (magnitude, maximum) in amounts.items()
                   if table in selected)
    # A nested SUM can have a wide input type even when the contributing
    # amounts are small. Try the product estimate before generic candidates.
    candidates = sorted({group_size, capacity + 1, capacity, isqrt(capacity + 1), isqrt(capacity)}, reverse=True)
    if budget:
        candidates.insert(0, budget.uniform)
    for uniform in candidates:
        if 0 < uniform < domain.default:
            smaller = prove(replace(domain, default=uniform))
            if smaller:
                proofs["uniform_rows"] = smaller
                break

    tables = before.table_map()
    fallback = capacity // domain.default
    fanouts = (budget.fanout, fallback) if budget and budget.fanout != fallback else (fallback,)
    for individual in fanouts:
        if not 0 < individual < domain.default:
            continue
        if "table_rows" not in proofs:
            for name in sorted(selected):
                if individual >= table_rows(domain, tables[name]):
                    continue
                capped = prove(replace(domain, caps={**domain.caps, name: individual}))
                if capped:
                    proofs["table_rows"] = capped
                    break
        if joined and not ("key_rows" in proofs or "integer_ranges" in proofs):
            proofs.update(_fanout_proof(plan, selected, domain, individual, prove))

    reason = f"cannot prove order independence of {label} at the requested input bounds"
    if domain.dependencies != limits.dependencies:
        reason += " or bound scalar lookup cardinality without an additional functional dependency"
    return restricted_report(bound, reason, proofs)
