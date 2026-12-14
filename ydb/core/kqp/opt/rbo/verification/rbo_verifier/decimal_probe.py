"""Find sufficient input bounds for comparisons with Decimal SUM and AVG.

The estimates here only propose inputs for the existing proof checker.
Every reported result must prove the original pair at its stated limits.
"""

from dataclasses import replace
from math import isqrt

from . import decimal
from .analysis import ValidatedPlan
from .bounds import TableRowBounds, table_rows
from .ir import Aggregate, Filter, Join, Project, Scan
from .restricted_proof import prove_restricted_pair, restricted_report
from .scalar_lookup import propose_dependencies


def _accumulator(trait):
    if trait.function == "avg" and trait.state is not None and trait.state.kind == "decimal":
        return decimal.parse_type(trait.state.sum_type)
    if trait.function == "sum":
        return decimal.parse_type(trait.output_type)
    return None


def _sum_inputs(snapshot):
    """Find stored amounts, and a group-size candidate even for computed amounts."""
    plan = snapshot.plan
    nodes = plan.node_map()
    tables = snapshot.table_map()
    schemas = ValidatedPlan(snapshot).schemas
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
    amounts, group_size = _sum_inputs(before)
    names = sorted({table for table, _ in amounts})
    # Keep search linear in the number of source tables and independent
    # of the requested row count. Never suggest an empty input domain.
    if not names:
        return _row_limit_only(bound, limits, group_size, prove, label)
    if len(names) > 8 or limits.default < 2:
        return None

    joined = any(isinstance(n, Join) for n in before.plan.nodes)

    def absolute_sums(domain, divisor, selected):
        caps = dict(domain.decimal_abs_sums)
        repeats = domain.default if joined else 1
        for key, (_, maximum) in amounts.items():
            if key[0] in selected:
                proposed = maximum // (repeats * divisor)
                if proposed:
                    caps[key] = min(proposed, caps.get(key, proposed))
        return replace(domain, decimal_abs_sums=caps)

    # Allow one copy per row of a joined table. Leave extra room
    # for combined subtotals if that estimate does not suffice.
    def find_domain(domain):
        for divisor in (1, 4):
            candidate = absolute_sums(domain, divisor, names)
            if candidate != domain and (proof := prove(candidate)):
                return divisor, proof
        return None

    domain = limits
    found = find_domain(domain)
    if not found:
        domain = propose_dependencies(before, limits)
        if domain.dependencies != limits.dependencies and not prove(domain):
            found = find_domain(domain)
        if not found:
            return _row_limit_only(bound, limits, group_size, prove, label)
    divisor, proof = found

    # Drop unnecessary tables from the absolute-sum premise. Always
    # rebuild from the user's domain so existing restrictions survive.
    selected = set(names)
    for name in names:
        if len(selected) == 1:
            break
        reduced = prove(absolute_sums(domain, divisor, selected - {name}))
        if reduced:
            selected.remove(name)
            proof = reduced

    proofs = {"decimal_abs_sums": proof}
    # First try one contribution per row, then a two-table product.
    # The final addition can saturate after an exact proper subtotal.
    # Recheck each candidate, since extra terms or groups can invalidate it.
    capacity = min(maximum // (divisor * magnitude) for (table, _), (magnitude, maximum) in amounts.items()
                   if table in selected)
    # A nested SUM has a wide input type even when the contributing
    # source amounts are small. Try the largest candidate first so an
    # easy two-row proof cannot hide a much stronger bound.
    candidates = {group_size, capacity + 1, capacity, isqrt(capacity + 1), isqrt(capacity)}
    for uniform in sorted(candidates, reverse=True):
        if 0 < uniform < domain.default:
            smaller = prove(replace(domain, default=uniform))
            if smaller:
                proofs["uniform_rows"] = smaller
                break
    individual = capacity // domain.default
    if individual:
        tables = before.table_map()
        for name in sorted(selected):
            if individual >= table_rows(domain, tables[name]):
                continue
            capped = prove(replace(domain, caps={**domain.caps, name: individual}))
            if capped:
                proofs["table_rows"] = capped
                break

    reason = f"cannot prove order independence of {label} at the requested input bounds"
    if domain.dependencies != limits.dependencies:
        reason += " or bound scalar lookup cardinality without an additional functional dependency"
    return restricted_report(bound, reason, proofs)
