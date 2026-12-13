"""Find sufficient input bounds for comparisons with Decimal sums.

The estimates here only propose inputs for the existing proof checker.
Every reported result must prove the original pair at its stated limits.
"""

from dataclasses import replace
from math import isqrt

from . import decimal, smt, verify
from .analysis import ValidatedPlan
from .bounds import TableRowBounds, table_rows
from .ir import Aggregate, Filter, Join, Project, Scan
from .scalar_lookup import propose_dependencies


def _sum_columns(snapshot):
    """Find stored amounts feeding SUM through aliases and joins."""
    plan = snapshot.plan
    nodes = plan.node_map()
    tables = snapshot.table_map()
    schemas = ValidatedPlan(snapshot).schemas
    amounts = {}
    for group in plan.nodes:
        if not isinstance(group, Aggregate):
            continue
        for trait in group.aggregates:
            target = decimal.parse_type(trait.output_type)
            if trait.function != "sum" or target is None:
                continue
            name, node = trait.input, nodes[group.input]
            while not isinstance(node, Scan):
                if isinstance(node, Project):
                    alias = next((c.expression for c in node.columns if c.output == name), None)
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
                amounts[table.name, field] = (10**source.precision - 1, 10**target.precision - 1)
    return amounts


def explain(before, after, observation, bound, timeout_ms, solver):
    """Retry a row-budget failure with a few bounded structural checks."""
    if before.stage_graph is not None or after.stage_graph is not None:
        return None

    def prove(candidate):
        problem = verify.build_transformation_pair_problem(
            before, after, candidate, timeout_ms, observation_snapshot=observation, structural_only=True)
        if (problem is None or problem.proof_method is None or problem.soundness_exclusions
                or problem.semantic_mismatch is None or problem.semantic_mismatch.predicate != smt.FALSE):
            return None
        result = verify.solve(problem, solver, candidate, timeout_ms)
        if result.status == "VERIFIED_BOUNDED":
            return {**result.to_json(), "proof_method": problem.proof_method, "observation_kind": problem.observation_kind}
        return None

    return restricted_sums(before, bound, prove)


def _restricted_report(bound, reason, proofs):
    """Keep the original domain and verdict distinct from the checked subdomains."""
    proof = next(iter(proofs.values()))
    mode = proof.get("input_semantic_mode", proof.get("semantic_mode"))
    return {
        **verify.Result("UNKNOWN", bound, reason=reason, semantic_mode=mode).to_json(),
        **({"observation_kind": proof["observation_kind"]} if "observation_kind" in proof else {}),
        "restricted_proofs": proofs,
    }


def _row_limit_only(bound, limits, prove):
    """Try a product and an extra UNION ALL arm when SUM has no stored amount."""
    # For unit coefficients a product of n rows per side and a further
    # n rows can fit if n*n + n < 10**35. This is only a candidate.
    # Larger coefficients and other plan shapes need their own checks.
    product = (isqrt(4 * (decimal.INF - 1) + 1) - 1) // 2
    for size in (product, 2):
        if size >= limits.default:
            continue
        proof = prove(replace(limits, default=size))
        if proof:
            reason = "comparison involving Decimal SUM proved only at a smaller row bound"
            return _restricted_report(bound, reason, {"uniform_rows": proof})
    return None


def restricted_sums(before, bound, prove):
    """Use one Initial plan to generate candidates. Prove the full comparison for each."""
    if not any(t.function == "sum" and decimal.parse_type(t.output_type)
               for n in before.plan.nodes if isinstance(n, Aggregate) for t in n.aggregates):
        return None
    limits = TableRowBounds(bound, {}) if isinstance(bound, int) else bound
    amounts = _sum_columns(before)
    names = sorted({table for table, _ in amounts})
    # Keep search linear in the number of source tables and independent
    # of the requested row count. Never suggest an empty input domain.
    if not names:
        return _row_limit_only(bound, limits, prove)
    if len(names) > 8 or limits.default < 2:
        return None

    def absolute_sums(domain, divisor, selected):
        caps = dict(domain.decimal_abs_sums)
        for key, (_, maximum) in amounts.items():
            if key[0] in selected:
                proposed = maximum // (domain.default * divisor)
                if proposed:
                    caps[key] = min(proposed, caps.get(key, proposed))
        return replace(domain, decimal_abs_sums=caps)

    # Start with one copy per row of another table. Leave extra room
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
        if domain.dependencies == limits.dependencies or prove(domain):
            return None
        found = find_domain(domain)
        if not found:
            return None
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
    # Recheck the larger candidate before falling back to the square root.
    capacity = min(maximum // (divisor * magnitude) for (table, _), (magnitude, maximum) in amounts.items()
                   if table in selected)
    for uniform in dict.fromkeys((capacity, isqrt(capacity))):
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

    reason = "cannot prove order independence of Decimal SUM at the requested input bounds"
    if domain.dependencies != limits.dependencies:
        reason += " or bound scalar lookup cardinality without an additional functional dependency"
    return _restricted_report(bound, reason, proofs)
