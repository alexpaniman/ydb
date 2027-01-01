"""Remove a redundant DISTINCT domain from a keyed lookup.

Consider a probe L joining on k to a computation over

    filter(D.k = S.x AND residual, DISTINCT(L.k) AS D CROSS S).

For a fixed key from L, D has exactly one such tuple. Reconstruct D.k
from S.x, keeping the complete filter (including its NULL semantics).
This preserves every occurrence in that key's slice. It may add slices
for other keys. Each right-hand operator must keep the slices separate,
the probe must discard the extra slices, and computing them must be total.

The substitution below is a proof step, never a plan to evaluate on its
own. Only the pre-evaluation algebra can finish it. In particular a
projection-layout match would not prove cardinality guards total.
"""

from collections import Counter
from dataclasses import dataclass, replace

from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, Expr, Filter, Join, JoinKey, Project, Projection, SnapshotError,
    _conjuncts, _plan_descendants, _total_probe_expression, plan_node_inputs,
)
from .logical_congruence import proven_observation
from .subquery_rules import bag_observed_nodes, copy_origins, repeatable_lookup_group
from .types import is_exact_group_type


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)


def _domain_keys(probe, cross, nodes, schemas):
    """Match each cross-product field to its origin on the probe side."""
    domain_id, keys = copy_origins(nodes[cross.left], nodes, schemas)
    domain = nodes[domain_id]
    if (not isinstance(domain, Aggregate) or domain.phase != "undefined" or not domain.keys
            or domain.distinct_all or domain.aggregates or set(keys.values()) != set(domain.keys)):
        return None

    # L can probe its own distinct values, or itself be a copy of D (as
    # when a left join restores the result of an empty scalar aggregate).
    left, fields = copy_origins(nodes[probe.left], nodes, schemas)
    if left == domain.id:
        return keys, fields
    base, origins = copy_origins(nodes[domain.input], nodes, schemas)
    if left == base:
        return {name: origins[key] for name, key in keys.items()}, fields
    return None


def _bindings(predicate, aliases, domain, inner):
    """Require one mandatory equality per domain field, on exact values."""
    bindings = {}
    for term in _conjuncts(predicate):
        if term.kind != "eq" or len(term.args) != 2 or any(a.kind != "column" for a in term.args):
            continue
        key, value = (aliases.get(a.column) for a in term.args)
        if value in domain:
            key, value = value, key
        # A true equality determines the exact same typed value. This
        # does not assume reflexivity. Reapply the full predicate after
        # substitution so ordinary equality still rejects Decimal NaN.
        if (key in domain and value in inner and domain[key].type == inner[value].type
                and is_exact_group_type(domain[key].type)):
            bindings[key] = value
    return bindings if bindings.keys() == domain.keys() else None


@dataclass(frozen=True)
class _BindingTrace:
    columns: dict[str, str]
    strict_filter: Filter | None
    aligned: frozenset[JoinKey]

    def alternatives(self, probe):
        # Always try the full substituted filter, including its NULL
        # and NaN semantics.
        yield {}
        if self.strict_filter is not None:
            # Each key now holds a copy of S.x. The substituted test is
            # x = x on every component. Enforce that test directly at
            # the matching links. No newly computed NULL or NaN group
            # can pass, and on every other group the links are unchanged.
            keys = tuple(JoinKey(k.left, k.right) if k in self.aligned else k for k in probe.keys)
            yield {self.strict_filter.id: replace(self.strict_filter, predicate=_TRUE),
                   probe.id: replace(probe, keys=keys)}


def _trace(path, cross, probe, nodes, schemas):
    """Follow direct aliases from the product up to each probe equality."""
    matched = _domain_keys(probe, cross, nodes, schemas)
    if matched is None:
        return None
    origins, left = matched
    domain = schemas[cross.left]
    aliases = {name: name for name in schemas[cross.id]}
    bindings = None
    strict_filter = None

    def covers(columns):
        return domain.keys() <= {aliases.get(k) for k in columns}

    for node in reversed(path):
        if isinstance(node, Filter):
            if not _total_probe_expression(node.predicate):
                return None
            if bindings is None:
                bindings = _bindings(node.predicate, aliases, domain, schemas[cross.right])
                if bindings is None:
                    return None
                # Each term binds at most one domain field. Equal counts
                # exclude residual conditions and duplicate key tests.
                terms = _conjuncts(node.predicate)
                if len(terms) == len(bindings) and all(t.kind == "eq" and not t.null_safe for t in terms):
                    strict_filter = node
        elif isinstance(node, Aggregate):
            if bindings is None or not covers(node.keys) or not repeatable_lookup_group(node):
                return None
            aliases = {k: aliases[k] for k in node.keys if k in aliases}
        elif isinstance(node, Project):
            for column in node.columns:
                value = column.expression
                if column.error_on_null or column.require_total:
                    return None
                if bindings is None and (value.kind != "column" or column.require_at_most_one is not None):
                    return None
                if value.kind == "window_row_number":
                    if not covers(value.partition_by or ()):
                        return None
                elif value.kind != "void" and not _total_probe_expression(value):
                    return None
            aliases = {c.output: aliases[c.expression.column] for c in node.columns
                       if c.expression.kind == "column" and c.expression.column in aliases}
        else:
            return None

    # Mere equality to an arbitrary left field is insufficient. Every
    # component of the probed tuple must originate from that very L row.
    aligned = frozenset(k for k in probe.keys if origins.get(aliases.get(k.right)) == left[k.left])
    if domain.keys() <= {aliases.get(k.right) for k in aligned}:
        return _BindingTrace(bindings, strict_filter, aligned)
    return None


def _substitutions(validated, probe, nodes, uses):
    # A second consumer of any changed relation could see the extra keys.
    path = []
    node = nodes[probe.right]
    while uses[node.id] == 1 and isinstance(node, (Project, Filter, Aggregate)):
        path.append(node)
        node = nodes[node.input]
    if (uses[node.id] != 1 or not isinstance(node, Join) or node.kind != "cross"
            or node.keys or node.predicate != _TRUE):
        return

    trace = _trace(path, node, probe, nodes, validated.schemas)
    if trace is None:
        return
    copies = tuple(Projection(name, Expr("column", column=trace.columns.get(name, name)))
                   for name in validated.schemas[node.id])
    revised = nodes.copy()
    revised[node.id] = Project(node.id, node.right, copies, False)
    snapshot = validated.snapshot
    keep = _plan_descendants(revised, snapshot.plan.root)
    for edits in trace.alternatives(probe):
        plan = replace(snapshot.plan, nodes=tuple(edits.get(n.id, n) for n in revised.values() if n.id in keep))
        result = ValidatedPlan(replace(snapshot, plan=plan))
        if result.schemas[probe.id] == validated.schemas[probe.id]:
            yield result


def proves_domain_elimination(before, after, row_bound):
    """Prove the two complete bags, including every check on the enlarged input."""
    from .lateral_expansion import expand_lateral_joins

    a, b = before.snapshot, after.snapshot
    if (a.stage_graph or b.stage_graph or a.plan.subplans or b.plan.subplans or a.semantic_mode
            or not any(isinstance(n, Join) and n.kind == "cross" for n in a.plan.nodes)):
        return False

    nodes = a.plan.node_map()
    safe = bag_observed_nodes(before, nodes, expand_lateral=True)
    uses = Counter(child for n in nodes.values() for child in plan_node_inputs(n))
    for probe in nodes.values():
        if (not isinstance(probe, Join) or probe.kind not in {"inner", "left", "left_semi", "left_anti"}
                or not probe.keys or not safe[probe.id] or not _total_probe_expression(probe.predicate)):
            continue
        try:
            for candidate in _substitutions(before, probe, nodes, uses):
                # The removed domain can itself read parameters from an
                # enclosing invocation. Expand only after proving the local
                # substitution, when the lookup no longer needs those bindings.
                candidate = expand_lateral_joins(candidate, row_bound=row_bound)
                target = expand_lateral_joins(after, row_bound=row_bound)
                # The algebra checks all COUNT guards at their producers,
                # including groups outside D. If one could fail, even an exact
                # match of the two layouts is insufficient.
                if proven_observation(candidate.snapshot, target.snapshot, before_evaluation=True, row_bound=row_bound,
                                      schemas=(candidate.schemas, target.schemas), preserve_scan_order=False) == "bag":
                    analyze_validated(before)
                    analyze_validated(after)
                    return True
        except (SnapshotError, AnalysisError):
            continue
    return False
