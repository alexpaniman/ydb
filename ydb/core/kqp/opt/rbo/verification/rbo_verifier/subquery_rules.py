"""Shared premises for changing the shape of a logical subquery.

These functions check local conditions on order, invocation fields and
empty groups. The caller must still check the full transformed plans.
"""

from collections import Counter
from dataclasses import replace
from itertools import count

from .analysis import project_effects
from .effects import row_local
from .ir import (
    Aggregate, AggregateTrait, Expr, Filter, Join, JoinKey, LateralApply, Limit, MarkJoin, Project, Projection, Scan, Sort, UnionAll,
    _closed_probe_input, _plan_descendants, _total_probe_expression, plan_node_inputs,
)
from .join import Payload, shape
from .types import BOOL, INTEGER_TYPES, STRING_TYPES, key_matches_itself


def conjunction(terms):
    if not terms:
        return Expr("literal", result_type=BOOL, nullable=False, value=True)
    return terms[0] if len(terms) == 1 else Expr("and", tuple(terms))


def copy_column(name, source):
    return Projection(name, Expr("column", column=source))


def parameter_keys(columns, aliases, *, null_safe=False):
    """Reattach a copied parameter even when its value is NULL or Decimal NaN."""
    def match(name, alias):
        source = columns[name]
        ordinary = key_matches_itself(source.type, source.nullable, equal_nulls=False)
        return JoinKey(name, alias, equal_nulls=null_safe or not ordinary)

    return tuple(match(name, alias) for name, alias in aliases.items())


def counted_minimum(fresh, source, keys, minimum):
    """Count every lookup row, even when the value passed to MIN is NULL."""
    unit, count = fresh("one"), fresh("count")
    copies = tuple(copy_column(k, k) for k in (*keys, minimum.input))
    one = Projection(unit, Expr("literal", result_type="Uint64", nullable=False, value=1))
    marked = Project(fresh("marked"), source, (*copies, one), False)
    cardinality = AggregateTrait(unit, "count", count, "Uint64", False, False, False)
    group = Aggregate(fresh("scalar"), marked.id, keys, (cardinality, minimum), "undefined", False)
    return marked, group, count


def _keeps_partition_match(predicate, window, keys):
    """A positive ROW_NUMBER prefix keeps a witness from every partition."""
    if not isinstance(window, Project) or not window.logical_window:
        return False
    if predicate.kind != "lte":
        return False
    index, count = predicate.args
    if (index.kind != "column" or count.kind != "literal" or count.result_type != "Uint64"
            or count.value <= 0):
        return False
    expressions = {c.output: c.expression for c in window.columns}
    rank = expressions[index.column]
    return (rank.kind == "window_row_number" and all(
        expressions[k].kind == "column" and expressions[k].column in (rank.partition_by or ()) for k in keys))


def simplify_probe_inputs(snapshot, schemas):
    """Remove private reductions that preserve the set of probe keys.

    Only the match is observable on the tested side of a semi/anti join.
    Keep the Window itself so its inputs, capacity and any guards still
    have to pass the usual proof. Never move a residual join predicate.
    """
    plan = snapshot.plan
    if plan.subplans or snapshot.stage_graph:
        return None
    nodes = plan.node_map()
    uses = Counter(child for n in plan.nodes for child in plan_node_inputs(n))
    true = Expr("literal", result_type=BOOL, nullable=False, value=True)
    replacements = {}
    for join in plan.nodes:
        if not isinstance(join, Join) or join.predicate != true:
            continue
        left, right = shape(join.kind).payloads
        if right is Payload.ABSENT:
            probe, keys = nodes[join.right], {k.right for k in join.keys}
        elif left is Payload.ABSENT:
            probe, keys = nodes[join.left], {k.left for k in join.keys}
        else:
            continue
        if uses[probe.id] != 1 or any(schemas[probe.id][k].type not in INTEGER_TYPES | STRING_TYPES | {BOOL} for k in keys):
            continue
        if (isinstance(probe, Aggregate) and probe.phase == "undefined" and probe.keys
                and not probe.aggregates and not probe.distinct_all):
            copies = tuple(copy_column(k, k) for k in probe.keys)
            replacements[probe.id] = Project(probe.id, probe.input, copies, False)
        elif isinstance(probe, Filter) and _keeps_partition_match(probe.predicate, nodes[probe.input], keys):
            replacements[probe.id] = replace(probe, predicate=true)
    if not replacements:
        return None
    return replace(snapshot, plan=replace(plan, nodes=tuple(replacements.get(n.id, n) for n in plan.nodes)))


def projection_chain(nodes, node):
    wrappers = []
    while isinstance(node, Project):
        effects = project_effects(node)
        if node.logical_window or effects.has_windows or effects.has_errors or effects.totality is not None:
            return (), None
        wrappers.append(node)
        node = nodes[node.input]
    return reversed(wrappers), node


def empty_group_columns(traits, domain_fields):
    columns = list(domain_fields)
    for trait in traits:
        column = copy_column(trait.output, trait.output)
        if trait.function == "count":
            zero = Expr("literal", result_type="Uint64", nullable=False, value=0)
            restored = Expr("if_present", (column.expression, Expr("bound", depth=0), zero), result_type="Uint64", nullable=False)
            column = replace(column, expression=restored)
        columns.append(column)
    return tuple(columns)


def is_key_only_group(node):
    """Nonempty GROUP BY with no reductions. It preserves empty input."""
    return (isinstance(node, Aggregate) and node.phase == "undefined" and bool(node.keys)
            and not node.aggregates and not node.distinct_all)


def repeatable_lookup_group(group: Aggregate) -> bool:
    """Reductions that preserve a key's result under any visit order.

    Fixed-width SUM wraps modulo the output width, so reordering or
    evaluating another parameter's group cannot affect its result.
    Decimal SUM and rounded reductions need separate arithmetic proofs.
    """
    return (group.phase == "undefined" and not group.distinct_all
            and all(not t.unwrap and t.state is None and not t.floating_reduction
                    and (t.function in {"count", "min", "max"}
                         or t.function == "sum" and t.output_type in INTEGER_TYPES)
                    for t in group.aggregates))


def is_scalar_group(group):
    return (isinstance(group, Aggregate) and not group.keys and group.phase == "undefined" and not group.distinct_all
            and all(not t.unwrap and not t.floating_reduction and t.function in {"count", "sum", "avg", "min", "max"}
                    and (t.function == "count" or t.output_nullable) for t in group.aggregates))


def null_on_empty_group(group, projects, outputs):
    """Can a single left join supply the complete scalar result on a miss?

    is_scalar_group has checked the aggregate. Evaluate the empty case
    separately because the grouped right side produces no row on a miss.
    Only propagate NULL through total, strict arithmetic and aliases.
    """
    nulls = {t.output for t in group.aggregates if t.function != "count"}

    def strict(expr):
        if expr.kind == "column":
            return expr.column in nulls
        if expr.kind in {"literal", "null"}:
            return expr.kind == "null"
        if expr.kind == "if" and all(a.kind in {"literal", "null"} for a in expr.args):
            # A typed optional literal, e.g. IF(true, 1.20, NULL).
            return False
        if expr.kind in {"add", "sub", "mul"}:
            operands = [strict(a) for a in expr.args]
            return None if None in operands else any(operands)
        return None

    for project in projects:
        facts = {c.output: strict(c.expression) for c in project.columns}
        if None in facts.values():
            return False
        nulls = {name for name, empty in facts.items() if empty}
    return set(outputs) <= nulls


def grouped_aggregate(group, source, keys, input_schema):
    # Each produced group is nonempty. The left join will restore the
    # scalar aggregate's missing-row result for keys with no input.
    traits = tuple(t if t.function == "count" else replace(t, output_nullable=input_schema[t.input].nullable)
                   for t in group.aggregates)
    return replace(group, input=source, keys=keys, aggregates=traits)


def subquery_form(snapshot, nodes, keep, subplans):
    plan = replace(snapshot.plan, nodes=tuple(n for i, n in nodes.items() if i in keep), subplans=subplans)
    return replace(snapshot, plan=plan)


def inline_binding(validated, sub, nodes, fresh, *, drop_binding=False):
    """Remove a virtual binding after replacing it at its only consumer."""
    snapshot = validated.snapshot
    remaining = tuple(s for s in snapshot.plan.subplans if s != sub)
    if drop_binding:
        # A virtual value expires at its Filter. A physical column carrying
        # the same name must not shadow a field on a later join's other port.
        site, = sub.consumers
        filtered = replace(nodes[site], id=fresh("filter"))
        nodes[filtered.id] = filtered
        nodes[site] = Project(site, filtered.id, tuple(copy_column(k, k) for k in validated.schemas[site]), False)
        remaining = tuple(replace(s, consumers=(filtered.id,)) if s.consumers == (site,) else s for s in remaining)
    keep = _plan_descendants(nodes, snapshot.plan.root)
    for sibling in remaining:
        keep |= _plan_descendants(nodes, sibling.root)
    return subquery_form(snapshot, nodes, keep, remaining)


def fresh_names(validated):
    plan = validated.snapshot.plan
    used = {n.id for n in plan.nodes} | {s.binding for s in plan.subplans} | {
        name for schema in validated.schemas.values() for name in schema
    }
    ids = count()

    def fresh(label):
        name = f"$subquery.{label}.{next(ids)}"
        while name in used:
            name = f"$subquery.{label}.{next(ids)}"
        return name

    return fresh


def bag_consumer(node, *, checked_counts=False, total=_total_probe_expression):
    if isinstance(node, (Project, Filter)):
        return row_local(node, checked_counts=checked_counts, total=total)
    if isinstance(node, Join):
        return total(node.predicate)
    if isinstance(node, MarkJoin):
        # A mark is a disjunction over the matching group. Permuting
        # either input preserves all left occurrences and their marks.
        return True
    if isinstance(node, Sort):
        return node.phase == "undefined" and node.limit is None
    if isinstance(node, Aggregate):
        return node.phase == "undefined" and all(t.function in {"count", "min", "max", "distinct"} and not t.unwrap
                                                 and t.state is None and not t.floating_reduction for t in node.aggregates)
    return isinstance(node, UnionAll)


def terminal_lookup_slice(snapshot, nodes, consumer):
    """A total, single-valued lookup can be attached before a result slice.

    Start from an unordered scan. The lookup preserves one occurrence per
    probe, including a NULL for a missing key. The same filter or projection
    therefore gives the same bag before the optional Sort. The final proof
    still compares the sort keys, ties, count, offset and returned columns.
    """
    if len(snapshot.plan.subplans) != 1 or not isinstance(consumer, (Filter, Project)):
        return False

    def copies(node):
        while (node.id != consumer.id and isinstance(node, Project) and bag_consumer(node)
               and all(c.expression.kind == "column" for c in node.columns)):
            node = nodes[node.input]
        return node

    source = copies(nodes[snapshot.plan.root])
    # Even a zero prefix preserves equivalence here. The caller must
    # independently rule out a second lookup row for every parameter.
    # Leave every Take intact for the final result signature, including
    # client caps outside an SQL limit and offset.
    if not isinstance(source, Limit):
        return False
    while isinstance(source, Limit):
        if (source.phase != "undefined" or source.ensure_at_most_one
                or source.count.kind != "literal" or source.count.value < 0):
            return False
        source = copies(nodes[source.input])
    if isinstance(source, Sort) and bag_consumer(source):
        source = copies(nodes[source.input])
    if source.id != consumer.id:
        return False
    probe = nodes[consumer.input]
    while isinstance(probe, (Project, Filter)) and bag_consumer(probe):
        probe = nodes[probe.input]
    return isinstance(probe, Scan) and _closed_probe_input(probe.id, nodes, {})


def positive_prefix(limit):
    return (isinstance(limit, Limit) and limit.phase == "undefined" and not limit.ensure_at_most_one
            and limit.offset is None and limit.count.kind == "literal" and limit.count.value > 0)


def _singleton_prefix(limit, nodes):
    """A positive prefix cannot select between rows of a global aggregate."""
    if not positive_prefix(limit):
        return False
    _, group = projection_chain(nodes, nodes[limit.input])
    return is_scalar_group(group)


def _numbered_bag(project):
    """A keyed ROW_NUMBER chooses its own order among peers.

    With neither partition nor order keys it can observe the incoming
    sequence. Refuse mixed windows and projections with other effects.
    """
    ranks = [c.expression for c in project.columns if c.expression.kind == "window_row_number"]
    return (len(ranks) == 1 and bool(ranks[0].partition_by or ranks[0].order_by)
            and all(c.expression.kind in {"column", "window_row_number"} and not c.require_total
                    and not c.error_on_null and c.require_at_most_one is None for c in project.columns))


def bag_observed_nodes(validated, nodes, *, checked_counts=False, stable_group=None, total=_total_probe_expression,
                       bag_roots=(), allow_row_number=False, expand_lateral=False):
    # Every consumer of a replaced relation must tolerate a change in row
    # visitation. A single LIMIT, window or checked projection on any path
    # can expose it, including on a second use of a shared relation.
    safe = {validated.snapshot.plan.root: True}
    safe.update(dict.fromkeys(bag_roots, True))
    for ident in reversed(validated.schemas):
        # A count guard above the rewrite stays on its actual rows. The
        # independent signature comparison must also prove this guard total.
        node = nodes[ident]
        carries_bag = safe.get(ident, False)
        if carries_bag:
            if isinstance(node, Aggregate) and stable_group is not None:
                carries_bag = node.phase == "undefined" and stable_group(ident)
            elif isinstance(node, Limit) and stable_group is not None:
                carries_bag = _singleton_prefix(node, nodes)
            elif allow_row_number and isinstance(node, Project) and node.logical_window:
                carries_bag = _numbered_bag(node)
            elif expand_lateral and isinstance(node, LateralApply):
                # The caller must expand the invocation and prove the
                # entire resulting bag, including all producer checks.
                carries_bag = True
            else:
                carries_bag = bag_consumer(node, checked_counts=checked_counts, total=total)
        for child in plan_node_inputs(node):
            safe[child] = safe.get(child, True) and carries_bag
    return safe


def copy_origins(node, nodes, schemas):
    """Follow row-preserving column copies to a common producer."""
    fields = {k: k for k in schemas[node.id]}
    while isinstance(node, Project) and not node.logical_window:
        if any(c.expression.kind != "column" or c.error_on_null or c.require_total
               or c.require_at_most_one is not None for c in node.columns):
            break
        aliases = {c.output: c.expression.column for c in node.columns}
        fields = {k: aliases[v] for k, v in fields.items()}
        node = nodes[node.input]
    return node.id, fields
