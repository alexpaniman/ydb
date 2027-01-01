"""Identify aggregate inputs for proofs, conditional reports and rounding examples.

The same grouping keys and argument may feed both AVG(x) and AVG(DISTINCT x).
A condition on the histogram of one gives no guarantee about the other.
"""

from dataclasses import dataclass, replace

from . import floating, smt
from .aggregate_stability import bounded_average_sums, common_rounded_integer, power_of_two_divisor, stable_integer_average
from .bounds import RowBound, column_integer_range, rows_with_fixed_columns
from .integral_average import integral_average_input
from .integral_variance import integral_deviation_input
from .ir import Aggregate, AggregateTrait, Filter, PlanNode, Project, Scan, Snapshot, Table
from .keys import scan_unique_key
from .scan_filters import filtered_domain, stored_filter
from .types import DOUBLE, FLOAT_TYPES, INTEGER_TYPES, integer_bounds, is_exact_group_type


def aggregate_groups(snapshot: Snapshot) -> list[dict]:
    """Identify the grouping inputs in the original plan before any proof reductions."""
    return [{"node": n.id, "input": n.input, "keys": list(n.keys)}
            for n in snapshot.plan.nodes if isinstance(n, Aggregate)]


def _contains_scan_key(source, columns, nodes, catalog):
    """Follow only direct aliases through operators that cannot add copies."""
    while isinstance(source, (Filter, Project)):
        if isinstance(source, Project):
            columns = {c.expression.column for c in source.columns
                       if c.output in columns and c.expression.kind == "column" and not c.error_on_null}
        source = nodes[source.input]
    if not isinstance(source, Scan):
        return False
    key = scan_unique_key(source, catalog[source.table])
    return key is not None and key <= columns


def fold_argument_deduplication(node: Aggregate, nodes, *, recheck_average=False, recheck_deviation=False, split_double=False,
                                catalog=None) -> Aggregate:
    """Recognize a single reduction over distinct (group keys, argument).

    The inner group emits one representative per value, including NULL.
    Each admitted reduction ignores that NULL but retains the enclosing
    group. A floating reduction still needs a separate stability check.
    """
    if node.distinct_all or len(node.aggregates) != 1:
        return node
    trait, = node.aggregates
    if trait.distinct or trait.unwrap:
        return node
    if trait.floating_reduction:
        # This exposes the input set only. The split proof checks every
        # lane for stability before comparing the reconstructed operators.
        if not split_double or node.phase != "intermediate":
            return node
    elif trait.function == "avg":
        # A completed AVG may change visitation order when deduplication
        # moves. Only fold it for a proof that rechecks arithmetic stability
        # on the full pre-deduplication bag, without assuming scan order.
        if (node.phase != "intermediate" and not (recheck_average and node.phase == "undefined")
                or trait.state is None
                or trait.state.kind not in {"decimal", "integral_double_v1"}):
            return node
    elif integral_deviation_input(trait):
        # A key-only group can change the order of the surviving integers.
        # Only the logical bag proof rechecks Welford stability after this fold.
        if not recheck_deviation or node.phase != "undefined":
            return node
    elif trait.state is not None:
        return node
    elif trait.function != "count" and (
        trait.function not in {"sum", "min", "max"} or trait.output_type not in INTEGER_TYPES
    ):
        return node
    inner = nodes[node.input]
    if (not isinstance(inner, Aggregate) or inner.phase != "undefined" or inner.distinct_all
            or inner.aggregates):
        return node
    required = set(node.keys) | {trait.input}
    # GROUPING SETS can drop keys *after* deduplication. Extra keys can
    # split one value into multiple rows unless the retained tuple already
    # identifies a single row. Never use uniqueness of the wider tuple.
    if (required == set(inner.keys)
            or (trait.function == "count" and catalog is not None and required < set(inner.keys)
                and _contains_scan_key(nodes[inner.input], required, nodes, catalog))):
        return replace(node, input=inner.input, aggregates=(replace(trait, distinct=True),))
    return node


def _double_comparisons(source, name, nodes):
    """Yield required comparisons on this value, following only transparent aliases."""
    converse = {"eq": "eq", "gt": "lt", "lt": "gt", "gte": "lte", "lte": "gte"}
    while isinstance(source, (Filter, Project)):
        if isinstance(source, Project):
            aliases = {c.output: c.expression.column for c in source.columns if c.expression.kind == "column"}
            if name not in aliases:
                return
            name = aliases[name]
        else:
            pending = [source.predicate]
            while pending:
                predicate = pending.pop()
                op = predicate.kind
                if op == "and":
                    pending.extend(predicate.args)
                    continue
                if op not in converse or predicate.null_safe:
                    continue
                column, literal = predicate.args
                if column.kind == "literal":
                    column, literal, op = literal, column, converse[op]
                if (column.kind != "column" or column.column != name or literal.kind != "literal"
                        or literal.result_type != DOUBLE or type(literal.value) is not int):
                    continue
                yield op, floating.literal_bits(literal.value)
        source = nodes[source.input]


def _stable_double_reduction(source, trait, nodes, *, max_rows=None):
    """Prove that representative and ordering choices preserve this binary64 result."""
    if trait.function == "count" or max_rows is not None and max_rows <= 1:
        return True
    for op, value in _double_comparisons(source, trait.input, nodes):
        # All these comparisons reject NULL and NaN. A nonzero
        # equality fixes one bit pattern. DISTINCT leaves at most one
        # member. Two ordinary copies have a single possible sum x+x.
        positive = floating.less(floating.ZERO, value) == smt.TRUE
        negative = floating.less(value, floating.ZERO) == smt.TRUE
        extrema = trait.function in {"min", "max"}
        if (op == "eq" and (positive or negative)
                and (trait.distinct or extrema or max_rows is not None and max_rows <= 2)):
            return True
        # MIN and MAX can also consume many nonzero numbers. All
        # copies of the extreme then have exactly the same bits.
        if extrema:
            zero = floating.equal(value, floating.ZERO) == smt.TRUE
            if ((op in {"gt", "gte"} and positive) or (op in {"lt", "lte"} and negative)
                    or (op in {"gt", "lt"} and zero)):
                return True
    return False


@dataclass(frozen=True, slots=True)
class ScanGroup:
    """Bounds on one logical group's input, independent of its visit order."""
    source: Scan | Filter | Project
    nodes: dict[str, PlanNode]
    table: Table
    domain: RowBound
    fixed: frozenset[str]
    aliases: dict[str, str]
    rows: int

    def stable(self, trait: AggregateTrait) -> bool:
        """Check each trait on the same bag of surviving rows."""
        rows = self.rows
        if not integral_average_input(trait, allow_distinct=True):
            return _stable_double_reduction(self.source, trait, self.nodes, max_rows=rows)
        if rows >= 1 << 64:
            return False
        if rows <= 2:
            return True

        # DISTINCT removes repeated integers before conversion. For ordinary
        # AVG, fixing the argument as well as the group bounds its multiplicity.
        low, end = integer_bounds(trait.state.source_type)
        high = end - 1
        copies = 1 if trait.distinct else rows
        column = self.aliases.get(trait.input)
        if column is not None and not self.table.derived_from:
            low, high = column_integer_range(self.domain, self.table, column) or (low, high)
            if not trait.distinct:
                copies = min(rows, rows_with_fixed_columns(self.domain, self.table, self.fixed | {column}))
            elif column in self.fixed:
                return True
        # A fixed field is constant within one group. An interval can
        # also convert to a single binary64 value across every group.
        converted = common_rounded_integer(low, high)
        if converted is not None or column in self.fixed:
            units = (abs(converted) // power_of_two_divisor(converted) if converted is not None
                     else max(abs(low), abs(high)))
            members = min(rows, high - low + 1) if trait.distinct else rows
            return stable_integer_average(members, units, constant_input=True)
        return bounded_average_sums(low, high, rows, copies)


def direct_scan_group(group, snapshot, nodes, bound) -> ScanGroup | None:
    """Follow direct aliases from a single scan to the reduction, without fanout."""
    path = []
    source = nodes[group.input]
    while isinstance(source, (Filter, Project)):
        if isinstance(source, Project) and source.logical_window:
            return None
        path.append(source)
        source = nodes[source.input]
    if not isinstance(source, Scan):
        return None
    table = snapshot.table_map()[source.table]
    columns = table.column_map()
    aliases = {c.output: c.source for c in source.columns}
    filters = []
    for node in reversed(path):
        if isinstance(node, Filter):
            filters.append(stored_filter(node.predicate, aliases, columns))
        else:
            aliases = {c.output: aliases[c.expression.column] for c in node.columns
                       if c.expression.kind == "column" and c.expression.column in aliases}
    domain = filtered_domain(table, bound, filters)
    fixed = frozenset(aliases[k] for k in group.keys if k in aliases)
    return ScanGroup(nodes[group.input], nodes, table, domain, fixed, aliases, rows_with_fixed_columns(domain, table, fixed))


def private_distinct_input(node: Aggregate, context) -> Aggregate:
    """Expose the input classes. Callers must justify all representative and order choices."""
    if (node.phase != "undefined" or node.distinct_all or len(node.aggregates) != 1
            or context.parents[node.input] != {node.id} or context.snapshot.plan.subplans):
        return node
    trait, = node.aggregates
    inner = context.nodes[node.input]
    if (trait.distinct or trait.unwrap or not (trait.uses_floating_schedule or trait.function == "count")
            or not isinstance(inner, Aggregate) or inner.phase != "undefined" or inner.distinct_all or inner.aggregates
            or set(inner.keys) != set(node.keys) | {trait.input}):
        return node
    schema = context.schemas[inner.id]
    if (schema[trait.input].type not in FLOAT_TYPES and not integral_deviation_input(trait)
            or any(not is_exact_group_type(schema[k].type) for k in node.keys)):
        return node
    return replace(node, input=inner.input, aggregates=(replace(trait, distinct=True),))


def fold_double_deduplication(node: Aggregate, context) -> Aggregate:
    """Fold a private key-only group only when its chosen payload and order are immaterial."""
    direct = private_distinct_input(node, context)
    if direct is not node:
        trait, = direct.aggregates
        if trait.function == "count" or (context.schemas[direct.input][trait.input].type == DOUBLE
                and _stable_double_reduction(context.nodes[direct.input], trait, context.nodes)):
            return direct
    return node


def moment_kind(trait: AggregateTrait, include_deviation: bool) -> tuple[str, str, bool] | None:
    """Identify the arithmetic and multiplicity required on one input field."""
    if (integral_average_input(trait, allow_distinct=True)
            or include_deviation and integral_deviation_input(trait, allow_distinct=True)):
        return trait.state.source_type, trait.function, trait.distinct
    return None


def moment_requirements(snapshot: Snapshot, include_deviation: bool, *, include_partial=False) -> list[dict]:
    """Report each premise on the original input, before any split-arm deduplication."""
    nodes = snapshot.plan.node_map()
    inputs = []
    for group in snapshot.plan.nodes:
        if not isinstance(group, Aggregate):
            continue
        if include_partial and group.phase == "intermediate":
            group = fold_argument_deduplication(group, nodes)
        elif group.phase != "undefined":
            continue
        elif (include_deviation and snapshot.stage_graph is None and len(group.aggregates) == 1
              and integral_deviation_input(group.aggregates[0])):
            # Report the pre-group input and require one copy of each raw
            # integer. The CSV and SMT checks can then read the same rows
            # in either direction of the DISTINCT expansion.
            group = fold_argument_deduplication(group, nodes, recheck_deviation=True)
        lanes = {(t.input, kind) for t in group.aggregates if (kind := moment_kind(t, include_deviation)) is not None}
        for arg, (source_type, function, distinct) in sorted(lanes):
            entry = {"node": group.id, "input": group.input, "keys": list(group.keys), "argument": arg, "type": source_type}
            if distinct:
                entry["distinct"] = True
            if include_deviation:
                entry["function"] = function
            inputs.append(entry)
    return inputs
