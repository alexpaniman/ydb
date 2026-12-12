"""A sufficient bag-algebra equality check for validated logical plans.

A product enumerates one occurrence of each independent factor. Filters
constrain those tuples and projections name scalar expressions on them. A
group contributes one row per distinct key, or one row for global aggregation,
with traits computed from the same multiset of selected tuples. Terminal
ORDER BY and LIMIT apply to the resulting rows. Interning uses structural
equality, including the complete scalar operation and its argument bindings.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from functools import cache
from math import prod

from . import decimal, smt
from .bounds import column_decimal_abs_sum, column_integer_range, column_text_limit, table_dependencies, table_key_row_bounds, table_rows
from .group_cardinality import (
    coefficient_filter_rejects, companion_group_rows, exact_constant_variance, singleton_numbered_group,
)
from .integral_average import group_profile, integral_average_input, rounded_integer
from .integral_variance import integral_deviation_input, stable_variance_domain
from .scalar import Encoder, decimal_additive_finite_abs_bound, decimal_integral_arithmetic_finite_abs_bound
from .types import (
    DATE_TIME_BOUNDS, DOUBLE, INTEGER_TYPES, MAX_STORED_TEXT_BYTES, STORED_TEXT_BYTES, STRING_TYPES, integer_bounds, is_ordered_type,
)
from .ir import (
    Aggregate, AggregateTrait, AverageStateType, Column, EmptySource, ExistsSubplan, Expr, Filter, InSubplan, Join, Limit, OuterBind, Project, Projection,
    ScalarSubplan, Scan, ScanColumn, SnapshotError, Sort, UnionAll, WINDOW_PEER_ORDER_KINDS, _closed_probe_input, _conjuncts, _disjuncts,
    _plan_descendants, _total_probe_expression, checked_concat_corridor, expression_columns, has_bound_body, plan_node_inputs,
    snapshot_expressions,
)


class _OutsideAlgebra(Exception):
    pass


# The post-evaluation signature may use operations whose domain was checked by
# the row evaluator. The pre-evaluation signature admits a narrower fragment.
_PURE = frozenset({
    "literal", "null", "void", "parameter", "bound", "exists", "not", "and", "or", "eq",
    "lt", "lte", "gt", "gte", "in", "add", "sub", "mul", "div", "if", "if_present",
    "utf8_bytes", "widen_integral", "cast_integral", "decimal_to_int", "decimal_abs",
    "cast_decimal", "utc_year", "to_timestamp", "stable_pickle", "cast_double", "sqrt_double", "is_nan_double", "opaque_double",
})
_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
_FALSE = replace(_TRUE, value=False)
_TRANSITIVE_TYPES = INTEGER_TYPES | STRING_TYPES | DATE_TIME_BOUNDS.keys()


@dataclass(frozen=True)
class _Rows:
    factors: frozenset[int]
    predicates: frozenset[int]
    columns: dict[str, int]
    max_rows: int = decimal.INF
    order: tuple | None = None
    limit: tuple | None = None
    exactly_one: bool = False

    def bag(self):
        if self.order is not None or self.limit is not None:
            raise _OutsideAlgebra
        return self.factors, self.predicates


def _outer_join_fields(intern, kind, left, right, left_domain, right_domain, matches):
    """Name both relation instances and every padded output by its role.

    RIGHT JOIN preserves the second input. Swapping both domains and
    columns gives the same bag of matched and NULL-extended rows. The
    caller has already separated ON conditions from preserved filters.
    """
    if kind == "right":
        kind = "left"
        left, right = right, left
        left_domain, right_domain = right_domain, left_domain
    join = intern(("join", kind, left_domain, right_domain, matches))
    fields = {name: intern(("join column", join, side, value))
              for side, source in enumerate((left, right)) for name, value in source.columns.items()}
    return join, fields


def _product_row_bound(source, unique_keys, owners, equalities, factor_bounds):
    # For a fixed row of the seed table, an ordinary equality on every
    # component of a unique key admits at most one matching row. Follow
    # these dependencies through a star or chain of inner equijoins.
    if not 2 <= len(source.factors) <= 64 or not source.predicates:
        return source.max_rows
    links = defaultdict(set)
    for predicate in source.predicates:
        if predicate in equalities:
            a, b = equalities[predicate]
            if a in owners and b in owners and owners[a][1] == owners[b][1]:
                links[a].add(owners[b][0])
                links[b].add(owners[a][0])
    if not links:
        return source.max_rows
    # Fix one row per seed. A complete UNIQUE key determined by those rows
    # determines at most one matching row of its table. Recompute the closure
    # after each removal so cyclic dependencies cannot remove their last seed.
    seeds = set(source.factors)
    determinants = {}
    for factor in seeds:
        keys = [tuple(links[field] for field in key) for key in unique_keys.get(factor, ())]
        complete = [key for key in keys if all(key)]
        if complete:
            determinants[factor] = complete

    # Eliminate expensive dimensions first; for equal bounds prefer simple
    # keys, retaining fact rows which can determine several other tables.
    def priority(factor):
        return -factor_bounds.get(factor, decimal.INF), min(map(len, determinants[factor])), factor

    for candidate in sorted(determinants, key=priority):
        known = seeds - {candidate}
        while candidate not in known:
            more = {f for f in determinants.keys() - known if any(
                all(origins & known for origins in key) for key in determinants[f]
            )}
            if not more:
                break
            known.update(more)
        if candidate in known:
            seeds.remove(candidate)
    return min(source.max_rows, prod(factor_bounds.get(f, decimal.INF) for f in seeds))


def _union_columns(node, sources, intern, layouts):
    # Arm order gives each occurrence its own tag, even for UNION ALL of
    # the same producer twice. Map columns through each arm's own port.
    domains = []
    fields = [[] for _ in node.output]
    for arm, source in zip(node.inputs, sources):
        domain = source.bag()
        values = [source.columns[name] for name in arm.columns]
        factor = next(iter(source.factors)) if len(source.factors) == 1 else None
        if (not source.predicates and factor in layouts
                and all(v in layouts[factor][1] for v in values)):
            domains.extend(layouts[factor][0])
            for dest, v in zip(fields, values):
                dest.extend(layouts[factor][1][v])
        else:
            domains.append(domain)
            for dest, v in zip(fields, values):
                dest.append(v)
    union = intern(("union all", tuple(domains)))
    layout = {}
    columns = {}
    for name, field in zip(node.output, fields):
        key = intern(("union column", union, tuple(field)))
        columns[name] = key
        layout[key] = tuple(field)
    layouts[union] = (tuple(domains), layout)
    return union, columns


def _padding_filters(plan, schemas):
    """Find filter uses that discard every NULL-extended row of an outer join."""
    joins = {n.id: n for n in plan.nodes if isinstance(n, Join) and n.kind in {"left", "right", "full"}}
    if not joins:
        return set()
    # A subquery bound at the filter can fail on an unmatched row even
    # when a different conjunct would discard that row.
    calls = {c for s in plan.subplans for c in s.consumers}
    return {f.id for f in plan.nodes if isinstance(f, Filter) and f.input in joins and f.id not in calls
            and _total_probe_expression(f.predicate) and _rejects_padding(joins[f.input], f.predicate, schemas)}


def _rejects_padding(join, predicate, schemas):
    # A direct operand of a strict comparison must be present for TRUE.
    # OR, NULL-safe equality and expressions like COALESCE cannot supply
    # this fact about a column nested inside them.
    required = {a.column for term in _conjuncts(predicate)
                if term.kind in {"eq", "lt", "lte", "gt", "gte"} and not term.null_safe
                for a in term.args if a.kind == "column"}
    return ((join.kind == "left" or not required.isdisjoint(schemas[join.left]))
            and (join.kind == "right" or not required.isdisjoint(schemas[join.right])))


def _padded_column(expr):
    # A required value may have an explicit lift to an optional type.
    if (expr.kind == "if" and expr.args[0] == Expr("literal", result_type="Bool", nullable=False, value=True)
            and expr.args[2].kind == "null"):
        expr = expr.args[1]
    return expr if expr.kind in {"column", "null"} else None


def _before_deduplication(node, nodes):
    """Recognize a single reduction over exactly (group keys, argument).

    The inner group emits one representative per value, including NULL.
    Each admitted reduction ignores that NULL but retains the enclosing
    group. SUM uses the same fixed-width addition on both sides.
    """
    if node.distinct_all or len(node.aggregates) != 1:
        return node
    trait, = node.aggregates
    if trait.distinct or trait.unwrap:
        return node
    if trait.function == "avg":
        # Only the split proof can consume this state. It rechecks the
        # accumulator and count bounds on the full pre-deduplication bag.
        if node.phase != "intermediate" or trait.state is None or trait.state.kind != "decimal":
            return node
    elif trait.state is not None:
        return node
    elif trait.function != "count" and (
        trait.function not in {"sum", "min", "max"} or trait.output_type not in INTEGER_TYPES
    ):
        return node
    inner = nodes[node.input]
    if (isinstance(inner, Aggregate) and inner.phase == "undefined" and not inner.distinct_all
            and not inner.aggregates and set(inner.keys) == set(node.keys) | {trait.input}):
        return replace(node, input=inner.input, aggregates=(replace(trait, distinct=True),))
    return node


def _share_full_scans(snapshot, schemas):
    """Expose the underlying row of independently pruned reads to the partition lookup."""
    reads = defaultdict(list)
    consumers = {c for sub in snapshot.plan.subplans for c in sub.consumers}
    for node in snapshot.plan.nodes:
        if isinstance(node, Scan) and node.predicate is None and node.pushed_limit is None and node.id not in consumers:
            reads[node.table, node.storage].append(node)
    replacements = {}
    common = []
    if all(len(scans) == 1 for scans in reads.values()):
        return snapshot, schemas
    schemas = dict(schemas)
    for scans in reads.values():
        if len(scans) < 2:
            continue
        scan = scans[0]
        source = scan.id + ".full"
        while source in schemas:
            source += ".full"
        fields = {c.source: replace(schemas[n.id][c.output], name=c.source) for n in scans for c in n.columns}
        common.append(replace(scan, id=source, columns=tuple(ScanColumn(k, k) for k in fields), predicate_columns=()))
        schemas[source] = fields
        for n in scans:
            columns = tuple(Projection(c.output, Expr("column", column=c.source)) for c in n.columns)
            replacements[n.id] = Project(n.id, source, columns, False)
    # Each ordinary join port still visits the scan with a fresh row occurrence.
    nodes = (*common, *(replacements.get(n.id, n) for n in snapshot.plan.nodes))
    return replace(snapshot, plan=replace(snapshot.plan, nodes=nodes)), schemas


def _partition_window_join(join, group, row_input, aliases, schemas):
    """A complete lookup of the row's own partition supplies one aggregate value per row."""
    if (not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all
            or not group.aggregates or len(join.keys) != len(group.keys)):
        return None

    def origin(node_id):
        if node_id in aliases:
            return aliases[node_id]
        return node_id, {k: k for k in schemas[node_id]}

    source, rows = origin(row_input)
    other, grouped = origin(group.input)
    if source != other:
        return None
    links = [(k.left, k.right) if row_input == join.left else (k.right, k.left) for k in join.keys]
    if {key for _, key in links} != set(group.keys):
        return None
    for (field, key), link in zip(links, join.keys):
        column = schemas[group.input][key]
        if (rows[field] != grouped[key] or not (column.type in _TRANSITIVE_TYPES | {"Bool"} or decimal.is_type(column.type))
                or not link.equal_nulls and (column.nullable or decimal.is_type(column.type))):
            return None
    partition = tuple(grouped[key] for key in group.keys)
    columns = {name: Expr("column", column=value) for name, value in rows.items()}
    columns.update((key, Expr("column", column=grouped[key])) for key in group.keys)
    for trait in group.aggregates:
        column = schemas[group.input][trait.input]
        dtype = decimal.window_type(trait.function, column.type)
        if (dtype is None or trait.output_type != dtype or trait.output_nullable != (column.nullable or not group.keys)
                or trait.distinct or trait.unwrap):
            return None
        state = AverageStateType(decimal.sum_type(dtype), "Uint64", column.nullable) if trait.function == "avg" else None
        if trait.state != state:
            return None
        columns[trait.output] = Expr("window_" + trait.function, result_type=dtype, nullable=column.nullable,
                                     window_input=grouped[trait.input], partition_by=partition)
    return Project(join.id, source, tuple(Projection(name, expr) for name, expr in columns.items()), False, True)


def _single_scan_aggregate(nodes):
    """Row-local maps and filters preserve the identity of each contributing scan row.

    Equal grouping keys, arguments and predicates then admit the same visitations
    and partition choices for the same single-phase aggregate on either side.
    This includes rounded integral AVG and modular fixed-width SUM.
    """
    if (sum(isinstance(node, Scan) for node in nodes.values()) != 1
            or not all(isinstance(node, (Scan, Filter, Project, Aggregate)) for node in nodes.values())):
        return False
    aggregates = [node for node in nodes.values() if isinstance(node, Aggregate)]
    return len(aggregates) == 1 or (
        len(aggregates) == 2
        and any(_before_deduplication(node, nodes) is not node for node in aggregates)
    )


def _integer_divisor(value):
    # The low bit is the greatest power of two dividing a nonzero integer.
    # Zero is divisible by the modulus of every supported integer type.
    return (value & -value) or (1 << 64)


def _common_rounded_integer(low, high):
    # Conversion is monotone. All present values in the inclusive interval
    # convert alike if the endpoints round to the same binary64 number.
    first = rounded_integer(low)
    if low <= high and first == rounded_integer(high):
        return first
    return None


def _aggregate_units(trait, magnitude, divisor, converted):
    if trait.state is None or trait.state.kind not in {"binary64_variance_v1", "integral_double_v1"}:
        return None
    limits = integer_bounds(trait.state.source_type)
    if limits is None:
        return None
    if converted is not None:
        return abs(converted) // _integer_divisor(converted)
    maximum = max(-limits[0], limits[1] - 1)
    if magnitude is not None:
        maximum = min(maximum, magnitude)
    return maximum // divisor


def _bounded_average_sums(low, high, rows, per_value):
    """Check all proper partial sums of integer coefficients with bounded multiplicity."""
    members = min(rows, max(0, high - low + 1) * per_value)
    if members >= 1 << 64:
        return False
    if members <= 2:
        return True

    def largest_sum(first, last):
        # Fill the largest coefficients first. Ignore opposite-sign values:
        # they can never increase this one-sided extremum.
        slots = min(members - 1, max(0, last - max(1, first) + 1) * per_value)
        full, extra = divmod(slots, per_value)
        return per_value * full * (2 * last - full + 1) // 2 + extra * (last - full)

    # If all proper subtrees are exact, the root rounds the same integer sum
    # in every reduction order. A common power-of-two scale preserves this.
    return max(largest_sum(low, high), largest_sum(-high, -low)) <= 1 << 53


def _total_aggregate(trait, single_scan, max_rows, finite_sum_bound, units, constant_input, three_point_span,
                     finite_inputs=False):
    if trait.unwrap:
        return False
    if trait.function in {"min", "max", "distinct"} and trait.state is None:
        return trait.output_type != DOUBLE and (not trait.distinct or trait.output_type in INTEGER_TYPES)
    if trait.function == "count":
        # MiniKQL accumulates non-NULL indicators and combines partial counts
        # with Uint64 addition. Both compute the same residue modulo 2**64.
        return trait.state is None and trait.output_type == "Uint64"
    if trait.function == "sum" and trait.state is None and trait.output_type in INTEGER_TYPES:
        return True  # Fixed-width addition is associative modulo 2**64.
    if trait.state is not None and trait.state.kind in {"binary64_variance_v1", "integral_double_v1"}:
        if units is None:
            return False
        # With zero as the sole present value even a rounded positive count
        # yields +0 on division. Keep integral AVG's Uint64 count in range.
        zero_only = units == 0 and max_rows < 1 << 64
    if trait.function == "stddev_samp" and trait.state is not None and trait.state.kind == "binary64_variance_v1":
        # With two present integers both sequential Welford and merging two
        # singletons compute M2 = RN(RN(delta * delta) / 2), count = 2.
        # Reversing the inputs negates the rounded difference. Its square is
        # unchanged, including equal inputs. No integral source can overflow
        # binary64 here. The updated mean is unused by sample finalization.
        # Three integers on adjacent points of a power-of-two grid have
        # exact two-row means when their grid coordinates fit in +/-2**52.
        # Translate and scale to {0, 1, 2}. For {0, 1, 2}, every first
        # pair gives M2=2 after the third row. For {0, 0, 1}, the two
        # possibilities RN(2/3) and RN(1/2 + RN(1/6)) agree. Reflection
        # and power-of-two scaling cover the other nonconstant triples.
        # Only the two-row mean is consumed by the final update or merge.
        stable_triple = max_rows <= 3 and three_point_span and units <= 1 << 52
        return not trait.distinct and (max_rows <= 2 or stable_triple or zero_only
                                       or constant_input and exact_constant_variance(max_rows, units))
    if trait.function == "avg" and trait.state is not None and trait.state.kind == "integral_double_v1":
        if constant_input and max_rows <= 4:
            # Each present group member converts to the same binary64 x. For
            # three members the only sum is (2*x)+x. For four, 2*x and 4*x
            # are exact. Rounding 3*x can move the last addition by at most
            # half an ulp of 4*x. At a tie x has an even significand (an odd
            # one times three cannot be two modulo four), so 4*x wins. A
            # power-of-two x makes all these sums exact. NULL groups stay NULL.
            return True
        if constant_input and max_rows == 5 and units <= (1 << 54) // 5 + 2:
            # Scale the common integer x by its known power of two. The
            # only five-input sums are RN(4x+x) and RN(RN(3x)+2x).
            # They agree when 3x is exact. Otherwise, through 5|x| <=
            # 2^54 both sums differ from 5x by at most one. Dividing by
            # five rounds both to x (its ulp is 1/2 here). At the next
            # integer, 5|x|=2^54+1, the sums round to 2^54. The following
            # integer is even, so 3x is exact. The next odd integer fails.
            return True
        # Every proper subtree is a sum of at most n-1 non-NULL inputs.
        # If those sums are exact, the last addition in any reduction tree
        # rounds the same total once. Both plans divide by the same count.
        exact_children = (max_rows - 1) * units <= 1 << 53 and max_rows < 1 << 64
        return single_scan or max_rows <= 2 or zero_only or exact_children
    if finite_sum_bound is None:
        return False
    if trait.function == "avg" and trait.state is not None and trait.state.kind == "decimal" and max_rows < 1 << 64:
        accumulator = trait.state.sum_type
    elif trait.function == "sum" and trait.state is None:
        accumulator = trait.output_type
    else:
        return False
    # Finite sums cannot overflow in any visitation order. Decimal's special
    # values follow the same associative summary used by the row evaluator.
    target = decimal.parse_type(accumulator)
    if target is None:
        return False
    limit = 10**target.precision
    # At exactly the limit, a subtree reaching signed infinity used every
    # nonzero finite input. All remaining additions are zeros or absent.
    # An explicit opposite infinity would invalidate that reasoning.
    return finite_sum_bound < limit or (trait.function == "sum" and finite_inputs and finite_sum_bound == limit)


def _only_integral_average_produces_double(snapshot, nodes):
    """Only direct aliases may consume a Double produced by this aggregate."""
    node = nodes[snapshot.plan.root]
    while isinstance(node, Project):
        if any(col.expression.kind != "column" for col in node.columns):
            return False
        node = nodes[node.input]
    return isinstance(node, Aggregate) and any(t.function == "avg" for t in node.aggregates)


def _passive_storage_double(nodes, schemas):
    """This fragment can copy stored IEEE payloads but never interprets them."""
    if schemas is None:
        return False
    for node in nodes.values():
        if isinstance(node, Scan):
            if node.predicate is not None:
                return False
        elif isinstance(node, Project):
            if any(c.expression.kind != "column" and not (
                    c.expression.kind in {"void", "literal"} and c.expression.result_type != DOUBLE) for c in node.columns):
                return False
        elif isinstance(node, Aggregate):
            operands = (*node.keys, *(t.input for t in node.aggregates))
            if (any(schemas[node.input][k].type == DOUBLE for k in operands)
                    or any(t.output_type == DOUBLE for t in node.aggregates)):
                return False
        elif not isinstance(node, (EmptySource, Limit)):
            return False
    return True


def _scan_labels(before, after):
    """Propose self-join labels from surviving aliases, including copies of a shared subtree."""
    def scans(snapshot):
        groups = defaultdict(list)
        for node in snapshot.plan.nodes:
            if isinstance(node, Scan):
                groups[node.table].append(node)
        return groups

    left, right = scans(before), scans(after)
    labels = {}, {}
    for table, scans_left in left.items():
        scans_right = right[table]
        width = len(scans_left)
        if not 2 <= width <= len(scans_right) <= 64 or len(scans_right) % width:
            continue
        columns = [set(n.columns + n.predicate_columns) for n in scans_left]
        matches = [[i for i, fields in enumerate(columns) if fields.intersection(n.columns + n.predicate_columns)]
                   for n in scans_right[:width]]
        if all(len(m) == 1 for m in matches) and len({m[0] for m in matches}) == width:
            labels[0].update((n.id, i) for i, n in enumerate(scans_left))
            # The optimizer may inline further copies with entirely fresh IUs.
            # Try the first copy's permutation again. Every visit gets its own
            # occurrence number, and the complete signature must still match.
            labels[1].update((n.id, matches[i % width][0]) for i, n in enumerate(scans_right))
    return labels


def _match_scan_occurrences(signature):
    """Propose a bijection for reordered self-joins, then check both exact signatures."""
    class Symbol(int):
        pass

    keys, indices = [], {}
    scans = [defaultdict(list), defaultdict(list)]

    def record(side, key):
        if key not in indices:
            indices[key] = Symbol(len(keys))
            keys.append(key)
        if key[0] == "scan":
            scans[side][key[1]].append(indices[key])
        return indices[key]

    observations = []
    for side in (0, 1):
        factors, predicates, columns, errors, order, _ = signature(side, lambda key: record(side, key))
        observations.append([("factor", f) for f in factors] + [("predicate", p) for p in predicates]
                            + [("scalar error", e) for e in errors]
                            + [(("column", i), c) for i, c in enumerate(columns)]
                            + [(("order", i), k[0]) for i, k in enumerate(order or ())])
    if scans[0] != scans[1]:
        return False
    repeated = [group for group in scans[0].values() if len(group) > 1]
    # One pass over the interned DAG per distinguished occurrence. Decline
    # expensive searches before building the matrix of candidate pairings.
    if not repeated or len(keys) * sum(map(len, repeated)) > 250_000:
        return False

    # Each bit identifies a scan. Record dependencies in topological order
    # so coloring one occurrence only revisits expressions that depend on it.
    bits = {symbol: 1 << i for i, symbol in enumerate(s for group in repeated for s in group)}
    dependencies = [0] * len(keys)

    def colors(marked=None, neutral=None):
        values = [None] * len(keys) if neutral is None else neutral.copy()

        def substitute(part):
            if isinstance(part, Symbol):
                if neutral is None:
                    dependencies[i] |= dependencies[part]
                return values[part]
            if isinstance(part, tuple):
                return tuple(map(substitute, part))
            if isinstance(part, frozenset):
                return frozenset(map(substitute, part))
            return part

        bit = bits.get(marked, 0)
        for i, key in enumerate(keys):
            if neutral is not None and not dependencies[i] & bit:
                continue
            if key[0] == "scan":
                dependencies[i] = bits.get(i, 0)
                item = ("scan", key[1], i == marked, key[3])
            else:
                item = substitute(key)
                if key[0] == "call" and key[1].kind == "eq":
                    item = (*item[:2], tuple(sorted(item[2])))
                elif key[0] == "not distinct":
                    item = (item[0], *sorted(item[1:]))
            values[i] = hash(item)
        return values

    neutral = colors()
    rename = {}
    for group in repeated:
        profiles = [{}, {}]
        for symbol in group:
            marked = colors(symbol, neutral)
            for side, terms in enumerate(observations):
                profiles[side][symbol] = Counter((role, marked[t]) for role, t in terms if neutral[t] != marked[t])

        def score(left, right):
            common = left & right
            # Output positions and sort keys give stable identities even when
            # the optimizer chooses a different spanning tree of equalities.
            positions = sum(n for (role, _), n in common.items() if isinstance(role, tuple))
            return positions, sum(common.values())

        scores = ((score(l, r), a == b, a, b) for a, l in profiles[0].items() for b, r in profiles[1].items())
        used = set()
        for _, _, a, b in sorted(scores, reverse=True):
            if a not in used and b not in rename:
                rename[b] = a
                used.add(a)
    if all(a == b for a, b in rename.items()):
        return False

    # Hashes only choose a permutation. It cannot identify two independent
    # scan occurrences, and only structural equality can discharge the proof.
    exact = {}

    def intern(key):
        return exact.setdefault(key, len(exact))

    def renamed(key):
        if key[0] == "scan" and indices[key] in rename:
            key = keys[rename[indices[key]]]
        return intern(key)

    return signature(0, intern) == signature(1, renamed)


def _scalar_use(expr, columns, intern):
    """Keep operand order and conditional arms at a potentially failing call."""
    if expr.kind == "column":
        return columns[expr.column]
    return intern(("scalar use", replace(expr, args=()), tuple(_scalar_use(a, columns, intern) for a in expr.args)))


def _observes_scalar_site(plan, nodes, node, binding):
    """Every candidate row reaches this invocation when producing the complete result."""
    live = set(plan.output)
    parent = nodes[plan.root]
    while parent.id != node.id:
        if isinstance(parent, Sort) and parent.limit is None and parent.phase == "undefined":
            live.update(k.column for k in parent.order)
        elif isinstance(parent, Project) and not parent.logical_window and all(
                c.expression.kind == "column" and not c.error_on_null and not c.require_total
                and c.require_at_most_one is None for c in parent.columns):
            live = {c.expression.column for c in parent.columns if c.output in live}
        else:
            return False
        parent = nodes[parent.input]
    return (isinstance(node, Filter) or isinstance(node, Project) and not node.logical_window
            and any(c.output in live and c.expression == Expr("column", column=binding) for c in node.columns))


def _correlated_scalar_body(snapshot, nodes, subplan, sites, intern, bound, schemas):
    """Describe the complete deterministic result bag and bound its size for one argument tuple."""
    inside = _plan_descendants(nodes, subplan.root)
    if inside & sites:
        raise _OutsideAlgebra
    body_nodes = tuple(n for n in snapshot.plan.nodes if n.id in inside)
    if any(not isinstance(n, (OuterBind, Scan, EmptySource, Project, Filter, Join, Aggregate, UnionAll))
           or isinstance(n, Project) and n.logical_window
           or isinstance(n, Aggregate) and n.phase != "undefined" for n in body_nodes):
        raise _OutsideAlgebra
    plan = replace(snapshot.plan, nodes=body_nodes, subplans=(), root=subplan.root, output=(subplan.output.column,))
    body = replace(snapshot, plan=plan)
    if any(e.kind == "checked_concat" or e.kind.startswith("window_") for e in snapshot_expressions(body)):
        # Matching observable failures or choices on one call cannot justify
        # moving that call to a different set of outer rows.
        raise _OutsideAlgebra
    formal = {field: i for i, field in enumerate(subplan.dependencies)}
    # Isolate all row, equality and numeric facts from the calling relation.
    # In particular, a filter in the body places no condition on an outer row.
    result, singleton = _signature(body, intern, before_evaluation=True, fold_distinct=True, row_bound=bound, schemas=schemas,
                        preserve_scan_order=False, formal_bindings=formal)
    return intern(("scalar body", result, subplan.output.type)), singleton


def _signature(snapshot, intern, *, before_evaluation=False, fold_distinct=False, row_bound=decimal.INF,
               schemas=None, preserve_scan_order=True, scan_labels=None, bound_root=None, checked_columns=(), group_columns=(),
               group_limits=None, initial_group_limit=None, moment_inputs=None, record_moment_inputs=False, include_deviation=False,
               concat_inputs=None, record_concat_inputs=False, match_scalar_errors=False, fold_partition_joins=False,
               formal_bindings=None, padding_filters=(), joint_reductions=None):
    if snapshot.stage_graph is not None:
        raise _OutsideAlgebra
    if fold_partition_joins:
        snapshot, schemas = _share_full_scans(snapshot, schemas)
    instances = Counter()
    running_windows = set()
    nodes = snapshot.plan.node_map()
    checked_counts = {(n.input, c.require_at_most_one) for n in nodes.values() if isinstance(n, Project)
                      for c in n.columns if c.require_at_most_one is not None}
    singleton_counts = set()
    scalar_errors = set()
    bindings = defaultdict(list)
    virtual_sites = {c for s in snapshot.plan.subplans for c in s.consumers}
    scalar_bodies = {}
    formal_values = set()
    for subplan in snapshot.plan.subplans:
        if has_bound_body(subplan):
            if not before_evaluation or schemas is None or not isinstance(subplan, ScalarSubplan):
                raise _OutsideAlgebra
            scalar_bodies[subplan.binding] = _correlated_scalar_body(snapshot, nodes, subplan, virtual_sites, intern, row_bound, schemas)
        # A projected scalar can be shared across many outer rows. Its value
        # must be deterministic before replacing the binding with a product.
        consumers = (Filter,)
        if before_evaluation and (isinstance(subplan, ScalarSubplan) or (
                any(isinstance(nodes[c], Project) for c in subplan.consumers)
                and _closed_probe_input(subplan.root, nodes, virtual_sites)
                and (subplan.predicate is None or _total_probe_expression(subplan.predicate))
                and (not isinstance(subplan, InSubplan) or subplan.element is None or _total_probe_expression(subplan.element)))):
            consumers = (Project, Filter)
        if any(not isinstance(nodes[c], consumers) for c in subplan.consumers):
            raise _OutsideAlgebra
        for consumer in subplan.consumers:
            bindings[consumer].append(subplan)
    single_scan = before_evaluation and preserve_scan_order and not bindings and _single_scan_aggregate(nodes)
    if snapshot.semantic_mode is not None:
        if not before_evaluation or (any(c.type == DOUBLE for t in snapshot.tables for c in t.columns)
                                     and not _passive_storage_double(nodes, schemas)):
            raise _OutsideAlgebra
        single_scan = single_scan and _only_integral_average_produces_double(snapshot, nodes)
    literal_encoder = Encoder(smt.Script())
    literals = {}
    finite_bounds = {}
    finite_totals = {}
    absolute_decimals = set()
    finite_decimals = set()
    sum_bound_terms = {}
    union_layouts = {}
    catalog = snapshot.table_map()
    companion_bounds = {}
    owners = {}
    factor_bounds = {}
    factor_fields = {}
    factor_key_limits = {}
    field_domain_sizes = {}
    unique_keys = {}
    equalities = {}
    null_safe_equalities = {}
    comparisons = {}
    equality_types = {}
    deduplications = {}
    markers = {}
    count_presence = {}
    empty_count_tests = {}
    required_values = set()
    stored_text = {}
    byte_sources = {}
    measured_text = {}
    text_scan_factors = {}
    integral_magnitudes = {}
    stored_integer_intervals = {}
    integral_divisors = {}
    converted_constants = {}
    disjunctions = {}
    # A true predicate restricts this value to at most this many distinct
    # non-NULL keys. Keep the restriction on the predicate, not the column:
    # another use of the same column can see rows outside this filter.
    finite_key_domains = {}
    determining_fields = defaultdict(list)
    integer_images = {}
    null_conditions = {}
    integer_ranges = {}
    predicate_divisors = {}
    group_key_choices = {}

    def integer_choices(field, predicates):
        choices = group_key_choices.get(field)
        for predicate in disjunctions.keys() & predicates:
            arms = disjunctions[predicate]
            if len(arms) > 128:
                continue
            values = set()
            for arm in arms:
                if len(arm) != 1:
                    break
                interval = integer_ranges.get(next(iter(arm)))
                if interval is None or interval[0] != field or interval[2] != interval[1] + 1:
                    break
                values.add(interval[1])
            else:
                choices = values if choices is None else choices & values
        return choices

    def filtered_intervals(predicates):
        intervals = {}
        for predicate in integer_ranges.keys() & predicates:
            field, low, high = integer_ranges[predicate]
            if field in intervals:
                old_low, old_high = intervals[field]
                low, high = max(low, old_low), min(high, old_high)
            intervals[field] = low, high
        return intervals

    def filtered_text_bounds(predicates):
        limits = {null_conditions[p]: 0 for p in predicates if p in null_conditions}
        for size, (_, high) in filtered_intervals(predicates).items():
            if size in measured_text:
                field = measured_text[size]
                limits[field] = min(limits.get(field, 2**32 - 1), max(0, high - 1))
        for predicate in equalities.keys() & predicates:
            a, b = equalities[predicate]
            for field, literal in ((a, b), (b, a)):
                value = literals.get(literal)
                if value is not None and value.result_type in STRING_TYPES and equality_types.get(field) in STRING_TYPES:
                    size = len(value.value.encode("utf-8"))
                    limits[field] = min(limits.get(field, size), size)
        return limits

    def text_contexts(predicates):
        # A true disjunction guarantees one of its arms. Keep each arm's
        # constraints together when two different operands can be shortened.
        # Dropping a disjunction beyond the budget only weakens the bound.
        cases = [filtered_text_bounds(predicates)]
        for predicate in disjunctions.keys() & predicates:
            alternatives = disjunctions[predicate]
            if len(cases) * len(alternatives) > 8:
                continue
            bounds = [filtered_text_bounds(part) for part in alternatives]
            if all(bounds):
                cases = [{**common, **{k: min(common.get(k, v), v) for k, v in arm.items()}}
                         for common in cases for arm in bounds]
        return tuple(((), case) for case in cases)

    def key_domains(predicates):
        bounds = {}
        for predicate in predicates:
            if predicate in finite_key_domains:
                field, size = finite_key_domains[predicate]
                bounds[field] = min(bounds.get(field, size), size)
        for field, (low, high) in filtered_intervals(predicates).items():
            size = max(0, high - low)
            bounds[field] = min(bounds.get(field, size), size)
        return bounds

    def group_bound(maximum, keys, predicates):
        nonnull = key_domains(predicates)
        null_only = {null_conditions[p] for p in predicates if p in null_conditions}

        def cardinality(field):
            size = nonnull.get(field, maximum)
            if field in field_domain_sizes:
                # GROUP BY gives all NULLs a single additional group. A
                # SQL-TRUE finite filter already excludes that group.
                size = min(size, field_domain_sizes[field] + (field not in required_values and field not in nonnull))
            if field in null_only or field in literals:
                size = min(size, 1)
            for columns in determining_fields.get(field, ()):
                # The dependency covers NULL on its right side. A NULL in
                # any determinant exempts the row from the dependency.
                if all(c in nonnull for c in columns):
                    size = min(size, prod(nonnull[c] for c in columns))
            return size

        if not keys:
            return maximum
        count = 1
        for key in keys:
            size = cardinality(key)
            if key in integer_images:
                size = min(size, cardinality(integer_images[key]))
            count = min(maximum, count * size)
        return count

    # Each input reference binds its own row occurrence. Allow for explicit
    # fan-out while keeping visits linear in the stored graph, even if a
    # chain of shared producers would expand into an exponential tree.
    input_count = sum(len(plan_node_inputs(n)) for n in nodes.values())
    remaining_visits = max(128, 8 * max(len(nodes), 1 + input_count))

    def eligible_factor_rows(factor, domains):
        maximum = factor_bounds[factor]
        # SQL-TRUE finite domains exclude NULL. A complete unique key
        # identifies at most one row per tuple even with NULLS DISTINCT.
        for key in unique_keys.get(factor, ()):
            if key and all(k in domains for k in key):
                maximum = min(maximum, prod(domains[k] for k in key))
        for key, _, cap in factor_key_limits.get(factor, ()):
            if cap == 0:
                return 0
            if all(k in domains for k in key):
                maximum = min(maximum, cap * prod(domains[k] for k in key))
        return maximum

    def product_bound(rows):
        if not before_evaluation:
            return rows.max_rows
        maximum = _product_row_bound(rows, unique_keys, owners, equalities, factor_bounds)
        if len(rows.factors) == 1:
            factor, = rows.factors
            if unique_keys.get(factor) or factor_key_limits.get(factor):
                maximum = min(maximum, eligible_factor_rows(factor, key_domains(rows.predicates)))
        elif maximum > 1 and rows.predicates:
            # With no grouping fields fixed, the same fanout argument bounds
            # the entire join. Each selected row fixes the equality keys for
            # the next factor. Keep the independent unique-key bound too.
            maximum = min(maximum, joined_row_bound(rows))
        return maximum

    def checked_demand(rows, columns):
        maximum = product_bound(rows)
        factors = {text_scan_factors.get(rows.columns[name]) for name in columns}
        if len(factors) != 1:
            return maximum
        factor, = factors
        if factor not in rows.factors or any(f not in factor_bounds for f in rows.factors):
            return maximum
        # Fix any eligible source row carrying *all* arguments. Every copy
        # in the join has the same value and failure. To miss this value a
        # selector must fill its entire output with rows from other sources.
        # Shrink this scan occurrence only, including in a self join.
        eligible = eligible_factor_rows(factor, key_domains(rows.predicates))
        if len(rows.factors) > 1 and rows.predicates:
            eligible = min(eligible, joined_row_bound(rows, count_factor=factor))
        remaining = {**factor_bounds, factor: max(0, eligible - 1)}
        others = min(rows.max_rows, prod(remaining[f] for f in rows.factors))
        others = _product_row_bound(replace(rows, max_rows=others), unique_keys, owners, equalities, remaining)
        if others and len(rows.factors) > 1 and rows.predicates:
            copies = joined_row_bound(rows, fixed_factor=factor)
            others = min(others, remaining[factor] * copies)
        return min(maximum, others + 1)

    def unique_join_side(node, lookup, lookup_left):
        if schemas is None:
            return False
        if len(lookup.factors) != 1:
            return False
        factor, = lookup.factors
        matched, present = set(), set()
        for key in node.keys:
            lcol, rcol = schemas[node.left][key.left], schemas[node.right][key.right]
            if lcol.type != rcol.type or lcol.type not in _TRANSITIVE_TYPES:
                continue
            column = lcol if lookup_left else rcol
            value = lookup.columns[column.name]
            matched.add(value)
            if not key.equal_nulls or not column.nullable:
                present.add(value)
        # A nullable UNIQUE key permitting repeated NULLs is sufficient only
        # when each of its components is present on every successful match.
        return any(set(key) <= (present if nulls_distinct else matched)
                   for key, nulls_distinct in unique_keys.get(factor, {}).items())

    def joined_row_bound(source, keys=(), *, fixed_factor=None, count_factor=None, nonnull=(), group_constants=None):
        """Bound joined tuples, or participating rows of one factor, with given fields or a row fixed."""
        if len(source.factors) > 64:
            return source.max_rows
        # A true ordinary equality fixes both operands to the same present
        # value. NULL in a GROUP BY key is fixed too, but cannot activate a
        # NULLS DISTINCT unique key without separate evidence of presence.
        links = defaultdict(set)
        domains = key_domains(source.predicates)
        present = required_values.union(domains, nonnull)
        seeds = set(keys) | {k for k, count in domains.items() if count <= 1}
        for predicate in source.predicates:
            ordinary = predicate in equalities
            pair = equalities.get(predicate) if ordinary else null_safe_equalities.get(predicate)
            if pair is None:
                continue
            a, b = pair
            if a in equality_types and equality_types[a] == equality_types.get(b):
                links[a].add(b)
                links[b].add(a)
                if ordinary:
                    present.update((a, b))
                if a in literals or b in literals:
                    seeds.update((a, b))

        fixed = set()
        # A dependency applies only when all determinant columns are present.
        # Index its inputs so a newly fixed field can finish a composite key,
        # including a key reached through another dependency or join equality.
        dependents = defaultdict(list)
        for field, alternatives in determining_fields.items():
            for columns in alternatives:
                if all(c in present for c in columns):
                    for column in columns:
                        dependents[column].append((columns, field))

        def fix(fields):
            pending = list(fields)
            while pending:
                field = pending.pop()
                if field not in fixed:
                    fixed.add(field)
                    pending.extend(links.get(field, ()))
                    for columns, result in dependents.get(field, ()):
                        if all(c in fixed for c in columns):
                            pending.append(result)

        def possibilities(factor):
            maximum = factor_bounds.get(factor, source.max_rows)
            for columns, nulls_distinct, cap in factor_key_limits.get(factor, ()):
                if cap == 0:
                    return 0
                if nulls_distinct and not columns <= present:
                    continue
                count = cap
                for column in columns - fixed:
                    # Filter domains exclude NULL. A catalog integer range
                    # also permits one NULL when its column is optional.
                    choices = domains.get(column)
                    if column in field_domain_sizes:
                        size = field_domain_sizes[column] + (column not in present)
                        choices = size if choices is None else min(choices, size)
                    if choices is None:
                        break
                    count *= choices
                else:
                    maximum = min(maximum, count)
            return maximum

        fix(seeds)
        remaining = set(source.factors)
        if fixed_factor is not None:
            remaining.remove(fixed_factor)
            fix(factor_fields.get(fixed_factor, ()))
        bound = 1
        maximum = source.max_rows
        while remaining:
            cap, factor = min((possibilities(f), f) for f in remaining)
            if group_constants is not None and cap > 1:
                # Choosing one of several rows fixes its fields only for
                # that particular tuple. Stop collecting group-wide facts.
                group_constants.update(fixed)
                group_constants = None
            if count_factor is not None:
                # Each eligible row of this scan must match at least one
                # prefix tuple. Once selected, later joins can only remove
                # or repeat it. Count the scan rows before multiplying by
                # any remaining fanouts, including unrelated dimensions.
                maximum = min(maximum, bound * possibilities(count_factor))
                if factor == count_factor:
                    return maximum
            # For each chosen tuple of preceding rows, at most cap rows
            # have the now-fixed key. Choosing one fixes all of its fields.
            bound *= cap
            remaining.remove(factor)
            fix(factor_fields.get(factor, ()))
        if group_constants is not None:
            group_constants.update(fixed)
        return min(source.max_rows, bound)

    def finite_bound(source, node_id, name):
        if schemas is None:
            return None
        kind = decimal.parse_type(schemas[node_id][name].type)
        if kind is None:
            return None
        return finite_bounds.get(source.columns[name], 10**kind.precision - 1)

    def rejected_variance_group(group, source, intervals, count, group_constants):
        ranges = {}
        for trait in group.aggregates:
            if (not trait.state or trait.state.kind != "binary64_variance_v1"
                    or trait.state.source_type not in INTEGER_TYPES):
                continue
            field = source.columns[trait.input]
            low, end = integer_bounds(trait.state.source_type)
            lo, hi = stored_integer_intervals.get(field, (low, end - 1))
            start, stop = intervals.get(field, (low, end))
            ranges[trait.input] = max(lo, start), min(hi, stop - 1)
        constants = {name for name in ranges if source.columns[name] in group_constants}
        return bool(ranges) and coefficient_filter_rejects(snapshot.plan, nodes, group, ranges, count, constants)

    def one_sided_sum(value, predicates, keys):
        # A group constant has just one sign. Abs also permits NaN, which
        # absorbs every addition. Once all other terms have the same sign,
        # overflow can only saturate in that direction, in any merge tree.
        if value in keys or value in literals or value in absolute_decimals:
            return True
        for predicate in predicates:
            if predicate not in comparisons:
                continue
            op, (left, right) = comparisons[predicate]
            if op.null_safe or value not in (left, right):
                continue
            other = literals.get(right if left == value else left)
            if other is None or not isinstance(other.value, decimal.Literal) or other.value.kind != decimal.FINITE:
                continue
            lower = op.kind in {"gt", "gte"} if left == value else op.kind in {"lt", "lte"}
            upper = op.kind in {"lt", "lte"} if left == value else op.kind in {"gt", "gte"}
            if op.kind == "eq" or (lower and other.value.scaled >= 0) or (upper and other.value.scaled <= 0):
                return True
        return False

    def finite_sum_bound(source, node_id, name):
        bound = finite_bound(source, node_id, name)
        if bound is None:
            return None

        @cache
        def total(value, magnitude):
            upper = source.max_rows * magnitude
            for factor in source.factors:
                amount = finite_totals.get((factor, value))
                if amount is not None:
                    # In a product each occurrence can repeat at most once
                    # per tuple of rows from the other factors.
                    copies = prod(factor_bounds.get(f, decimal.INF) for f in source.factors if f != factor)
                    if before_evaluation and copies > 1 and len(source.factors) > 1 and source.predicates:
                        # Fix the contributing row. Joins to unique keys
                        # still supply at most one copy through each lookup.
                        copies = min(copies, joined_row_bound(source, fixed_factor=factor))
                    upper = min(upper, amount * copies)
            if value in sum_bound_terms:
                upper = min(upper, sum(total(v, finite_bounds[v]) for v in sum_bound_terms[value]))
            return upper

        return total(source.columns[name], bound)

    def call(expr, args, input_schema=None):
        if expr.kind == "not" and args[0] in empty_count_tests:
            return empty_count_tests[args[0]]
        if count_presence and expr.kind in {"eq", "gt", "lt"} and not expr.null_safe:
            value, zero = args if args[0] in count_presence else args[::-1]
            literal = literals.get(zero)
            if value in count_presence and literal and literal.result_type in INTEGER_TYPES and literal.value == 0:
                present = count_presence[value]
                if expr.kind == "eq":
                    empty = call(Expr("not"), (present,))
                    empty_count_tests[empty] = present
                    return empty
                if expr.kind == ("gt" if value == args[0] else "lt"):
                    return present
        if before_evaluation and expr.kind in {"eq", "lt", "lte", "gt", "gte"} and not expr.null_safe:
            left, right = args
            if left in literals and right not in literals:
                reverse = {"eq": "eq", "lt": "gt", "lte": "gte", "gt": "lt", "gte": "lte"}
                if literals[left].result_type in INTEGER_TYPES and equality_types.get(right) in INTEGER_TYPES:
                    expr, args = replace(expr, kind=reverse[expr.kind]), (right, left)
            field, literal = args
            key_type = equality_types.get(field)
            value = literals.get(literal)
            if (field not in literals and key_type in INTEGER_TYPES and value is not None
                    and value.result_type in INTEGER_TYPES and value.result_type != key_type):
                low, end = integer_bounds(key_type)
                if low <= value.value < end:
                    # Ordinary integer comparisons use mathematical values.
                    # A physical key range may carry the literal at key width.
                    args = field, call(replace(value, result_type=key_type), ())
                elif field in required_values:
                    # A nullable key can still return UNKNOWN in a scalar
                    # observation. Fold only when it is known present.
                    matches = expr.kind in {"lt", "lte"} if value.value >= end else expr.kind in {"gt", "gte"}
                    return call(_TRUE if matches else _FALSE, ())
        if expr.kind == "eq":
            args = tuple(sorted(args))
        key = intern(("call", replace(expr, args=()), args))
        if expr.kind in {"add", "sub", "mul"} and expr.result_type in INTEGER_TYPES:
            left, right = (integral_divisors.get(a, 1) for a in args)
            # Wrapping to the result width preserves these factors of two.
            divisor = min(left * right, 1 << 64) if expr.kind == "mul" else min(left, right)
            if divisor > 1:
                integral_divisors[key] = divisor
        if expr.kind in {"add", "sub"} and expr.result_type in INTEGER_TYPES:
            for source, constant in (args, args[::-1]):
                if constant in literals and literals[constant].result_type in INTEGER_TYPES:
                    # Including overflow and NULL, a deterministic image of one
                    # column cannot contain more distinct values than its input.
                    integer_images[key] = integer_images.get(source, source)
        if expr.kind == "utf8_bytes":
            byte_sources[key] = args[0]
        if expr.kind == "text_call" and expr.fingerprint == "Size":
            field = byte_sources.get(args[0], args[0])
            measured_text[key] = field
            if field in stored_text:
                integral_magnitudes[key] = stored_text[field]
        if expr.kind in {"eq", "lt", "lte", "gt", "gte"}:
            comparisons[key] = (expr, args)
            if all(equality_types.get(a) in INTEGER_TYPES and (a in required_values or a in literals) for a in args):
                required_values.add(key)
            if before_evaluation and expr.kind != "eq":
                for field, literal, reverse in ((*args, False), (*args[::-1], True)):
                    if (field not in literals and equality_types.get(field) in INTEGER_TYPES
                            and literal in literals and literals[literal].result_type in INTEGER_TYPES):
                        low, high = integer_bounds(equality_types[field])
                        cutoff = literals[literal].value
                        lower = (expr.kind in {"gt", "gte"}) != reverse
                        if lower:
                            low = max(low, cutoff + (expr.kind in {"gt", "lt"}))
                        else:
                            high = min(high, cutoff + (expr.kind in {"gte", "lte"}))
                        integer_ranges[key] = field, low, high
        if expr.result_type in _TRANSITIVE_TYPES:
            equality_types[key] = expr.result_type
        kind = decimal.parse_type(expr.result_type) if expr.result_type is not None else None
        if kind is not None:
            if expr.kind == "decimal_abs":
                absolute_decimals.add(key)
            elif expr.kind == "literal":
                finite_bounds[key] = abs(expr.value.scaled) if expr.value.kind == decimal.FINITE else 0
                if expr.value.kind == decimal.FINITE:
                    finite_decimals.add(key)
            elif expr.kind == "null":
                finite_bounds[key] = 0
                finite_decimals.add(key)
            elif expr.kind in {"add", "sub"} and all(a in finite_bounds for a in args):
                sum_bound_terms[key] = args
                finite_bounds[key] = decimal_additive_finite_abs_bound(
                    finite_bounds[args[0]], finite_bounds[args[1]], expr.result_type)
            elif expr.kind in {"mul", "div"}:
                right = expr.args[1]
                right_type = input_schema[right.column].type if input_schema is not None and right.kind == "column" else right.result_type
                bound = decimal_integral_arithmetic_finite_abs_bound(
                    expr.kind, finite_bounds.get(args[0]), right_type, expr.result_type)
                if bound is not None:
                    finite_bounds[key] = bound
                    if expr.kind == "div":
                        sum_bound_terms[key] = (args[0],)
            elif expr.kind in {"if", "if_present"}:
                present = args[0] if expr.kind == "if_present" and expr.args[1] == Expr("bound", depth=0) else args[1]
                if present in finite_bounds and args[2] in finite_bounds:
                    finite_bounds[key] = max(finite_bounds[present], finite_bounds[args[2]])
                    # Selecting a finite value or zero cannot increase the
                    # sum of absolute contributions from that value.
                    if finite_bounds[args[2]] == 0:
                        sum_bound_terms[key] = (present,)
                    elif finite_bounds[present] == 0:
                        sum_bound_terms[key] = (args[2],)
        if expr.kind == "literal":
            literals[key] = expr
            if expr.result_type in INTEGER_TYPES:
                integral_magnitudes[key] = abs(expr.value)
                integral_divisors[key] = _integer_divisor(expr.value)
                converted_constants[key] = rounded_integer(expr.value)
        elif expr.kind == "eq" and expr.null_safe:
            null_safe_equalities[key] = args
        elif expr.kind == "eq":
            equalities[key] = args
            if before_evaluation:
                for field, literal in (args, args[::-1]):
                    if literal not in literals:
                        continue
                    kind = equality_types.get(field)
                    literal_type = literals[literal].result_type
                    if (kind in INTEGER_TYPES and literal_type in INTEGER_TYPES
                            or kind in _TRANSITIVE_TYPES and literal_type == kind):
                        finite_key_domains[key] = (field, 1)
                        if kind in INTEGER_TYPES and field not in literals:
                            value = literals[literal].value
                            integer_ranges[key] = field, value, value + 1
                            predicate_divisors[key] = field, _integer_divisor(value)
        return key

    def byte_bound(expr, columns, bindings, limits):
        if expr.kind == "bound" and expr.depth < len(bindings):
            return bindings[expr.depth]
        if expr.kind == "column":
            field = columns[expr.column]
            return min(stored_text.get(field, 2**32 - 1), limits.get(field, 2**32 - 1))
        if expr.kind == "literal" and expr.result_type in STRING_TYPES:
            return len(expr.value.encode("utf-8"))
        if expr.result_type in STRING_TYPES:
            if expr.kind == "null":
                return 0
            if expr.kind == "utf8_bytes":
                return byte_bound(expr.args[0], columns, bindings, limits)
            if expr.kind == "text_call" and expr.fingerprint == "Substring":
                source, _, count = expr.args
                bound = byte_bound(source, columns, bindings, limits)
                return min(bound, count.value) if count.kind == "literal" else bound
            if expr.kind == "if":
                return max(byte_bound(a, columns, bindings, limits) for a in expr.args[1:])
            if expr.kind == "if_present":
                optional, present, missing = expr.args
                known = (byte_bound(optional, columns, bindings, limits), *bindings)
                return max(byte_bound(present, columns, known, limits), byte_bound(missing, columns, bindings, limits))
            if expr.kind == "text_call" and expr.fingerprint == "Concat":
                # Each child is checked independently by scalar(). A successful
                # result also obeys the native ui32 string representation.
                return min(2**32 - 1, sum(byte_bound(a, columns, bindings, limits) for a in expr.args))
        return 2**32 - 1

    unfiltered_text = (((), {}),)

    def scalar(expr, columns, project_window=None, input_schema=None, contexts=unfiltered_text):
        if project_window is not None and expr.kind in {"window_rank", "window_sum", "window_avg"}:
            return project_window(expr)
        if expr.kind == "column":
            return columns[expr.column]
        pure_text = expr.kind == "text_call" and expr.fingerprint in {
            "StartsWith", "EndsWith", "StringContains", "Substring", "Size", "Like", "ValidateUtf8", "ParseDate", "ParseTimestamp"}
        if expr.kind == "text_call" and expr.fingerprint == "Unicode.ToUpper":
            # A stored string is at most 2**31-1 bytes. Uppercasing a valid
            # Utf8 input can at most double its byte length.
            arg, = expr.args
            pure_text = not before_evaluation or all(byte_bound(arg, columns, env, limits) <= MAX_STORED_TEXT_BYTES
                                                     for env, limits in contexts)
        if expr.kind == "text_call" and expr.fingerprint == "Concat":
            # Before evaluation, every admitted result must fit the native ui32 length.
            pure_text = not before_evaluation or all(sum(byte_bound(a, columns, env, limits) for a in expr.args) <= 2**32 - 1
                                                     for env, limits in contexts)
        # Validated opaque calls use one deterministic function per typed
        # fingerprint. The call signature retains all operands and their scope.
        if expr.kind not in _PURE and not pure_text and expr.kind != "opaque":
            raise _OutsideAlgebra
        if expr.kind == "if_present":
            optional, present, missing = expr.args
            known = tuple(((byte_bound(optional, columns, env, limits), *env), limits) for env, limits in contexts)
            args = (scalar(optional, columns, project_window, input_schema, contexts),
                    scalar(present, columns, project_window, input_schema, known),
                    scalar(missing, columns, project_window, input_schema, contexts))
        else:
            args = tuple(scalar(arg, columns, project_window, input_schema, contexts) for arg in expr.args)
        if expr.kind == "exists" and args[0] in markers:
            return markers[args[0]]
        if (expr.kind == "if_present" and args[0] in markers
                and expr.args[1] == Expr("bound", depth=0) and expr.args[2] == _FALSE):
            return markers[args[0]]
        if expr.kind == "if_present" and args[0] in required_values and expr.args[1] == Expr("bound", depth=0):
            return args[0]
        if expr.kind == "exists" and args[0] in required_values:
            return call(_TRUE, ())
        if (expr.kind in {"add", "sub", "mul", "div", "widen_integral", "cast_integral", "cast_decimal"}
                and (expr.result_type in INTEGER_TYPES or expr.result_type in DATE_TIME_BOUNDS
                     or (expr.result_type is not None and decimal.is_type(expr.result_type)))
                and all(a in literals for a in args)):
            value = literal_encoder.evaluate(replace(expr, args=tuple(literals[a] for a in args)), {})
            if value.is_null == smt.FALSE and value.value.operation == "int":
                literal = value.value.atom
                kind = decimal.parse_type(expr.result_type)
                if kind is not None:
                    if abs(literal) >= 10**kind.precision:
                        return call(expr, args)
                    literal = decimal.Literal(decimal.FINITE, literal)
                return call(Expr("literal", value=literal, result_type=expr.result_type, nullable=False), ())
        if expr.kind == "if" and literals.get(args[0]) == _TRUE:
            return args[1]
        return call(expr, args, input_schema)

    def conjuncts(expr, columns, positive=True):
        # A filter observes SQL TRUE. In negative positions it needs SQL FALSE,
        # which still excludes UNKNOWN. A Boolean default can be elided only
        # when that default would fail the observation at this position.
        if expr.kind == "not":
            return conjuncts(expr.args[0], columns, not positive)
        # A checked cast preserves membership in a list of integers within
        # its target range at positive filter polarity. Missing and
        # out-of-range operands both fail the guarded predicate.
        if positive and expr.kind == "if" and expr.args[0].kind == "exists" and expr.args[2] == _FALSE:
            original, = expr.args[0].args
            guarded = expr.args[1]
            if guarded.kind == "if_present" and guarded.args[2] == _FALSE:
                optional, test, _ = guarded.args
                if (test.kind == "in" and test.args[0] == Expr("bound", depth=0)
                        and all(x.kind == "literal" for x in test.args[1:])
                        and (optional == original or (
                            optional.kind == "cast_integral" and optional.args == (original,)
                            and all(x.result_type == optional.result_type for x in test.args[1:])))):
                    expr = replace(test, args=(original, *test.args[1:]))
        if expr.kind == "in":
            lookup, *items = expr.args
            folded = [literals.get(scalar(item, columns)) for item in items]
            if all(x is not None and x.result_type in INTEGER_TYPES | {"String", "Utf8"} for x in folded):
                expr = Expr("or", args=tuple(Expr("eq", args=(lookup, item)) for item in folded))
        if expr.kind in {"and", "or"}:
            # Factor common terms after collecting all branches of the same
            # connective, independently of the parser's binary grouping.
            operands = _disjuncts(expr) if expr.kind == "or" else _conjuncts(expr)
            parts = [conjuncts(arg, columns, positive) for arg in operands]
            if (expr.kind == "and") == positive:
                return frozenset().union(*parts)
            alternatives = set()
            for part in parts:
                if not part:
                    return frozenset()
                nested = disjunctions.get(next(iter(part))) if len(part) == 1 else None
                alternatives.update(nested if nested is not None else (part,))
            if not alternatives:
                return frozenset((call(_FALSE, ()),))
            common = frozenset.intersection(*alternatives)
            terms = frozenset(part - common for part in alternatives)
            if frozenset() in terms:
                return common
            terms = frozenset(nested for part in terms for nested in (
                disjunctions.get(next(iter(part)), (part,)) if len(part) == 1 else (part,)
            ))
            union = intern(("any condition", terms))
            disjunctions[union] = terms
            if before_evaluation and all(len(part) == 1 for part in terms):
                choices = [finite_key_domains[p] for part in terms for p in part if p in finite_key_domains]
                if len(choices) == len(terms) and len({field for field, _ in choices}) == 1:
                    finite_key_domains[union] = (choices[0][0], sum(size for _, size in choices))
                intervals = [integer_ranges[p] for part in terms for p in part if p in integer_ranges]
                if len(intervals) == len(terms) and len({field for field, _, _ in intervals}) == 1:
                    integer_ranges[union] = (intervals[0][0], min(low for _, low, _ in intervals),
                                             max(high for _, _, high in intervals))
                    divisor = min(predicate_divisors.get(p, (None, 1))[1] for part in terms for p in part)
                    if divisor > 1:
                        predicate_divisors[union] = intervals[0][0], divisor
            return common | {union}
        if expr.kind == "if_present":
            optional, present, missing = expr.args
            if (present == Expr("bound", depth=0) and missing.kind == "literal"
                    and missing.result_type == "Bool" and missing.value is not positive):
                return conjuncts(optional, columns, positive)
        if expr.kind == "literal" and expr.result_type == "Bool" and expr.value is positive:
            return frozenset()
        value = scalar(expr, columns)
        if positive and value in markers:
            return frozenset((markers[value],))
        if positive and literals.get(value) == _TRUE:
            return frozenset()
        predicate = value if positive else call(Expr("not"), (value,))
        if before_evaluation:
            if expr.kind == "column":
                # WHERE b and WHERE NOT b each select one present Boolean.
                finite_key_domains.setdefault(predicate, (value, 1))
            elif expr.kind == "exists" and not positive:
                # GROUP BY includes one NULL group. Nullable UNIQUE keys
                # can admit many NULL rows, so keep this out of key_domains.
                null_conditions[predicate] = scalar(expr.args[0], columns)
        return frozenset((predicate,))

    def normalize_equalities(rows):
        # SQL-TRUE equalities connect present values of one transitive type.
        # A spanning tree imposes the same values and excludes the same NULLs.
        # A disjunction is already true if a complete arm is required by
        # the surrounding conjunction, even when other arms admit NULL.
        implied = {p for p in rows.predicates & disjunctions.keys()
                   if any(arm <= rows.predicates for arm in disjunctions[p])}
        if implied:
            rows = replace(rows, predicates=rows.predicates - implied)
        components = {}
        ordinary = set()

        def leader(x):
            while components.get(x, x) != x:
                components[x] = components[components[x]]
                x = components[x]
            return x

        for p in rows.predicates:
            if p not in equalities:
                continue
            a, b = equalities[p]
            if a not in equality_types or equality_types[a] != equality_types.get(b):
                continue
            ordinary.add(p)
            components.setdefault(a, a)
            components.setdefault(b, b)
            x, y = sorted((leader(a), leader(b)))
            components[y] = x
        if not ordinary:
            return rows
        groups = defaultdict(list)
        for x in components:
            groups[leader(x)].append(x)
        terms = set()
        fixed_integers = {}
        for root, group in groups.items():
            # Keep restrictions on each component of a composite key visible
            # when several columns equal the same literal.
            root = min((x for x in group if x in literals), default=root)
            terms.update(call(Expr("eq"), (root, x)) for x in group if x != root or len(group) == 1)
            if before_evaluation and root in literals and literals[root].result_type in INTEGER_TYPES:
                fixed_integers.update((x, literals[root].value) for x in group)
        if before_evaluation:
            # A SQL-TRUE equality makes every member present and equal.
            # RBO can push one interval into several scans. Retain the
            # same range on each member for both equality and row bounds.
            ranges = set()
            for predicate in rows.predicates & comparisons.keys():
                op, args = comparisons[predicate]
                if op.kind not in {"lt", "lte", "gt", "gte"}:
                    continue
                if predicate in integer_ranges:
                    field, low, high = integer_ranges[predicate]
                    if field in fixed_integers and low <= fixed_integers[field] < high:
                        ordinary.add(predicate)
                        continue
                field, literal = args
                if (field in components and equality_types[field] in INTEGER_TYPES
                        and literal in literals and literals[literal].result_type in INTEGER_TYPES):
                    ranges.add((leader(field), replace(op, args=()), literal))
            # Keep all original predicates when a large equality class
            # would expand a compact set of filters quadratically.
            if sum(len(groups[root]) for root, _, _ in ranges) <= 256:
                for root, op, literal in ranges:
                    terms.update(call(op, (field, literal)) for field in groups[root] if field not in literals)
        return replace(rows, predicates=(rows.predicates - ordinary) | terms)

    def separate_field_predicates(domain, fields):
        factors, predicates = domain
        movable = {}
        for p in predicates:
            if p in comparisons:
                op, args = comparisons[p]
                if all(a in fields or a in literals for a in args) and any(a in fields for a in args):
                    movable[p] = (op, args)
        return (factors, predicates.difference(movable)), movable.values()

    def projected_predicates(predicates, aliases):
        return frozenset(call(op, tuple(a if a in literals else aliases[a] for a in args))
                         for op, args in predicates)

    def exists(inner, matches):
        rows = normalize_equalities(replace(inner, predicates=inner.predicates | matches))
        factors, predicates = rows.bag()
        return intern(("exists rows", factors, predicates))

    def marked_left_join(node, left, right):
        # A left join against DISTINCT on exactly its join keys emits one row
        # per left row. A projected TRUE from the right becomes NULL on misses.
        if schemas is None or node.kind != "left" or node.predicate != _TRUE or len(right.factors) != 1:
            return None
        info = deduplications.get(next(iter(right.factors)))
        if info is None or not node.keys or any(k.equal_nulls for k in node.keys):
            return None
        source, grouped = info
        links = {}
        for k in node.keys:
            left_type = schemas[node.left][k.left].type
            right_type = schemas[node.right][k.right].type
            key = right.columns[k.right]
            if left_type != right_type or left_type not in INTEGER_TYPES | STRING_TYPES or key not in grouped:
                return None
            # Repeated aliases of one group key can duplicate an equality.
            # A second, different probe value would add a real restriction.
            probe = left.columns[k.left]
            if key in links and links[key] != probe:
                return None
            links[key] = probe
        if links.keys() != grouped.keys() or any(v not in grouped and literals.get(v) != _TRUE for v in right.columns.values()):
            return None
        matches = frozenset(call(Expr("eq"), (key, grouped[g])) for g, key in links.items())
        # A filter on the distinct keys also constrains the existence probe.
        # Translate it back to the original row's fields before binding them.
        (_, residual), moved = separate_field_predicates(right.bag(), grouped)
        if residual:
            return None
        hit = exists(source, matches | projected_predicates(moved, grouped))
        marker = intern(("optional true", hit))
        markers[marker] = hit
        projected = {k: intern(("matched field", hit, links[v])) if v in grouped else marker
                     for k, v in right.columns.items()}
        return replace(left, columns=left.columns | projected)

    def bind_subplans(node, source):
        if node.id not in bindings:
            return source, source.columns
        columns = dict(source.columns)
        for sub in bindings.get(node.id, ()):
            if sub.binding in scalar_bodies:
                args = tuple(source.columns[k] for k in sub.dependencies)
                body, singleton = scalar_bodies[sub.binding]
                if not singleton:
                    if (not match_scalar_errors or len(snapshot.plan.subplans) != 1
                            or not _closed_probe_input(node.input, nodes, bindings)
                            or not _observes_scalar_site(snapshot.plan, nodes, node, sub.binding)):
                        raise _OutsideAlgebra
                    # A second matching row fails iff an actual consumer asks
                    # for this tuple. Preserve that input bag as well as the
                    # formal body and captures before comparing successful values.
                    scalar_errors.add(intern(("correlated scalar error", source.bag(), body, args)))
                columns[sub.binding] = intern(("correlated scalar", body, args))
                continue
            inner = visit(sub.root)
            factors, predicates = inner.bag()
            if source.factors & factors:
                raise _OutsideAlgebra
            if isinstance(sub, ScalarSubplan):
                value = inner.columns[sub.output.column]
                if not inner.exactly_one:
                    if not before_evaluation or not (sub.output.type == "Bool" or is_ordered_type(sub.output.type)):
                        raise _OutsideAlgebra
                    if product_bound(inner) > 1:
                        if (not match_scalar_errors or not isinstance(node, Filter) or len(bindings[node.id]) != 1
                                or not _closed_probe_input(sub.root, nodes, bindings)
                                or not _closed_probe_input(node.input, nodes, bindings)):
                            raise _OutsideAlgebra
                        # The local error is visible iff the closed body has
                        # multiple rows and the consumer input has any row.
                        # Errors inherited by an enclosing uncorrelated IN or
                        # EXISTS propagate even when its own input is empty.
                        # On success, the value is NULL or the sole row's field.
                        columns[sub.binding] = intern(("closed scalar", sub.output.type, inner.bag(), value))
                        # Keep the actual conditional arms and conjunct order
                        # at this call. Successful bag normalization can move
                        # predicates without preserving lazy field demand.
                        use = _scalar_use(node.predicate, columns, intern)
                        scalar_errors.add(intern(("scalar error", inner.bag(), source.bag(), use)))
                        continue
                    # A zero-or-one scalar returns NULL on empty input, just
                    # like a keyless MIN on the sole value, including NULL.
                    group = intern(("group", inner.bag(), frozenset()))
                    # The keyless MIN supplies exactly one value, including
                    # NULL for an empty input. It cannot multiply outer rows.
                    factor_bounds[group] = 1
                    spec = AggregateTrait("", "min", "", sub.output.type, True, False, False)
                    value = intern(("aggregate", group, spec, value))
                    factors, predicates = frozenset((group,)), frozenset()
                source = replace(source, factors=source.factors | factors, predicates=source.predicates | predicates)
                columns[sub.binding] = value
            elif isinstance(sub, ExistsSubplan):
                dependencies = {k: columns[k] for k in sub.dependencies}
                matches = conjuncts(sub.predicate, dependencies | inner.columns) if sub.predicate else frozenset()
                columns[sub.binding] = exists(inner, matches)
            else:
                assert isinstance(sub, InSubplan)
                # Only a positive Filter conjunct can identify SQL UNKNOWN with FALSE.
                # Preserve all three outcomes wherever membership itself is observed.
                if decimal.is_type(sub.lookup.type) or sub.lookup.type == DOUBLE:
                    raise _OutsideAlgebra
                deps = {k: columns[k] for k in sub.dependencies}
                scope = deps | inner.columns
                matches = conjuncts(sub.predicate, scope) if sub.predicate else frozenset()
                element = scalar(sub.element, scope) if sub.element is not None else inner.columns[sub.output.column]
                if sub.nullable and (sub.lookup.nullable or sub.output.nullable):
                    direct = Expr("column", column=sub.binding)
                    if not isinstance(node, Filter) or any(
                            c != direct and sub.binding in expression_columns(c) for c in _conjuncts(node.predicate)):
                        columns[sub.binding] = intern(("nullable SQL membership", inner.bag(), matches, columns[sub.lookup.column],
                                                      element))
                        continue
                key = call(Expr("eq"), (columns[sub.lookup.column], element))
                columns[sub.binding] = exists(inner, matches | {key})
        return source, columns

    # Compile column copies once. An unordered Map on a known bag also
    # forwards its fields. Only the names are reusable: a repeated visit of
    # the underlying relation must still bind fresh row occurrences.
    alias_chains = {}
    bag_sources = set()
    for node in snapshot.plan.nodes:
        if (isinstance(node, (EmptySource, Scan, Join, Aggregate))
                or isinstance(node, UnionAll) and not node.ordered
                or isinstance(node, (Project, Filter)) and node.input in bag_sources):
            bag_sources.add(node.id)
        if (not isinstance(node, Project) or (not node.ordered and node.input not in bag_sources)
                or node.logical_window or node.id in bindings
                or any(c.expression.kind != "column" or c.error_on_null or c.require_total
                       or c.require_at_most_one is not None for c in node.columns)):
            continue
        source = node.input
        names = {c.output: c.expression.column for c in node.columns}
        if source in alias_chains:
            source, previous = alias_chains[source]
            names = {name: previous[k] for name, k in names.items()}
        alias_chains[node.id] = (source, names)

    def visit(node_id, *, matched_only=False):
        nonlocal remaining_visits
        if node_id in alias_chains:
            source, names = alias_chains[node_id]
            # A non-topological snapshot can leave another alias at the end of
            # the chain. Charge the ordinary visit in that case.
            if source not in alias_chains:
                rows = visit(source)
                return replace(rows, columns={name: rows.columns[k] for name, k in names.items()})
        remaining_visits -= 1
        if remaining_visits < 0:
            raise _OutsideAlgebra
        node = nodes[node_id]
        if matched_only:
            # Only this use discards every unmatched row. Keep the original
            # join for other consumers and the complete filter for matches.
            node = replace(node, kind="inner")
        partition_join = False
        if (fold_partition_joins and isinstance(node, Join) and node.predicate == _TRUE
                and (node.kind == "inner" or node.kind == "cross" and not node.keys)):
            window = (_partition_window_join(node, nodes[node.right], node.left, alias_chains, schemas)
                      or _partition_window_join(node, nodes[node.left], node.right, alias_chains, schemas))
            if window is not None:
                # The ordinary window proof below checks finite sums, count
                # capacity and the complete input bag at the current bound.
                node = window
                partition_join = True
        if isinstance(node, Scan) and node.pushed_limit is None:
            label = scan_labels.get(node.id) if scan_labels else None
            occurrence = node.table, label
            number = label, instances[occurrence]
            instances[occurrence] += 1
            # The storage tag supplies an operation-specific length bound.
            # Both storage types read the same underlying table rows.
            factor = intern(("scan", node.table, number, None if before_evaluation else node.storage))
            table = catalog[node.table]
            maximum = table_rows(row_bound, table)
            rows = _Rows(frozenset((factor,)), frozenset(),
                         {c.output: intern(("field", factor, c.source)) for c in node.columns}, maximum)
            declared = table.column_map()
            text_scan_factors.update((rows.columns[c.output], factor) for c in node.columns if declared[c.source].type in STRING_TYPES)
            for c in node.columns + node.predicate_columns:
                if declared[c.source].type in STRING_TYPES:
                    width = column_text_limit(row_bound, table, c.source)
                    if node.storage is not None:
                        storage_limit = STORED_TEXT_BYTES[node.storage]
                        width = min(storage_limit, width) if width is not None else storage_limit
                    if width is not None:
                        stored_text[intern(("field", factor, c.source))] = width
            for c in node.columns:
                kind = decimal.parse_type(declared[c.source].type)
                if kind is not None:
                    finite_bounds[rows.columns[c.output]] = 10**kind.precision - 1
                    cap = column_decimal_abs_sum(row_bound, table, c.source)
                    if cap is not None:
                        value = rows.columns[c.output]
                        finite_bounds[value] = min(finite_bounds[value], cap)
                        finite_totals[factor, value] = cap
                        finite_decimals.add(value)
            key_limits = table_key_row_bounds(row_bound, table)
            # Even a key column omitted by this projection has a single
            # value per base row. Its finite domain bounds the multiplicity
            # of the other key columns without making it observable.
            names = {c.source for c in node.columns + node.predicate_columns}
            names.update(k for key in (*table.unique_keys, *key_limits) for k in key.columns)
            dependencies = table_dependencies(row_bound, table)
            names.update(k for d in dependencies for k in (*d.columns, d.dependent))
            available = {name: intern(("field", factor, name)) for name in declared if name in names}
            required_values.update(value for name, value in available.items() if not declared[name].nullable)
            fields = {name: value for name, value in available.items() if declared[name].type in _TRANSITIVE_TYPES}
            integer_fields = {name: field for name, field in fields.items() if declared[name].type in INTEGER_TYPES}
            for name, value in integer_fields.items():
                low, high = integer_bounds(declared[name].type)
                field_domain_sizes[value] = high - low
                interval = column_integer_range(row_bound, table, name)
                if interval is not None:
                    stored_integer_intervals[value] = interval
                    field_domain_sizes[value] = interval[1] - interval[0] + 1
                    integral_magnitudes[value] = max(abs(interval[0]), abs(interval[1]))
                    converted = _common_rounded_integer(*interval)
                    if converted is not None:
                        converted_constants[value] = converted
                    if interval[0] == interval[1]:
                        integral_divisors[value] = _integer_divisor(interval[0])
            equality_types.update({field: declared[name].type for name, field in fields.items()})
            factor_fields[factor] = tuple(fields.values())
            factor_key_limits[factor] = [
                (frozenset(fields[k] for k in key.columns), key.nulls_distinct, 1)
                for key in table.unique_keys if all(k in fields for k in key.columns)
            ] + [
                (frozenset(fields[k] for k in limit.columns if k in fields), False, limit.maximum)
                for limit in key_limits
                if limit.maximum == 0 or all(k in fields for k in limit.columns)
            ]
            owners.update({field: (factor, declared[name].type) for name, field in integer_fields.items()})
            unique_keys[factor] = {tuple(integer_fields[k] for k in key.columns): key.nulls_distinct
                                   for key in table.unique_keys if all(k in integer_fields for k in key.columns)}
            # The explicit per-key cap counts NULLs together. A cap of one
            # therefore supplies a null-safe key, including after grouping
            # by this key and additional fields of the same occurrence.
            for limit in key_limits:
                if limit.maximum == 1 and limit.columns and all(k in integer_fields for k in limit.columns):
                    unique_keys[factor][tuple(integer_fields[k] for k in limit.columns)] = False
            for d in dependencies:
                if not all(c in integer_fields for c in d.columns):
                    continue
                columns = tuple(integer_fields[c] for c in d.columns)
                if d.dependent in integer_fields:
                    determining_fields[integer_fields[d.dependent]].append(columns)
                base = catalog[table.derived_from] if table.derived_from else table
                if any(k.columns == (d.dependent,) and
                       (not k.nulls_distinct or not base.column_map()[d.dependent].nullable) for k in base.unique_keys):
                    unique_keys[factor].setdefault(columns, True)
            factor_bounds[factor] = maximum
            if node.predicate is not None:
                private = {c.output: intern(("field", factor, c.source)) for c in node.predicate_columns}
                rows = replace(rows, predicates=conjuncts(node.predicate, rows.columns | private))
        elif isinstance(node, OuterBind) and formal_bindings is not None:
            rows = visit(node.input)
            if node.dependency not in formal_bindings:
                raise _OutsideAlgebra
            value = intern(("formal scalar argument", formal_bindings[node.dependency], node.type, node.nullable))
            formal_values.add(value)
            if node.type in _TRANSITIVE_TYPES:
                equality_types[value] = node.type
            if not node.nullable:
                required_values.add(value)
            rows = replace(rows, columns=rows.columns | {node.local_column: value})
        elif isinstance(node, EmptySource):
            rows = _Rows(frozenset(), frozenset(), {}, 1, exactly_one=True)
        elif isinstance(node, Project):
            source = visit(node.input)
            if partition_join and running_windows:
                # Reusing a row-number or ROWS result across the two input
                # ports requires a separate proof about their peer choices.
                raise _OutsideAlgebra
            if node.id in bindings:
                source.bag()
            source, inputs = bind_subplans(node, source)
            for c in node.columns:
                if c.error_on_null:
                    # Use only a positive IS NOT NULL on this producer bag.
                    # A filter above this Project cannot suppress its failure.
                    value = inputs[c.expression.column]
                    if (not before_evaluation or not c.require_total or
                            (value not in required_values and call(Expr("exists"), (value,)) not in source.predicates)):
                        raise _OutsideAlgebra
                if (c.require_at_most_one is not None and (node.input, c.require_at_most_one) not in singleton_counts
                        and integral_magnitudes.get(inputs[c.require_at_most_one], 2) > 1):
                    raise _OutsideAlgebra
            schema = schemas[node.input] if schemas is not None else None
            if schema is not None and node.id in bindings:
                schema = {**schema, **{
                    sub.binding: sub.output if isinstance(sub, ScalarSubplan) else
                    Column(sub.binding, "Bool", isinstance(sub, InSubplan) and sub.nullable)
                    for sub in bindings[node.id]}}

            choice = None
            if node.logical_window and any(c.expression.kind in WINDOW_PEER_ORDER_KINDS for c in node.columns):
                # All functions of one native Window see the same tie order.
                # Separate invocations can choose independently. A producer
                # shared by two consumers would have to preserve their joint
                # choices; leave that DAG to the reference evaluator.
                if not before_evaluation or node.id in running_windows:
                    raise _OutsideAlgebra
                choice = len(running_windows)
                running_windows.add(node.id)

            contexts = text_contexts(source.predicates) if before_evaluation and source.predicates else unfiltered_text

            def project(expr):
                if expr.kind == "checked_concat":
                    if not before_evaluation or schema is None or any(a.kind != "column" for a in expr.args):
                        raise _OutsideAlgebra
                    try:
                        corridor = checked_concat_corridor(snapshot)
                    except SnapshotError:
                        # A projected subplan may omit the checked result.
                        raise _OutsideAlgebra from None
                    if corridor is None or corridor.producer.id != node.id:
                        raise _OutsideAlgebra
                    args = tuple((schema[a.column].type, inputs[a.column]) for a in expr.args)
                    value = intern(("checked concat", source.bag(), replace(expr, args=()), args))
                    if concat_inputs is not None:
                        # The caller bounded this typed expression on every row
                        # of its Initial producer. Transfer the premise only to
                        # the same eligible bag and the same ordered arguments.
                        if record_concat_inputs:
                            concat_inputs.add(value)
                        if value not in concat_inputs:
                            raise _OutsideAlgebra
                        return value
                    maximum = checked_demand(source, [a.column for a in expr.args])
                    for selector in corridor.selectors:
                        limit = selector.count if isinstance(selector, Limit) else selector.limit
                        if limit is None or limit.kind != "literal" or type(limit.value) is not int or maximum > limit.value:
                            raise _OutsideAlgebra
                    # Every eligible argument tuple reaches the result at least
                    # once. Its value and failure share the same typed inputs.
                    return value
                if expr.kind not in {"window_rank", "window_sum", "window_avg"} and expr.kind not in WINDOW_PEER_ORDER_KINDS:
                    return scalar(expr, inputs, project, schema, contexts)
                if node.id in bindings:
                    raise _OutsideAlgebra
                domain = source.bag()
                partition = frozenset(source.columns[k] for k in expr.partition_by or ())
                order = tuple((source.columns[k.column], k.ascending, k.nulls_first, k.comparison) for k in expr.order_by or ())
                argument = source.columns[expr.window_input] if expr.window_input is not None else None
                whole_partition = expr.kind in {"window_sum", "window_avg"}
                # Rank and row numbers restart in each partition. Even a
                # large join can have a small bound once these keys are fixed.
                if (before_evaluation and not whole_partition and source.max_rows >= 1 << 64
                        and joined_row_bound(source, partition) >= 1 << 64):
                    raise _OutsideAlgebra
                if before_evaluation and expr.kind in {"window_sum", "window_avg", "window_rows_sum"}:
                    # A partition consumes a subset of the input bag. Group
                    # totals can share one absolute-sum bound over all groups.
                    bound = finite_sum_bound(source, node.input, expr.window_input)
                    members = source.max_rows
                    count_may_wrap = expr.kind == "window_avg" and members >= 1 << 64
                    if whole_partition and bound is not None and (bound >= decimal.INF or count_may_wrap):
                        # Only non-NULL arguments in this partition update the
                        # accumulator. A unique nullable key with NULLs distinct
                        # still needs evidence of presence on each contributing row.
                        members = joined_row_bound(source, partition, nonnull=(argument,))
                        bound = min(bound, members * finite_bound(source, node.input, expr.window_input))
                    if bound is None or bound >= decimal.INF:
                        raise _OutsideAlgebra
                    if expr.kind == "window_avg" and members >= 1 << 64:
                        raise _OutsideAlgebra
                # ANSI Rank gives ties one rank. Whole-partition SUM and AVG
                # depend only on this input bag and the current row's keys.
                spec = replace(expr, partition_by=None, order_by=None, window_input=None)
                if expr.kind in WINDOW_PEER_ORDER_KINDS:
                    if choice is None or (expr.kind == "window_row_number" and not partition and not order):
                        raise _OutsideAlgebra
                    # Couple a permutation of this exact bag within each peer
                    # group. The selected prefix includes this row occurrence.
                    spec = replace(spec, window_name=None, execution_order=None)
                    return intern(("rows window", domain, spec, partition, order, argument, choice))
                if expr.kind == "window_rank":
                    # The definition name is local to this Project. ANSI ranks
                    # use the partition and peer order and emit no ordering.
                    spec = replace(spec, window_name=None)
                value = intern(("window", domain, spec, partition, order, argument))
                if whole_partition and expr.nullable is False:
                    # Each reached row contributes its own required argument. On
                    # empty input there is no detail row to evaluate the Unwrap.
                    required_values.add(value)
                return value

            if node.logical_window:
                source.bag()
            rows = replace(source, columns={c.output: project(c.expression) for c in node.columns})
        elif isinstance(node, Filter):
            source = visit(node.input, matched_only=node.id in padding_filters)
            source.bag()
            source, columns = bind_subplans(node, source)
            rows = replace(source, predicates=source.predicates | conjuncts(node.predicate, columns), exactly_one=False)
        elif isinstance(node, UnionAll) and not node.ordered:
            sources = []
            for arm in node.inputs:
                source = visit(arm.node)
                sources.append(replace(source, max_rows=product_bound(source)))
            union, columns = _union_columns(node, sources, intern, union_layouts)
            for i, name in enumerate(node.output):
                bounds = [finite_bound(source, arm.node, arm.columns[i]) for arm, source in zip(node.inputs, sources)]
                if all(b is not None for b in bounds):
                    finite_bounds[columns[name]] = max(bounds)
                    if all(source.columns[arm.columns[i]] in finite_decimals for arm, source in zip(node.inputs, sources)):
                        finite_decimals.add(columns[name])
                    finite_totals[union, columns[name]] = sum(finite_sum_bound(source, arm.node, arm.columns[i])
                                                              for arm, source in zip(node.inputs, sources))
            rows = _Rows(frozenset((union,)), frozenset(), columns, min(decimal.INF, sum(s.max_rows for s in sources)))
        elif isinstance(node, Join):
            left, right = visit(node.left), visit(node.right)
            lvars, lp = left.bag()
            rvars, rp = right.bag()
            if lvars & rvars:
                # A collision would bind two row occurrences to one variable.
                raise _OutsideAlgebra
            marked = marked_left_join(node, left, right)
            if marked is not None:
                return marked
            columns = left.columns | right.columns

            present = set()
            if before_evaluation and schemas is not None and any(k.equal_nulls for k in node.keys):
                for side in (left, right):
                    for predicate in comparisons.keys() & side.predicates:
                        op, args = comparisons[predicate]
                        if op.kind in {"eq", "lt", "lte", "gt", "gte"} and not op.null_safe:
                            present.update(args)

            def join_key(k):
                pair = (left.columns[k.left], right.columns[k.right])
                if k.equal_nulls:
                    # For exact scalar keys the two comparisons differ only
                    # when both values are NULL. Facts are local to the
                    # inputs of this join, before either side is padded.
                    if before_evaluation and schemas is not None:
                        a, b = schemas[node.left][k.left], schemas[node.right][k.right]
                        if (a.type == b.type and a.type in _TRANSITIVE_TYPES
                                and (not a.nullable or not b.nullable or pair[0] in present or pair[1] in present)):
                            return call(Expr("eq"), pair)
                    # Like a null-safe filter, this fixes one side given
                    # the other without proving that either is non-NULL.
                    key = intern(("not distinct", *sorted(pair)))
                    null_safe_equalities[key] = pair
                    return key
                return call(Expr("eq"), pair)
            keys = frozenset(join_key(k) for k in node.keys)
            matches = keys | conjuncts(node.predicate, columns)
            if node.kind in {"cross", "inner"}:
                maximum = min(decimal.INF, left.max_rows * right.max_rows)
                if before_evaluation and node.keys:
                    if unique_join_side(node, right, False):
                        maximum = min(maximum, left.max_rows)
                    if unique_join_side(node, left, True):
                        maximum = min(maximum, right.max_rows)
                rows = _Rows(lvars | rvars, lp | rp | matches, columns, maximum)
            elif node.kind in {"left_semi", "left_anti", "right_semi", "right_anti"}:
                outer, inner = (left, right) if node.kind.startswith("left") else (right, left)
                retains = exists(inner, matches)
                if node.kind.endswith("anti"):
                    retains = call(Expr("not"), (retains,))
                rows = replace(outer, predicates=outer.predicates | {retains}, exactly_one=False)
            else:
                # Nonpreserved-side filters can enter ON. A predicate on
                # available preserved fields can instead follow the join,
                # since every output carries its original preserved row.
                left_domain, right_domain = left.bag(), right.bag()
                moved = ()
                preserved_columns = {}
                if node.kind == "left":
                    right_domain, matches = (rvars, frozenset()), matches | rp
                    preserved_columns = left.columns
                    left_domain, moved = separate_field_predicates(left_domain, set(preserved_columns.values()))
                elif node.kind == "right":
                    left_domain, matches = (lvars, frozenset()), matches | lp
                    preserved_columns = right.columns
                    right_domain, moved = separate_field_predicates(right_domain, set(preserved_columns.values()))
                if node.kind in {"left", "right"}:
                    lookup_left = node.kind == "right"
                    kept, probe = (right, left) if lookup_left else (left, right)
                    if unique_join_side(node, probe, lookup_left):
                        # For each kept occurrence there is at most one matching
                        # row. Its columns are determined by the complete lookup
                        # relation and ON condition; a miss supplies NULLs.
                        match = intern(("unique lookup", probe.factors, matches))
                        values = {k: intern(("lookup column", match, v)) for k, v in probe.columns.items()}
                        reverse_unique = unique_join_side(node, kept, not lookup_left)
                        for k, v in probe.columns.items():
                            if v in finite_decimals:
                                finite_decimals.add(values[k])
                            if v in finite_bounds:
                                finite_bounds[values[k]] = finite_bounds[v]
                                if reverse_unique:
                                    # Each probe row supplies at most one kept
                                    # row; unmatched rows contribute NULL.
                                    factor, = kept.factors
                                    probe_id = node.left if lookup_left else node.right
                                    finite_totals[factor, values[k]] = finite_sum_bound(probe, probe_id, k)
                            if v in equality_types:
                                equality_types[values[k]] = equality_types[v]
                                if len(kept.factors) == 1:
                                    # Fixing this row fixes the lookup result,
                                    # including a NULL on a miss. A later
                                    # equijoin can use it to identify a row.
                                    owners[values[k]] = (next(iter(kept.factors)), equality_types[v])
                        return replace(kept, columns=kept.columns | values)
                join, projected = _outer_join_fields(intern, node.kind, left, right, left_domain, right_domain, matches)
                lmax, rmax = product_bound(left), product_bound(right)
                bound = lmax * rmax + lmax + rmax
                # With a unique left key each right row contributes at most
                # once, even in a FULL JOIN. The unmatched left rows add at
                # most lmax more. The symmetric bound holds for a unique right.
                if (node.kind in {"left", "full"} and unique_join_side(node, left, True) or
                        node.kind in {"right", "full"} and unique_join_side(node, right, False)):
                    bound = lmax + rmax
                lifted = (projected_predicates(moved, {v: projected[n] for n, v in preserved_columns.items()})
                          if moved else frozenset())
                rows = _Rows(frozenset((join,)), lifted, projected, min(decimal.INF, bound))
                for side in (left, right):
                    for name, value in side.columns.items():
                        if value in finite_decimals:
                            finite_decimals.add(projected[name])
                        if value in finite_bounds:
                            finite_bounds[projected[name]] = finite_bounds[value]
                # Each produced row fixes all its columns, including NULL extensions.
                # Later joins to unique dimension keys can use those values without
                # assuming that any key of either input survives the outer join.
                factor_bounds[join] = rows.max_rows
                factor_fields[join] = tuple(projected.values())
                if schemas is not None:
                    owners.update({value: (join, schemas[node.id][name].type) for name, value in projected.items()
                                   if schemas[node.id][name].type in INTEGER_TYPES})
        elif isinstance(node, Aggregate) and node.phase in {"undefined", "final"}:
            if fold_distinct and node.phase == "undefined":
                node = _before_deduplication(node, nodes)
            counts_rows = (before_evaluation and schemas is not None and not node.keys and not node.distinct_all
                           and node.aggregates and all(t.function == "count" and not t.distinct and not t.unwrap and t.state is None
                                                       and not schemas[node.input][t.input].nullable for t in node.aggregates))
            if node.phase == "final" and not counts_rows:
                raise _OutsideAlgebra
            source = visit(node.input)
            if counts_rows and source.limit is not None and source.limit[1] is None:
                prefix = nodes[node.input]
                while (isinstance(prefix, Project) and not prefix.logical_window and prefix.id not in bindings
                       and all(_total_probe_expression(c.expression) and not c.error_on_null and not c.require_total
                               and c.require_at_most_one is None for c in prefix.columns)):
                    prefix = nodes[prefix.input]
                if (isinstance(prefix, Limit) and prefix.offset is None and not prefix.ensure_at_most_one
                        and prefix.count.kind == "literal" and 0 < prefix.count.value < 2**64
                        and _closed_probe_input(prefix.input, nodes, virtual_sites)):
                    # Every retained row contributes exactly one. A global
                    # COUNT returns one row even when the prefix is empty.
                    domain = replace(source, limit=None)
                    size = intern(("capped row count", domain.bag(), prefix.count.value))
                    count_presence[size] = exists(domain, frozenset())
                    integral_magnitudes[size] = prefix.count.value
                    required_values.add(size)
                    return _Rows(frozenset(), frozenset(), {t.output: size for t in node.aggregates}, 1, exactly_one=True)
            if node.phase != "undefined":
                raise _OutsideAlgebra
            if before_evaluation:
                source = replace(source, max_rows=product_bound(source))
            keys = frozenset(source.columns[key] for key in node.keys)
            rejected = None
            scheduled = joint_reductions is not None and any(
                integral_average_input(t) or integral_deviation_input(t) for t in node.aggregates)
            if before_evaluation:
                assumed_maximum = None
                if group_limits is not None or moment_inputs is not None:
                    shape = source.bag(), keys
                    if (initial_group_limit is not None or record_moment_inputs) and node is nodes[node_id]:
                        # Anchor the premise on an actual Initial group over a
                        # positive relational input. A folded deduplication
                        # can consume more rows than the original aggregate.
                        # IN and EXISTS supply predicates over their captured
                        # input bags. Include those inputs in the admission
                        # check. Scalar bindings can instead fail or add a
                        # factor and need their own cardinality proof.
                        inputs = set(_plan_descendants(nodes, node.input))
                        for sub in snapshot.plan.subplans:
                            inputs.update(_plan_descendants(nodes, sub.root))
                        if (all(isinstance(sub, (InSubplan, ExistsSubplan)) for sub in snapshot.plan.subplans)
                                and all(isinstance(n, Filter) or isinstance(n, Scan) and n.pushed_limit is None
                                        or isinstance(n, Project) and not n.logical_window
                                        or isinstance(n, Join) and n.kind in {"cross", "inner"}
                                        for n in (nodes[k] for k in inputs))):
                            if initial_group_limit is not None:
                                group_limits[shape] = initial_group_limit
                            if record_moment_inputs and snapshot.semantic_mode is not None:
                                moment_inputs.update((shape, source.columns[t.input], t.function, t.state.source_type)
                                                     for t in node.aggregates if integral_average_input(t)
                                                     or include_deviation and integral_deviation_input(t))
                    # The other endpoint needs the identical bag *and* keys,
                    # including predicates, aliases and repeated occurrences.
                    assumed_maximum = group_limits.get(shape) if group_limits is not None else None
                intervals = {}
                divisors = {}
                if any(t.function in {"avg", "stddev_samp"} for t in node.aggregates):
                    intervals = filtered_intervals(source.predicates)
                    for predicate in predicate_divisors.keys() & source.predicates:
                        field, scale = predicate_divisors[predicate]
                        divisors[field] = max(divisors.get(field, 1), scale)
                group_maximum = None
                group_constants = set(keys)
                for t in node.aggregates:
                    value = source.columns[t.input]
                    if (t.function == "sum" and t.state is None and not t.unwrap and decimal.is_type(t.output_type)
                            and one_sided_sum(value, source.predicates, keys)):
                        continue
                    if scheduled and (integral_average_input(t) or integral_deviation_input(t)):
                        continue
                    if (moment_inputs is not None and (integral_average_input(t) or include_deviation and integral_deviation_input(t))
                            and (shape, value, t.function, t.state.source_type) in moment_inputs):
                        continue
                    magnitude = integral_magnitudes.get(value)
                    divisor = max(integral_divisors.get(value, 1), divisors.get(value, 1))
                    converted = converted_constants.get(value)
                    # Scan sizes and half-open filter intervals both bound
                    # the number of consecutive integer positions spanned.
                    domain_size = field_domain_sizes.get(value)
                    if value in intervals:
                        low, high = intervals[value]
                        domain_size = min(domain_size, high - low) if domain_size is not None else high - low
                        selected = max(abs(low), abs(high - 1)) if low < high else 0
                        magnitude = min(magnitude, selected) if magnitude is not None else selected
                        if high == low + 1:
                            divisor = max(divisor, _integer_divisor(low))
                        if converted is None:
                            converted = _common_rounded_integer(low, high - 1)
                    units = _aggregate_units(t, magnitude, divisor, converted)
                    constant = value in group_constants or value in literals or converted is not None
                    three_point_span = domain_size is not None and domain_size - 1 <= 2 * divisor
                    facts = (finite_sum_bound(source, node.input, t.input), units, constant, three_point_span,
                             value in finite_decimals)
                    if _total_aggregate(t, single_scan, source.max_rows, *facts):
                        continue
                    if keys or assumed_maximum is not None:
                        if group_maximum is None:
                            # The legacy integral AVG model has a separate
                            # exact-domain check even for repeated large inputs.
                            group_maximum = joined_row_bound(
                                source, keys, group_constants=group_constants if snapshot.semantic_mode is not None else None)
                            if assumed_maximum is not None:
                                group_maximum = min(group_maximum, assumed_maximum)
                        amount = finite_bound(source, node.input, t.input)
                        if amount is not None:
                            facts = (min(facts[0], group_maximum * amount), *facts[1:])
                        if value in group_constants:
                            facts = (facts[0], units, True, three_point_span, facts[4])
                        if _total_aggregate(t, single_scan, group_maximum, *facts):
                            continue
                    if (bound_root is not None or t.state is None or t.state.kind not in
                            {"binary64_variance_v1", "integral_double_v1"}):
                        raise _OutsideAlgebra
                    if (t.function == "avg" and t.state.kind == "integral_double_v1" and not t.unwrap
                            and not t.distinct and units is not None and converted is None):
                        # Fix the group keys and argument together. A key on a
                        # joined table can still be duplicated by the other side.
                        per_value = joined_row_bound(source, keys | {value}, nonnull=(value,))
                        maximum = source.max_rows if group_maximum is None else group_maximum
                        choices = integer_choices(value, source.predicates)
                        if choices is not None and snapshot.semantic_mode is not None:
                            lo, end = integer_bounds(t.state.source_type)
                            allowed = ((x, min(per_value, maximum)) for x in choices if lo <= x < end)
                            if group_profile(t.state.source_type, allowed, subbag_row_limit=maximum)["admitted"]:
                                continue
                        if per_value < maximum:
                            lo, hi = stored_integer_intervals.get(value, (-units * divisor, units * divisor))
                            start, stop = intervals.get(value, (lo, hi + 1))
                            low = max(-units, (max(lo, start) + divisor - 1) // divisor)
                            high = min(units, min(hi, stop - 1) // divisor)
                            if _bounded_average_sums(low, high, maximum, per_value):
                                continue
                    if not t.unwrap and not t.distinct:
                        if rejected is None:
                            limit = source.max_rows if group_maximum is None else group_maximum
                            rejected = rejected_variance_group(node, source, intervals, limit, group_constants)
                        if rejected:
                            continue
                    if node.id not in companion_bounds:
                        companion = companion_group_rows(snapshot.plan, nodes, node, schemas)
                        if companion is not None:
                            reserve, shared = companion
                            # Both distinct groups lie in this one slice of the
                            # same input bag. The partner consumes its reserve here.
                            capacity = joined_row_bound(source, {source.columns[name] for name in shared})
                            companion = max(0, capacity - reserve)
                        companion_bounds[node.id] = companion
                    observable = companion_bounds[node.id]
                    if observable is not None and _total_aggregate(t, single_scan, observable, *facts):
                        continue
                    if snapshot.semantic_mode is not None and integral_deviation_input(t):
                        lo, end = integer_bounds(t.state.source_type)
                        start, stop = intervals.get(value, (lo, end))
                        low, high = stored_integer_intervals.get(value, (lo, end - 1))
                        low, high = max(low, start), min(high, stop - 1)
                        choices = integer_choices(value, source.predicates)
                        if choices is None and high - low < 8:
                            choices = range(low, high + 1)
                        if choices is not None and len(choices) <= 8:
                            allowed = tuple(sorted(x for x in choices if low <= x <= high and x % divisor == 0))
                            maximum = source.max_rows if group_maximum is None else group_maximum
                            if observable is not None:
                                maximum = min(maximum, observable)
                            copies = joined_row_bound(source, keys | {value}, nonnull=(value,))
                            if stable_variance_domain(allowed, copies, maximum):
                                continue
                    raise _OutsideAlgebra
            if scheduled:
                # All lanes see the same row at each visit. Keep the complete
                # unlifted input bag, with every field bound to the same
                # factor occurrences. Identical lanes share all state updates.
                def field(name):
                    info = schemas[node.input][name]
                    return source.columns[name], info.type, info.nullable

                domain, moved = source.bag(), ()
                lanes = tuple((replace(t, input="", output=""), field(t.input)) for t in node.aggregates)
                group = intern(("scheduled group", domain, tuple(map(field, node.keys)), frozenset(lanes)))
                if group in joint_reductions:
                    raise _OutsideAlgebra
                joint_reductions[group] = node.id, lanes
            else:
                # A comparison on grouping keys accepts or discards the entire
                # group, including its NULL members. A keyless aggregate always
                # produces a row, so no input predicate moves across it.
                domain, moved = separate_field_predicates(source.bag(), keys.intersection(equality_types))
                # Only identify two uses of the relaxed aggregate when both
                # endpoint paths independently established that every group fails HAVING.
                group = intern(("filtered group" if rejected else "group", domain, keys))

            def group_key(name):
                value = source.columns[name]
                key = intern(("group key", group, value))
                if value in finite_decimals:
                    finite_decimals.add(key)
                if value in stored_text:
                    stored_text[key] = stored_text[value]
                if value in equality_types:
                    equality_types[key] = equality_types[value]
                if value in required_values:
                    required_values.add(key)
                if value in stored_integer_intervals:
                    stored_integer_intervals[key] = stored_integer_intervals[value]
                    integral_magnitudes[key] = integral_magnitudes[value]
                if value in field_domain_sizes:
                    field_domain_sizes[key] = field_domain_sizes[value]
                if before_evaluation and equality_types.get(value) in INTEGER_TYPES:
                    # Only predicates retained in this group's interned input
                    # apply to every occurrence of its key. Moved filters
                    # constrain their individual consumer bags instead.
                    choices = integer_choices(value, domain[1])
                    if choices is not None:
                        group_key_choices[key] = choices
                return key
            columns = {} if node.distinct_all else {name: group_key(name) for name in node.keys}
            if node.keys and not node.aggregates and not node.distinct_all:
                deduplications[group] = (source, {columns[k]: source.columns[k] for k in node.keys})
            for trait in node.aggregates:
                if node.distinct_all and trait.function == "distinct":
                    columns[trait.output] = group_key(trait.input)
                elif not trait.unwrap and (
                    (trait.function in {"count", "min", "max", "sum"} and trait.state is None)
                    or (trait.function == "avg" and trait.state is not None and trait.state.kind in {"integral_double_v1", "decimal"})
                    or (before_evaluation and trait.function == "stddev_samp" and trait.state is not None
                        and trait.state.kind == "binary64_variance_v1")
                ):
                    spec = replace(trait, input="", output="")
                    output = intern(("aggregate", group, spec, source.columns[trait.input]))
                    columns[trait.output] = output
                    if trait.function == "count":
                        required_values.add(output)
                        if before_evaluation and not keys:
                            integral_magnitudes[output] = source.max_rows
                        if (before_evaluation and (node.id, trait.output) in checked_counts
                                and ((keys and joined_row_bound(source, keys) <= 1) or singleton_numbered_group(node, nodes))):
                            # This bound holds at the actual producer and is
                            # consumed only by a directly attached guard.
                            singleton_counts.add((node.id, trait.output))
                    bound = finite_bound(source, node.input, trait.input)
                    if bound is not None and trait.function in {"sum", "avg"}:
                        finite_bounds[output] = min(decimal.INF - 1, source.max_rows * bound)
                        if trait.function == "sum":
                            # The groups partition their input bag, so the sum of
                            # their absolute finite totals cannot exceed its bound.
                            total = finite_sum_bound(source, node.input, trait.input)
                            finite_totals[group, output] = total
                            if not moved and source.columns[trait.input] in finite_decimals and total < decimal.INF:
                                finite_decimals.add(output)
                else:
                    raise _OutsideAlgebra
            lifted = (projected_predicates(moved, {source.columns[name]: group_key(name) for name in node.keys})
                      if moved else frozenset())
            rows = _Rows(frozenset((group,)), lifted, columns, source.max_rows if keys else 1, exactly_one=not keys)
            if before_evaluation and keys:
                rows = replace(rows, max_rows=group_bound(source.max_rows, keys, source.predicates))
            if schemas is not None and all(schemas[node.input][k].type in _TRANSITIVE_TYPES for k in node.keys):
                projected = {source.columns[k]: group_key(k) for k in node.keys}
                unique_keys[group] = {tuple(projected.values()): False}
                # Grouping by (customer_id, address_id) can repeat a customer
                # across input joins, but each customer row fixes its address.
                # Preserve a narrower source key only if that same occurrence
                # determines every grouping field.
                if keys and all(k in owners for k in keys):
                    origins = {owners[k][0] for k in keys}
                    if len(origins) == 1 and origins <= source.factors:
                        origin, = origins
                        for key, nulls_distinct in unique_keys.get(origin, {}).items():
                            if key and set(key) <= keys:
                                unique_keys[group].setdefault(tuple(projected[k] for k in key), nulls_distinct)
                factor_key_limits[group] = [(frozenset(key), nulls_distinct, 1)
                                            for key, nulls_distinct in unique_keys[group].items()]
        elif isinstance(node, Sort) and node.phase == "undefined":
            source = visit(node.input)
            source.bag()
            order = tuple((source.columns[k.column], k.ascending, k.nulls_first, k.comparison) for k in node.order)
            limit = None if node.limit is None else (scalar(node.limit, {}), None)
            rows = replace(source, order=order, limit=limit)
        elif isinstance(node, Limit) and node.phase == "undefined" and not node.ensure_at_most_one:
            source = visit(node.input)
            count = node.count
            if source.limit is not None:
                # An outer client prefix at least as large as the SQL slice
                # retains it in full, including any earlier offset.
                prior = literals[source.limit[0]]
                if node.offset is None and count.value >= prior.value:
                    return source
                inner = nodes[node.input]
                if (not isinstance(inner, Limit) or inner.offset is not None or node.offset is not None
                        or inner.count.kind != "literal" or count.kind != "literal"):
                    raise _OutsideAlgebra
                # Composing two adjacent prefixes keeps the shorter one.
                count = min((prior, count), key=lambda literal: literal.value)
            rows = replace(source, limit=(scalar(count, {}), scalar(node.offset, {}) if node.offset else None))
        else:
            raise _OutsideAlgebra
        if isinstance(node, (UnionAll, Aggregate)):
            # Fixing a union or group row fixes each of its fields. It can
            # determine a unique row of another factor without a key of its own.
            factor, = rows.factors
            factor_fields[factor] = tuple(rows.columns.values())
            # A predicate lifted onto a grouped row can restrict this observed
            # bag to one key without restricting the unfiltered group factor.
            factor_bounds[factor] = (group_bound(source.max_rows, keys, domain[1])
                                     if isinstance(node, Aggregate) and node.keys else rows.max_rows)
            if schemas is not None:
                owners.update({value: (factor, schemas[node.id][name].type) for name, value in rows.columns.items()
                               if schemas[node.id][name].type in INTEGER_TYPES})
        if schemas is not None and isinstance(node, (UnionAll, Aggregate, Join)):
            equality_types.update({value: schemas[node.id][name].type for name, value in rows.columns.items()
                                   if schemas[node.id][name].type in _TRANSITIVE_TYPES})
        return normalize_equalities(rows) if len(rows.predicates) >= 2 else rows

    if bound_root is not None:
        rows = visit(bound_root)
        if group_columns:
            return joined_row_bound(rows, {rows.columns[k] for k in group_columns})
        return checked_demand(rows, checked_columns) if checked_columns else product_bound(rows)
    root = visit(snapshot.plan.root)
    result = root.factors, root.predicates, tuple(root.columns[c] for c in snapshot.plan.output), frozenset(scalar_errors), root.order, root.limit
    if formal_bindings is not None:
        return result, joined_row_bound(root, formal_values) <= 1
    return result


def input_cardinality_bound(snapshot, node, row_bound, schemas, *, checked_columns=(), group_columns=()):
    """Bound producer rows, rows per grouping tuple, or a checked prefix."""
    identifiers = {}
    try:
        return _signature(snapshot, lambda k: identifiers.setdefault(k, len(identifiers)), before_evaluation=True,
                          row_bound=row_bound, schemas=schemas, preserve_scan_order=False, bound_root=node,
                          checked_columns=checked_columns, group_columns=group_columns)
    except _OutsideAlgebra:
        return None


def joint_reduction_observation(left, right, row_bound):
    """Conditional outcome equality under matching logical reduction schedules.

    Map each occurrence of a complete key/argument tuple to its counterpart.
    Either side's joint visits, flushes and merges then induce the same states
    on the other. Compare all consumers under that one choice per site. This
    does not establish agreement between independently selected schedules.
    """
    from .ir import BINARY64_SEMANTIC_MODE

    sites = []
    for side in (left, right):
        snapshot = side.snapshot
        if snapshot.semantic_mode != BINARY64_SEMANTIC_MODE or snapshot.plan.subplans:
            return None
        nodes = snapshot.plan.node_map()
        if any(isinstance(n, Project) and n.logical_window for n in nodes.values()):
            return None
        groups = [n for n in nodes.values() if isinstance(n, Aggregate)]
        if (not groups or any(n.phase != "undefined" or n.distinct_all
                              or any(t.distinct or t.unwrap for t in n.aggregates)
                              or not any(integral_average_input(t) or integral_deviation_input(t) for t in n.aggregates)
                              for n in groups)):
            return None
        # A scheduled value must never feed another reduction. In particular
        # a nested site cannot acquire an assumed deterministic input.
        ids = {n.id for n in groups}
        if any(ids.intersection(_plan_descendants(nodes, n.input)) for n in groups):
            return None
        sites.append(ids)

    labels = _scan_labels(left.snapshot, right.snapshot)
    for pair in ((labels, (None, None)) if labels[0] else ((None, None),)):
        identifiers = {}

        def intern(key):
            return identifiers.setdefault(key, len(identifiers))

        a, b = {}, {}
        try:
            first, second = (
                _signature(side.snapshot, intern, before_evaluation=True, row_bound=row_bound,
                           schemas=side.schemas, preserve_scan_order=False, scan_labels=names,
                           joint_reductions=matched)
                for side, names, matched in zip((left, right), pair, (a, b))
            )
        except _OutsideAlgebra:
            continue
        if first != second or a.keys() != b.keys():
            continue
        # A shared group feeding a self-join has one result for all uses.
        # Check a bijection of sites, and the same lane alignment at each
        # use. Only single-use sites may reorder or deduplicate traits.
        uses = Counter((a[k][0], b[k][0]) for k in a)
        if (len(uses) != len(sites[0]) or len(uses) != len(sites[1])
                or {x for x, _ in uses} != sites[0] or {y for _, y in uses} != sites[1]
                or any(uses[a[k][0], b[k][0]] > 1 and a[k][1] != b[k][1] for k in a)):
            continue
        return ("sequence" if first[-2] is not None else "bag",
                [{"before": x, "after": y, "uses": n} for (x, y), n in uses.items()])
    return None


def proven_observation(before, after, *, before_evaluation=False, row_bound=decimal.INF,
                       schemas=(None, None), preserve_scan_order=True, initial_group_limit=None, exact_avg_inputs=False,
                       bounded_concat_inputs=False, exact_moment_inputs=False, match_scalar_errors=False):
    """Return the common observation kind for a sufficient logical proof."""
    if before.semantic_mode != after.semantic_mode:
        return None
    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    labels = _scan_labels(before, after)
    strategies = (labels, (None, None)) if labels[0] else ((None, None),)
    try:
        for fold_distinct in ((True,) if before_evaluation else (False, True)):
            for label_pair in strategies:
                group_limits = {} if initial_group_limit is not None else None
                moment_inputs = set() if exact_avg_inputs or exact_moment_inputs else None
                concat_inputs = set() if bounded_concat_inputs else None
                left, right = (
                    _signature(snapshot, intern, before_evaluation=before_evaluation, fold_distinct=fold_distinct,
                               row_bound=row_bound, schemas=schema, preserve_scan_order=preserve_scan_order,
                               scan_labels=scan_labels, group_limits=group_limits,
                               initial_group_limit=initial_group_limit if side == 0 else None,
                               moment_inputs=moment_inputs, record_moment_inputs=moment_inputs is not None and side == 0,
                               include_deviation=exact_moment_inputs,
                               concat_inputs=concat_inputs, record_concat_inputs=bounded_concat_inputs and side == 0,
                               match_scalar_errors=match_scalar_errors)
                    for side, (snapshot, schema, scan_labels) in enumerate(zip((before, after), schemas, label_pair))
                )
                if left == right:
                    return "sequence" if left[-2] is not None else "bag"
        # A self-join may read a single shared scan through several ports.
        # The unlabelled signature numbers each independent row occurrence.
        if before_evaluation and not preserve_scan_order and any(
                k[0] == "scan" and k[2][1] > 0 for k in identifiers):
            def signature(side, symbols):
                return _signature((before, after)[side], symbols, before_evaluation=True, fold_distinct=True,
                                  row_bound=row_bound, schemas=schemas[side], preserve_scan_order=False,
                                  match_scalar_errors=match_scalar_errors)

            if _match_scan_occurrences(signature):
                return "sequence" if left[-2] is not None else "bag"
    except _OutsideAlgebra:
        pass
    def has_window_lookup(window_plan, join_plan):
        groups = {n.id for n in join_plan.nodes if isinstance(n, Aggregate) and n.phase == "undefined"}
        return (groups and any(isinstance(n, Join) and (n.left in groups or n.right in groups) for n in join_plan.nodes)
                and any(isinstance(n, Project) and any(c.expression.kind in {"window_sum", "window_avg"} for c in n.columns)
                        for n in window_plan.nodes))

    if (before_evaluation and all(s is not None for s in schemas)
            and (has_window_lookup(before.plan, after.plan) or has_window_lookup(after.plan, before.plan))):
        # A grouped lookup and a Window have different operator trees. Try
        # their shared bag interpretation only after the ordinary proof.
        try:
            left, right = (_signature(snapshot, intern, before_evaluation=True, fold_distinct=True, row_bound=row_bound,
                                      schemas=schema, preserve_scan_order=False, fold_partition_joins=True,
                                      match_scalar_errors=match_scalar_errors)
                           for snapshot, schema in zip((before, after), schemas))
            if left == right:
                return "sequence" if left[-2] is not None else "bag"
        except _OutsideAlgebra:
            pass
    # A matching pair of outer joins may already have the same signature
    # even if only one has a filter immediately above it. Keep that proof
    # first, then try the equivalent products of matched rows.
    if before_evaluation and all(s is not None for s in schemas):
        filters = tuple(_padding_filters(s.plan, schema) for s, schema in zip((before, after), schemas))
        if any(filters):
            try:
                left, right = (_signature(snapshot, intern, before_evaluation=True, fold_distinct=True, row_bound=row_bound,
                                          schemas=schema, preserve_scan_order=False, padding_filters=sites,
                                          match_scalar_errors=match_scalar_errors)
                               for snapshot, schema, sites in zip((before, after), schemas, filters))
                if left == right:
                    return "sequence" if left[-2] is not None else "bag"
            except _OutsideAlgebra:
                pass
    return None


def equivalent(before, after, *, before_evaluation=False):
    return proven_observation(before, after, before_evaluation=before_evaluation) is not None
