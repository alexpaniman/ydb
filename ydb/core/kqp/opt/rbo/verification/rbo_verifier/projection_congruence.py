"""Equality of logical operator DAGs modulo projections of total row expressions."""

from collections import Counter
from dataclasses import replace

from .aggregate_inputs import fold_double_deduplication
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .ir import (
    Aggregate, BINARY64_ORDER_COMPARISON, EmptySource, ExistsSubplan, Expr, Filter, InSubplan, Join, LateralApply, Limit, MarkJoin, OuterBind, Project,
    ScalarSubplan, Scan, SnapshotError, Sort, UnionAll, WINDOW_FRAME_KINDS, WINDOW_KINDS, _closed_probe_input, _plan_descendants,
    _total_probe_expression, expression_columns, plan_node_inputs, snapshot_expressions,
)
from .join import Payload, shape
from .join_traversal import traversal_changes
from .logical_congruence import input_cardinality_bound, proven_observation
from .logical_terms import PURE_OPERATIONS
from .row_lifting import _pure_project
from .subquery_rules import bag_observed_nodes
from .types import STRING_TYPES, TEXT_CONVERSIONS, TOTAL_TEXT_PREDICATES


class _OutsideProjectionProof(Exception):
    pass


def _total_at_site(expr):
    # Native Decimal arithmetic returns NULL or an in-band result, including
    # infinity and NaN. Only reuse it when evaluating its operands is total.
    return expr.kind == "void" or _total_probe_expression(expr, decimal_arithmetic=True)


def _live_fields(context, *, skip_predicates=()):
    """Bound demand at forwarding maps, including every consumer of a shared stream."""
    plan = context.snapshot.plan
    needed = {key: set() for key in context.nodes}
    needed[plan.root].update(plan.output)
    # Validation builds a child's schema before the parent's. Count every
    # computed definition as a potential consumer, even when its result is dead.
    for key in reversed(context.schemas):
        node = context.nodes[key]
        live = needed[key]
        if isinstance(node, Project):
            source = needed[node.input]
            for p in node.columns:
                if p.expression.kind != "column" or p.output in live or p.error_on_null or p.require_at_most_one is not None:
                    source.update(expression_columns(p.expression))
                    if p.require_at_most_one is not None:
                        source.add(p.require_at_most_one)
        elif isinstance(node, (Filter, Sort, Limit)):
            source = needed[node.input]
            source.update(live)
            if isinstance(node, Filter) and key not in skip_predicates:
                source.update(expression_columns(node.predicate))
            elif isinstance(node, Sort):
                source.update(k.column for k in node.order)
        elif isinstance(node, Aggregate):
            needed[node.input].update(node.keys)
            needed[node.input].update(t.input for t in node.aggregates)
        elif isinstance(node, (Join, MarkJoin)):
            if isinstance(node, MarkJoin):
                needed[node.left].update(live - {node.output})
                keys = node.keys + node.mark_keys
            else:
                uses = live | expression_columns(node.predicate)
                needed[node.left].update(uses.intersection(context.schemas[node.left]))
                needed[node.right].update(uses.intersection(context.schemas[node.right]))
                keys = node.keys
            needed[node.left].update(k.left for k in keys)
            needed[node.right].update(k.right for k in keys)
        elif isinstance(node, UnionAll):
            for arm in node.inputs:
                needed[arm.node].update(src for name, src in zip(node.output, arm.columns) if name in live)
        elif not isinstance(node, (EmptySource, Scan)):
            raise _OutsideProjectionProof
    return needed


def _plain_global_count(node):
    """Such a group emits exactly one row, including when its input is empty."""
    return (isinstance(node, Aggregate) and node.phase == "undefined" and not node.keys
            and not node.distinct_all and bool(node.aggregates)
            and all(t.function == "count" and not t.distinct and not t.unwrap and t.state is None
                    for t in node.aggregates))


def _order_hidden_by_sort(context):
    """Find streams whose every use observes only the bag until a fresh full sort."""
    hidden = set()
    for key in reversed(context.schemas):
        parents = context.parents[key]
        if not parents or key == context.snapshot.plan.root:
            continue
        for parent in parents:
            node = context.nodes[parent]
            if isinstance(node, Sort) and node.phase == "undefined" and node.limit is None and node.order:
                continue
            if parent not in hidden or not isinstance(node, (Project, Filter, Join)):
                break
            if isinstance(node, Project):
                effects = context.project_effects[parent]
                # Rank counts preceding keys, giving every peer the same rank.
                # A running or accumulating window can observe the visitation.
                if effects.row_windows or effects.partition_windows or any(r.kind == "window_row_number" for r in effects.ranks):
                    break
        else:
            hidden.add(key)
    return hidden


def private_union_prefixes(plan, nodes, *, terminal=None):
    """Local sorted prefixes hidden by the same global top K on an unordered union."""
    def logical_count(node):
        if isinstance(node, Sort) and node.phase == "undefined":
            cap = node.limit
            if (cap is not None and cap.kind == "literal" and cap.result_type == "Uint64"
                    and type(cap.value) is int and 0 <= cap.value < 1 << 64):
                return cap.value
        return None

    if plan.subplans or any(isinstance(n, LateralApply) for n in plan.nodes):
        # A closed input can be sampled once and reused by several invocations.
        return set()
    uses = Counter(child for node in plan.nodes for child in plan_node_inputs(node))
    uses[plan.root] += 1
    redundant = set()
    for top in plan.nodes if terminal is None else (terminal,):
        count = logical_count(top)
        if count is None:
            continue
        union = nodes[top.input]
        if not isinstance(union, UnionAll) or union.ordered or uses[union.id] != 1:
            continue
        if not top.order or any(k.comparison not in (None, BINARY64_ORDER_COMPARISON) for k in top.order):
            continue
        for arm in union.inputs:
            local = nodes[arm.node]
            local_count = logical_count(local)
            if local_count is None or local_count < count or uses[local.id] != 1:
                continue
            names = dict(zip(union.output, arm.columns))
            if local.order == tuple(replace(k, column=names[k.column]) for k in top.order):
                # Restrict a legal global tie order to this arm to realize its
                # prefix. Every discarded row has at least K local predecessors.
                redundant.add(local.id)
    return redundant


def _selector_payloads_total(validated):
    """Discharge conservative partial markers before changing a selector."""
    snapshot = validated.snapshot
    if snapshot.plan.subplans or any(isinstance(n, LateralApply) for n in snapshot.plan.nodes):
        return False
    for expr in snapshot_expressions(snapshot):
        # A reviewed native UDF is total on its typed arguments. Check
        # those recursively and keep its identity in the shared signature.
        if (expr.kind in {"checked_concat", "opaque_double"}
                or expr.kind == "opaque" and not _total_probe_expression(expr, native_udfs=True)
                or expr.kind == "stable_pickle" and expr.source_type in STRING_TYPES
                or expr.kind == "text_call" and expr.fingerprint not in {
                    "Size", "Substring", "StringContains", "EndsWith", "StartsWith", "ParseDate", "ParseTimestamp",
                    *TOTAL_TEXT_PREDICATES, *TEXT_CONVERSIONS}):
            return False
    if any(p.error_on_null or p.require_total or p.require_at_most_one is not None
           for n in snapshot.plan.nodes if isinstance(n, Project) for p in n.columns):
        from .split_aggregate import split_unwraps_total
        return split_unwraps_total(validated)
    return True


def _signature(context, intern, *, abstract_body=None, abstract_inputs=(), expand_top_sort=False,
               selector_payloads_total=False, preserve_traits=False, product_filters=False):
    """Match operator occurrences by input port, resolving column names at each use.

    A shared producer has one site. Two equal-looking producers have two distinct
    sites, with independent choices of order, peers and aggregate visitation.
    """
    records = []
    # Each input is a proved bag in a caller-specified column order. Keep
    # the proof's pair index distinct from traversal order and field names.
    inputs_by_site = {v.snapshot.plan.root: (i, v.snapshot.plan.output) for i, v in enumerate(abstract_inputs)}
    if len(inputs_by_site) != len(abstract_inputs):
        raise _OutsideProjectionProof
    layouts = []
    seen = {}
    binding_ids = {}
    window_names = {}
    composite_joins = {}
    join_sites = {}
    private_prefixes = private_union_prefixes(context.snapshot.plan, context.nodes) if expand_top_sort else set()
    # A direct one-to-one copy of a live field forwards the original input
    # demand. Keep a map that can fan one partial input out to several lanes.
    partial = set()
    needed = None
    constants = set()
    join_sources = {}

    def live_fields(key):
        nonlocal needed
        if needed is None:
            # Captures have additional demand edges. Keep all their fields.
            captured = (context.snapshot.plan.subplans or context.lateral_closed_inputs
                        or any(isinstance(n, LateralApply) for n in context.nodes.values()))
            needed = context.schemas if captured else _live_fields(context)
        return needed[key]

    def field(key, can_fail=False):
        ident = intern(key)
        if can_fail:
            partial.add(ident)
        return ident

    def order(keys, columns):
        return tuple((columns[k.column], replace(k, column="")) for k in keys)

    def join_field(port, value, present):
        if present and value in constants:
            return value
        result = field(("join field", *port, value), value in partial)
        if present and value not in partial:
            join_sources[result] = port, value
        return result

    def total_expression(head, args):
        # A total function of a single input row can run before or after a
        # join which preserves that row's values. Keep the port even for a
        # self-join. Peeling the ports at the use avoids expanding the input DAG.
        ports = []
        while args and join_sources:
            sources = [join_sources.get(v) for v in args if v not in constants]
            if not sources or sources[0] is None:
                break
            port = sources[0][0]
            if any(s is None or s[0] != port for s in sources[1:]):
                break
            ports.append(port)
            args = tuple(v if v in constants else join_sources[v][1] for v in args)
        result = field(("expression", head, args))
        if head.kind in {"literal", "null", "void", "parameter"} or args and all(v in constants for v in args):
            constants.add(result)
        for port in reversed(ports):
            result = join_field(port, result, True)
        return result

    def scalar(expr, columns):
        if expr.kind == "column":
            if expr != Expr("column", column=expr.column):
                raise _OutsideProjectionProof
            return columns[expr.column]
        if (expr.column is not None or expr.window_input is not None or expr.partition_by is not None
                or expr.order_by is not None or expr.window_name is not None
                or expr.execution_order is not None or expr.window_frame is not None):
            raise _OutsideProjectionProof
        if expr.kind not in PURE_OPERATIONS and expr.kind not in {"opaque", "text_call", "checked_concat"}:
            raise _OutsideProjectionProof
        args = tuple(scalar(arg, columns) for arg in expr.args)
        # Comparing an opaque call in place needs its identity and arguments.
        # Changing the demand on its result would also need a totality contract.
        checked = (expr.kind in {"checked_concat", "opaque", "opaque_double", "text_call"}
                   or (expr.kind == "stable_pickle" and expr.source_type in STRING_TYPES))
        head = replace(expr, args=())
        can_fail = checked or not partial.isdisjoint(args)
        if not can_fail and _total_at_site(head):
            return total_expression(head, args)
        return field(("expression", head, args), can_fail)

    def filter_tests(predicate, scope):
        if not product_filters:
            return (scalar(predicate, scope),)
        # Compare conjunctions only after resolving aliases and join
        # ports. Short-circuiting a partial operand would be observable.
        if not _total_probe_expression(predicate) or not partial.isdisjoint(scope.values()):
            raise _OutsideProjectionProof
        tests = []
        for term in predicate.args if predicate.kind == "and" else (predicate,):
            if term.kind == "eq" and all(a.kind == "column" for a in term.args):
                x, y = term.args
                if scope[x.column] > scope[y.column]:
                    term = replace(term, args=(y, x))
            tests.append(scalar(term, scope))
        return tuple(sorted(tests))

    def window(expr, columns):
        # The input stream, its partition and the peer-order choices belong
        # to this operator. Preserve name sharing and execution order.
        if expr.args or expr.column is not None or expr.result_type in {"Double", "Interval"} or expr.kind in WINDOW_FRAME_KINDS:
            raise _OutsideProjectionProof
        value = columns[expr.window_input] if expr.window_input is not None else None
        partition = tuple(columns[n] for n in expr.partition_by)
        keys = order(expr.order_by or (), columns)
        name = None if expr.window_name is None else window_names.setdefault(expr.window_name, len(window_names))
        constructor = replace(expr, window_input=None, partition_by=None, order_by=None, window_name=None)
        return field(("window", constructor, value, partition, keys, name),
                     value in partial or any(v in partial for v in partition) or any(v in partial for v, _ in keys))

    def subplan_call(subplan, body, inputs, site):
        binding = binding_ids.setdefault(subplan.binding, len(binding_ids))
        captures = {name: inputs[name] for name in subplan.dependencies}
        if subplan is abstract_body:
            # One hole at this consumer. Its row-dependent bag is compared
            # separately for every jointly bound tuple of parameter values.
            spec = ("Boolean body", type(subplan), binding, tuple(captures.items()))
            if isinstance(subplan, InSubplan):
                lookup, result = subplan.lookup, subplan.output
                return (*spec, inputs[lookup.column], lookup.type, lookup.nullable, result.type, result.nullable, subplan.nullable)
            return spec
        stream, inner = body
        spec = (type(subplan), binding, stream, tuple(captures.items()))
        if isinstance(subplan, ScalarSubplan):
            result = subplan.output
            return (*spec, inner[result.column], result.type, result.nullable)
        spec += (subplan.bound_body,)
        predicate, element = None, None
        if subplan.predicate is not None:
            # One scan may supply both rows of a correlated membership test.
            # Inner and outer references always inhabit different row scopes.
            scope = {name: field(("outer value", site, binding, v), v in partial) for name, v in captures.items()}
            scope.update({name: field(("inner value", site, binding, v), v in partial) for name, v in inner.items()})
            predicate = scalar(subplan.predicate, scope)
            if isinstance(subplan, InSubplan) and subplan.element is not None:
                element = scalar(subplan.element, scope)
        if isinstance(subplan, ExistsSubplan):
            return (*spec, predicate)
        if isinstance(subplan, InSubplan):
            lookup, result = subplan.lookup, subplan.output
            selected = ("field", inner[result.column]) if element is None else ("expression", element)
            return (*spec, predicate, inputs[lookup.column], lookup.type, lookup.nullable,
                    selected, result.type, result.nullable, subplan.nullable)
        raise _OutsideProjectionProof

    def visit(key):
        if key in seen:
            return seen[key]
        if key in inputs_by_site:
            # The caller checks every path on which a change of visitation
            # order could be seen. Bind every use to the same proved lane.
            index, names = inputs_by_site[key]
            site = len(records)
            schema = context.schemas[key]
            if (len(names) != len(schema) or set(names) != schema.keys()
                    or tuple(schema[k] for k in names) != abstract_inputs[index].output_schema):
                raise _OutsideProjectionProof
            types = tuple(replace(schema[k], name="") for k in names)
            records.append(("equivalent input", index, types))
            seen[key] = site, {k: field(("input field", index, i)) for i, k in enumerate(names)}
            return seen[key]
        node = context.nodes[key]
        if isinstance(node, Aggregate) and not abstract_inputs and abstract_body is None:
            folded = fold_double_deduplication(node, context)
            if folded is not node:
                layouts.append((Aggregate, node.keys, node.aggregates))
                node = folded
        if (abstract_body is None and not abstract_inputs and _plain_global_count(node)
                and not live_fields(key)
                and _closed_probe_input(node.input, context.nodes, context.subplans_by_consumer)):
            # No consumer uses a count, and evaluating its closed input cannot
            # fail. Preserve multiplicity with the single empty tuple. Keep
            # this producer's site and any other uses of its input separate.
            layouts.append((Aggregate, node.aggregates))
            node = EmptySource(key)
        children = [visit(k) for k in plan_node_inputs(node)]
        ports = tuple(stream for stream, _ in children)
        subplans = context.subplans_by_consumer.get(key, ())
        bodies = [None if sub is abstract_body else visit(sub.root) for sub in subplans]
        site = len(records)
        inputs = children[0][1] if children else {}
        # A scalar body can fail on its second row. Attach each invocation to
        # this consumer even if it appears inside a conditional expression.
        calls = tuple(subplan_call(sub, body, inputs, site) for sub, body in zip(subplans, bodies))
        virtual = {sub.binding: field(("invocation", site, i), True) for i, sub in enumerate(subplans)}
        scope = inputs | virtual if virtual else inputs

        if isinstance(node, EmptySource):
            spec, columns = (), {}
        elif isinstance(node, Scan):
            if not node.can_summarize_as_bag:
                raise _OutsideProjectionProof
            columns = {c.output: field(("field", site, c.source)) for c in node.columns}
            private = {c.output: field(("field", site, c.source)) for c in node.predicate_columns}
            predicate = scalar(node.predicate, columns | private) if node.predicate is not None else None
            # An unlimited logical read visits the same storage rows. Bind
            # every actual use (including the private predicate) by source.
            layouts.append((Scan, node.columns))
            spec = (node.table, node.storage, predicate)
        elif isinstance(node, Project):
            columns, definitions, aliases, evaluation = {}, [], [], []
            computed = {}
            input_can_fail = not partial.isdisjoint(scope.values())
            for p in node.columns:
                expr = p.expression
                if node.logical_window and expr.kind in WINDOW_KINDS:
                    value = window(expr, inputs)
                else:
                    value = scalar(expr, scope)
                count = inputs[p.require_at_most_one] if p.require_at_most_one is not None else None
                checked = p.error_on_null or p.require_total or count is not None
                if expr.kind == "column" and not checked and expr.column not in virtual:
                    columns[p.output] = value
                    aliases.append((p.output, expr.column))
                    if value in partial and p.output in live_fields(key):
                        evaluation.append(("forward", value))
                elif not checked and not input_can_fail and _total_at_site(expr):
                    # The same expression on the same row has the same value.
                    # Dropping or duplicating it cannot raise an error. Field
                    # identities still distinguish both sides of an outer join.
                    columns[p.output] = value
                    aliases.append((p.output, value))
                else:
                    result_type = replace(context.schemas[key][p.output], name="")
                    previous = computed.get((value, result_type))
                    if not checked and value not in partial and previous is not None and _total_at_site(expr):
                        # Both definitions evaluate on this very row at this
                        # Map. Reusing the first leaves all partial lanes and
                        # the Map's evaluation boundary in place.
                        columns[p.output] = previous
                        aliases.append((p.output, value))
                        continue
                    i = len(definitions)
                    columns[p.output] = field(("definition", site, i), checked or value in partial)
                    if not checked and value not in partial:
                        computed[value, result_type] = columns[p.output]
                    definitions.append((value, result_type, p.error_on_null, p.require_total, count))
                    evaluation.append(("define", i))
            layouts.append(tuple(aliases))
            if not definitions and not calls and not node.logical_window and len(evaluation) == len(set(evaluation)):
                seen[key] = ports[0], columns
                return seen[key]
            spec = (node.ordered, node.logical_window, tuple(definitions), tuple(evaluation))
        elif isinstance(node, Filter):
            spec, columns = filter_tests(node.predicate, scope), inputs
        elif isinstance(node, OuterBind):
            spec = (node.dependency, node.type, node.nullable)
            columns = inputs | {node.local_column: field(("formal", site), True)}
        elif isinstance(node, LateralApply):
            domain, body = (c for _, c in children)
            # Each domain row invokes this body with these exact formal
            # parameters. Closed input producers are shared across invocations.
            bindings = tuple((seen[bind][0], domain[name]) for bind, name in node.bindings)
            closed = tuple(seen[k][0] for k in context.lateral_closed_inputs[key])
            spec = (bindings, closed)
            # A same-named domain column wins in the result of a dependent join.
            columns = {name: field(("apply field", site, side, v), v in partial)
                       for side, source in enumerate((body, domain)) for name, v in source.items()}
        elif isinstance(node, Limit):
            spec, columns = (node.phase, node.count, node.offset, node.ensure_at_most_one), inputs
        elif isinstance(node, Sort):
            keys = order(node.order, inputs)
            # A TopSort can evaluate payloads on rows discarded by a later
            # LIMIT. Keep that boundary for a potentially failing payload.
            # A separate proof can establish coverage of its arguments.
            if (expand_top_sort and node.phase == "undefined" and node.limit is not None
                    and (partial.isdisjoint(inputs.values()) or selector_payloads_total)):
                if key in private_prefixes:
                    seen[key] = children[0]
                    return seen[key]
                # The logical row kernel sorts the input, then takes an
                # ordered prefix. Only the complete prefix can be shared.
                records.append((Sort, ports, (node.phase, None, keys)))
                records.append((Limit, (site,), (node.phase, node.limit, None, False)))
                seen[key] = site + 1, inputs
                return seen[key]
            spec, columns = (node.phase, node.limit, keys), inputs
        elif isinstance(node, MarkJoin):
            left, right = (c for _, c in children)
            # Group equality selects eligible rows. A NULL comparison in
            # the mark tuple can make IN unknown, so keep the two lists
            # separate, including each key's null mode and input port.
            spec = tuple(tuple((left[k.left], right[k.right], replace(k, left="", right="")) for k in keys)
                         for keys in (node.keys, node.mark_keys))
            checked = any(a in partial or b in partial for keys in spec for a, b, _ in keys)
            columns = left | {node.output: field(("mark", site), checked)}
        elif isinstance(node, Join):
            join_sites[key] = site
            left, right = (c for _, c in children)
            # Even a shared scan supplies independent left and right row
            # occurrences. Outer joins can NULL-extend one of these copies.
            payloads = shape(node.kind).payloads
            sides = [
                {name: join_field((site, side), value, payloads[side] is Payload.PRESENT)
                 for name, value in source.items()}
                for side, source in enumerate((left, right))
            ]
            keys = tuple((left[k.left], right[k.right], replace(k, left="", right="")) for k in node.keys)
            combined = sides[0] | sides[1]
            spec = (node.kind, keys, scalar(node.predicate, combined))
            if node.kind == "inner" and len(keys) > 1:
                composite_joins[site] = key
            if payloads[1] is Payload.ABSENT:
                columns = sides[0]
            elif payloads[0] is Payload.ABSENT:
                columns = sides[1]
            else:
                columns = combined
        elif isinstance(node, Aggregate):
            keys = tuple(inputs[name] for name in node.keys)
            columns = {} if node.distinct_all else {
                name: field(("group key", site, i), keys[i] in partial) for i, name in enumerate(node.keys)}
            traits, reductions = [], {}
            for trait in node.aggregates:
                argument = inputs[trait.input]
                descriptor = (argument, replace(trait, input="", output=""))
                # Ordinary logical accumulators in this group receive the same
                # rows in the same order. Even a rounded AVG or Welford update
                # therefore produces the same bits at both output aliases.
                reusable = (not preserve_traits and node.phase == "undefined" and not node.distinct_all
                            and not trait.distinct and not trait.unwrap and argument not in partial
                            and not (trait.binary64_reduction and trait.function in {"min", "max"})
                            and trait.function in {"count", "min", "max", "sum", "avg", "stddev_samp"})
                index = reductions.get(descriptor) if reusable else None
                if index is None:
                    index = len(traits)
                    traits.append(descriptor)
                    if reusable:
                        reductions[descriptor] = index
                columns[trait.output] = field(("aggregate", site, index), argument in partial)
            if len(traits) != len(node.aggregates):
                layouts.append(tuple(columns.values()))
            spec = (node.phase, node.distinct_all, keys, tuple(traits))
        elif isinstance(node, UnionAll):
            spec, columns = (node.ordered,), {}
            for i, name in enumerate(node.output):
                values = tuple(c[arm.columns[i]] for arm, (_, c) in zip(node.inputs, children))
                columns[name] = field(("union field", site, values), not partial.isdisjoint(values))
        else:
            raise _OutsideProjectionProof

        records.append((type(node), ports, ("with subplans", calls, spec) if calls else spec))
        seen[key] = site, columns
        return seen[key]

    stream, columns = visit(context.snapshot.plan.root)
    expected = {abstract_body.binding} if abstract_body is not None else {s.binding for s in context.snapshot.plan.subplans}
    if abstract_inputs:
        if not inputs_by_site.keys() <= seen.keys():
            raise _OutsideProjectionProof
        expected = set()  # All subquery invocations must be inside the proved input.
    if binding_ids.keys() != expected:
        raise _OutsideProjectionProof
    outputs = tuple(columns[n] for n in context.snapshot.plan.output)
    if composite_joins and not partial and not context.snapshot.plan.subplans and not expand_top_sort:
        hidden = _order_hidden_by_sort(context)
        for site, key in composite_joins.items():
            if key in hidden:
                op, ports, (kind, keys, predicate) = records[site]
                # Hashing the same conjunction in another key order can change
                # the visitation. Only forget it behind the checked full sort.
                records[site] = (op, ports, (kind, "unordered conjunction", tuple(sorted(keys)), predicate))
    # A pass-through map can hide a direct scan or change the projected
    # key used to compact a later join. Match the orientation at every
    # site where some consumer can observe it. Synthetic products have
    # already checked both original orders.
    visits = {}
    if join_sites and not product_filters:
        bags = {} if context.logical_result_ordered() else bag_observed_nodes(context, context.nodes)
        relevant = {name: site for name, site in join_sites.items() if not bags.get(name)}
        if relevant:
            for name, change in traversal_changes(context).items():
                if name in relevant:
                    if change is None:
                        raise _OutsideProjectionProof
                    visits[relevant[name]] = change
    return (records, stream, outputs, visits), layouts


def same_boolean_enclosure(left, right, left_body, right_body):
    """Match consumer sites, virtual values and all outer operators around one body."""
    return same_enclosure(left, right, bodies=(left_body, right_body))


def same_enclosure(left, right, *, bodies=(None, None), inputs=((), ())):
    """Compare the streams assuming equivalent bodies or paired, validated input plans.

    The caller must prove equality in each pair's output order and justify
    any change of visitation. Each input must expose its entire typed row.
    """
    if (left.snapshot.tables != right.snapshot.tables or left.snapshot.semantic_mode != right.snapshot.semantic_mode
            or left.snapshot.unordered_result != right.snapshot.unordered_result
            or left.snapshot.plan.output != right.snapshot.plan.output):
        return False
    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    try:
        first, _ = _signature(left, intern, abstract_body=bodies[0], abstract_inputs=inputs[0])
        second, _ = _signature(right, intern, abstract_body=bodies[1], abstract_inputs=inputs[1])
        return first == second
    except (_OutsideProjectionProof, KeyError, RecursionError):
        return False


def projected_observation(before, after, *, require_layout_change=True, expand_top_sort=False,
                          preserve_traits=False, product_filters=False):
    """Return the common observation when projected field computations match at their uses."""
    left, right = before.snapshot, after.snapshot
    if (left.stage_graph is not None or right.stage_graph is not None
            or left.tables != right.tables or left.semantic_mode != right.semantic_mode
            or left.unordered_result != right.unordered_result or before.output_schema != after.output_schema
            or (require_layout_change and left.plan == right.plan)):
        return None
    if expand_top_sort:
        def top_count(plan):
            return sum(isinstance(n, Sort) and n.phase == "undefined" and n.limit is not None for n in plan.nodes)

        if top_count(left.plan) == top_count(right.plan):
            return None
    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    try:
        context = analyze_validated(before)
        first, left_layout = _signature(context, intern, expand_top_sort=expand_top_sort,
                                        preserve_traits=preserve_traits, product_filters=product_filters,
                                        selector_payloads_total=expand_top_sort and _selector_payloads_total(before))
        second, right_layout = _signature(analyze_validated(after), intern, expand_top_sort=expand_top_sort,
                                          preserve_traits=preserve_traits, product_filters=product_filters,
                                          selector_payloads_total=expand_top_sort and _selector_payloads_total(after))
        if first == second and (not require_layout_change or left_layout != right_layout):
            return "sequence" if context.logical_result_ordered() else "bag"
    except (_OutsideProjectionProof, AnalysisError, KeyError, RecursionError):
        pass
    return None


def _flatten_private_unions(validated):
    """Compose the column maps of single-use, unordered logical UNION ALL ports."""
    snapshot, plan = validated.snapshot, validated.snapshot.plan
    unions = {n.id: n for n in plan.nodes if isinstance(n, UnionAll) and not n.ordered}
    if len(unions) < 2 or snapshot.stage_graph is not None or plan.subplans:
        return validated
    uses = Counter(child for n in plan.nodes for child in plan_node_inputs(n))
    # Count edges, including two ports of the same parent. Never clone a
    # shared choice. Require a permutation to preserve every demand lane.
    private = {a.node for n in unions.values() for a in n.inputs
               if a.node in unions and uses[a.node] == 1
               and Counter(a.columns) == Counter(unions[a.node].output)}
    if not private:
        return validated
    for node in plan.nodes:
        if isinstance(node, Project):
            if not _pure_project(node, _total_at_site):
                return validated
        elif isinstance(node, Aggregate):
            if node.phase != "undefined" or any(t.unwrap for t in node.aggregates):
                return validated
        elif not isinstance(node, (EmptySource, Scan, Filter, Join, UnionAll)):
            return validated
    if any(not _total_at_site(replace(e, args=())) for e in snapshot_expressions(snapshot)):
        return validated

    def flatten(node):
        if node.id not in unions:
            return node
        # The logical row kernel appends unordered arms in port order.
        # Ordered unions can choose a fresh permutation at a bag input.
        pending = list(reversed(node.inputs))
        arms = []
        while pending:
            arm = pending.pop()
            if arm.node not in private:
                arms.append(arm)
                continue
            child = unions[arm.node]
            positions = {name: i for i, name in enumerate(child.output)}
            for source in reversed(child.inputs):
                columns = tuple(source.columns[positions[k]] for k in arm.columns)
                pending.append(replace(source, columns=columns))
        return replace(node, inputs=tuple(arms))

    nodes = tuple(flatten(n) for n in plan.nodes if n.id not in private)
    return ValidatedPlan(replace(snapshot, plan=replace(plan, nodes=nodes)))


def reassociated_union_observation(before, after):
    """Compare every use of the same concatenated visits, including rounded reductions."""
    try:
        left, right = _flatten_private_unions(before), _flatten_private_unions(after)
        if left is before and right is after:
            return None
        return projected_observation(left, right, require_layout_change=False, preserve_traits=True)
    except (AnalysisError, SnapshotError, RecursionError):
        return None


def common_result_maps(before, after, row_bound, limit):
    """Prove the full bag supplied to identical rowwise result expressions."""
    left, right = before.snapshot, after.snapshot
    if (left.stage_graph or right.stage_graph or left.plan.subplans or right.plan.subplans
            or left.semantic_mode != right.semantic_mode or left.tables != right.tables
            or left.plan.output != right.plan.output or before.output_schema != after.output_schema):
        return False
    nodes = left.plan.node_map(), right.plan.node_map()
    a, b = nodes[0][left.plan.root], nodes[1][right.plan.root]
    has_call = False
    while isinstance(a, Project) and isinstance(b, Project) and replace(a, id=b.id, input=b.input) == b:
        if a.logical_window or any(c.require_total or c.require_at_most_one is not None or c.error_on_null for c in a.columns):
            return False
        pending = [c.expression for c in a.columns]
        while pending:
            expr = pending.pop()
            if expr.kind in {"opaque", "text_call"}:
                # The two occurrences have the same typed arguments on the
                # same row, including when a native string would overflow.
                has_call = True
            elif expr.kind != "column" and expr.kind not in PURE_OPERATIONS:
                return False
            pending.extend(expr.args)
        a, b = nodes[0][a.input], nodes[1][b.input]
    if (not has_call or before.schemas[a.id] != after.schemas[b.id]
            or not all(_closed_probe_input(k.id, ns, {}) for ns, k in zip(nodes, (a, b)))):
        return False
    # A selector can leave a payload unevaluated. Only use this certificate
    # when all eligible rows fit, regardless of ties or input visitation.
    if limit is not None:
        maximum = input_cardinality_bound(left, a.id, row_bound, before.schemas)
        if maximum is None or maximum > limit:
            return False
    output = tuple(sorted(before.schemas[a.id]))
    cuts = []
    for snap, ns, k in zip((left, right), nodes, (a, b)):
        keep = _plan_descendants(ns, k.id)
        cuts.append(replace(snap, plan=replace(snap.plan, root=k.id, output=output,
                                               nodes=tuple(n for n in snap.plan.nodes if n.id in keep))))
    return proven_observation(*cuts, before_evaluation=True, row_bound=row_bound,
                              schemas=(before.schemas, after.schemas), preserve_scan_order=False) == "bag"
