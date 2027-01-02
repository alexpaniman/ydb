"""Equality of logical operator DAGs modulo projections of total row expressions."""

from collections import Counter
from dataclasses import dataclass, replace

from .aggregate_inputs import fold_double_deduplication
from .aggregate_types import stable_companion
from .analysis import AnalysisError, ValidatedPlan, analyze_validated, closed_single_pick
from .effects import STRUCTURAL_TERMS, preserve_demand
from .evidence import ObservationMatch, Step, step
from .ir import (
    Aggregate, EmptySource, ExistsSubplan, Expr, Filter, FLOAT_ORDER_TAGS, InSubplan, Join, LateralApply, Limit, MarkJoin, OuterBind, Project,
    ScalarSubplan, Scan, SnapshotError, Sort, UnionAll, WINDOW_FRAME_KINDS, WINDOW_KINDS, _closed_probe_input, _plan_descendants,
    _conjuncts, _total_probe_expression, plan_node_inputs, snapshot_expressions,
)
from .join import Payload, shape
from .join_presence import rejecting_parent, required_operand
from .join_traversal import VisitChange, traversal_changes
from .logical_congruence import input_cardinality_bound, proven_observation
from .row_lifting import _pure_project
from .split_aggregate_inputs import split_unwraps_total
from .subquery_rules import bag_observed_nodes
from .types import INTEGER_TYPES, REFLEXIVE_TYPES, STRING_TYPES, TEXT_CONVERSIONS, TOTAL_TEXT_PREDICATES


class _OutsideProjectionProof(Exception):
    pass


def _fixed_sort_column(context, source, name):
    """Every row on this port has the same value for this column.

    Follow exact copies, stopping on any port that can substitute NULL.
    Never add a filter-local fact to the shared expression table.
    """
    while True:
        node = context.nodes[source]
        if isinstance(node, Filter):
            if context.schemas[source][name].type in INTEGER_TYPES:
                for test in _conjuncts(node.predicate):
                    if test.kind != "eq":
                        continue
                    field, value = test.args
                    if field.kind == "literal":
                        field, value = value, field
                    if (field.kind == "column" and field.column == name and value.kind == "literal"
                            and value.result_type in INTEGER_TYPES and not value.nullable):
                        return True
            source = node.input
        elif isinstance(node, Project):
            term = next(c.expression for c in node.columns if c.output == name)
            if term.kind != "column" or term.column not in context.schemas[node.input]:
                return False
            source, name = node.input, term.column
        elif isinstance(node, Join):
            for port, payload in zip((node.left, node.right), shape(node.kind).payloads, strict=True):
                if payload is Payload.PRESENT and name in context.schemas[port]:
                    source = port
                    break
            else:
                return False
        else:
            # A logical aggregate runs once. A flushable combine can
            # emit more than one partial row even with no grouping key.
            return isinstance(node, Aggregate) and node.at_most_one_row_per_task


def _total_at_site(expr):
    # Native Decimal arithmetic returns NULL or an in-band result, including
    # infinity and NaN. Only reuse it when evaluating its operands is total.
    return expr.kind == "void" or _total_probe_expression(expr, decimal_arithmetic=True)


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


def _arm_capacity(context, source, bound):
    """Count groups without needing a stability proof for their values."""
    node = context.nodes[source]
    while isinstance(node, (Project, Filter)):
        node = context.nodes[node.input]
    if isinstance(node, Aggregate) and node.phase == "undefined" and not node.distinct_all:
        if not node.keys:
            return 1
        # A nonempty grouping key emits at most one row per occurrence.
        node = context.nodes[node.input]
    return input_cardinality_bound(context.snapshot, node.id, bound, context.schemas)


def private_union_prefixes(plan, nodes, *, terminal=None, capacity=None) -> dict[str, Step]:
    """Justify removing local prefixes hidden by a global top K on an unordered union."""
    def logical_count(node):
        if isinstance(node, Sort) and node.phase == "undefined":
            cap = node.limit
            if (cap is not None and cap.kind == "literal" and cap.result_type == "Uint64"
                    and type(cap.value) is int and 0 <= cap.value < 1 << 64):
                return cap.value
        return None

    if plan.subplans or any(isinstance(n, LateralApply) for n in plan.nodes):
        # A closed input can be sampled once and reused by several invocations.
        return {}
    uses = Counter(child for node in plan.nodes for child in plan_node_inputs(node))
    uses[plan.root] += 1
    redundant = {}
    for top in plan.nodes if terminal is None else (terminal,):
        count = logical_count(top)
        if count is None:
            continue
        union = nodes[top.input]
        if not isinstance(union, UnionAll) or union.ordered or uses[union.id] != 1:
            continue
        if not top.order or any(k.comparison not in (None, *FLOAT_ORDER_TAGS) for k in top.order):
            continue
        for arm in union.inputs:
            local = nodes[arm.node]
            local_count = logical_count(local)
            if local_count is None or uses[local.id] != 1:
                continue
            names = dict(zip(union.output, arm.columns))
            if local_count >= count and local.order == tuple(replace(k, column=names[k.column]) for k in top.order):
                # Restrict a legal global tie order to this arm to realize its
                # prefix. Every discarded row has at least K local predecessors.
                redundant[local.id] = step("matching_union_prefix", sort=local.id, parent=top.id,
                                           local_limit=local_count, global_limit=count)
            elif capacity is not None and all(k.comparison in (None, *FLOAT_ORDER_TAGS) for k in local.order):
                # The local comparator need not agree if the union receives
                # the entire arm and the outer sort makes a fresh ordering.
                maximum = capacity(local.input)
                if maximum is not None and maximum <= local_count:
                    redundant[local.id] = step("complete_union_arm", sort=local.id, parent=top.id,
                                               local_limit=local_count, maximum_rows=maximum)
    return redundant


def _page_within_prefix(context, top):
    """A sole Skip/Take consumer cannot see past its requested prefix."""
    plan = context.snapshot.plan
    uses = context.parents[top.id]
    if (len(uses) != 1 or plan.subplans or context.lateral_closed_inputs
            or any(isinstance(n, LateralApply) for n in plan.nodes)):
        return False
    page = context.nodes[next(iter(uses))]
    if not isinstance(page, Limit) or page.phase != "undefined" or page.ensure_at_most_one:
        return False
    for expr in (top.limit, page.count, page.offset):
        if expr is not None and (expr.kind != "literal" or expr.result_type != "Uint64" or type(expr.value) is not int):
            return False
    skip = page.offset.value if page.offset else 0
    # Use mathematical addition even at the Uint64 boundary. Every
    # permitted full tie order extends its prefix and vice versa.
    return page.count.value > 0 and top.limit.value >= skip + page.count.value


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
        return split_unwraps_total(validated)
    return True


class _FieldTerms:
    """Identify values and track which demands can fail on this side of the proof.

    The two sides share only the interning function. A producer, a subplan
    invocation and a join port each have a separate identity. Only total
    values can follow aliases across an operator that changes demand.
    """

    def __init__(self, intern, product_filters):
        self.intern = intern
        self.product_filters = product_filters
        self.partial = set()
        self.constants = set()
        self.join_sources = {}
        self.window_names = {}

    def field(self, key, can_fail=False):
        ident = self.intern(key)
        if can_fail:
            self.partial.add(ident)
        return ident

    @staticmethod
    def order(keys, columns):
        return tuple((columns[k.column], replace(k, column="")) for k in keys)

    def join_field(self, port, value, present):
        if present and value in self.constants:
            return value
        result = self.field(("join field", *port, value), value in self.partial)
        if present and value not in self.partial:
            self.join_sources[result] = port, value
        return result

    def total_expression(self, head, args):
        # A total function of a single input row can run before or after a
        # join which preserves that row's values. Keep the port even for a
        # self-join. Peeling the ports at the use avoids expanding the input DAG.
        ports = []
        while args and self.join_sources:
            sources = [self.join_sources.get(v) for v in args if v not in self.constants]
            if not sources or sources[0] is None:
                break
            port = sources[0][0]
            if any(s is None or s[0] != port for s in sources[1:]):
                break
            ports.append(port)
            args = tuple(v if v in self.constants else self.join_sources[v][1] for v in args)
        result = self.field(("expression", head, args))
        if head.kind in {"literal", "null", "void", "parameter"} or args and all(v in self.constants for v in args):
            self.constants.add(result)
        for port in reversed(ports):
            result = self.join_field(port, result, True)
        return result

    def scalar(self, expr, columns):
        if expr.kind == "column":
            if expr != Expr("column", column=expr.column):
                raise _OutsideProjectionProof
            return columns[expr.column]
        if (expr.column is not None or expr.window_input is not None or expr.partition_by is not None
                or expr.order_by is not None or expr.window_name is not None
                or expr.execution_order is not None or expr.window_frame is not None):
            raise _OutsideProjectionProof
        if expr.kind not in STRUCTURAL_TERMS and expr.kind not in {"opaque", "text_call", "checked_concat"}:
            raise _OutsideProjectionProof
        args = tuple(self.scalar(arg, columns) for arg in expr.args)
        # Comparing an opaque call in place needs its identity and arguments.
        # Changing the demand on its result would also need a totality contract.
        checked = preserve_demand(expr)
        head = replace(expr, args=())
        can_fail = checked or not self.partial.isdisjoint(args)
        if not can_fail and _total_at_site(head):
            return self.total_expression(head, args)
        return self.field(("expression", head, args), can_fail)

    def filter_tests(self, predicate, scope):
        if not self.product_filters:
            return (self.scalar(predicate, scope),)
        # Compare conjunctions only after resolving aliases and join
        # ports. Short-circuiting a partial operand would be observable.
        if not _total_probe_expression(predicate) or not self.partial.isdisjoint(scope.values()):
            raise _OutsideProjectionProof
        tests = []
        for term in predicate.args if predicate.kind == "and" else (predicate,):
            if term.kind == "eq" and all(a.kind == "column" for a in term.args):
                x, y = term.args
                if scope[x.column] > scope[y.column]:
                    term = replace(term, args=(y, x))
            tests.append(self.scalar(term, scope))
        return tuple(sorted(tests))

    def window(self, expr, columns):
        # The input stream, its partition and the peer-order choices belong
        # to this operator. Preserve name sharing and execution order.
        if (expr.args or expr.column is not None or expr.result_type in {"Double", "Interval"}
                or expr.kind in WINDOW_FRAME_KINDS):
            raise _OutsideProjectionProof
        value = columns[expr.window_input] if expr.window_input is not None else None
        partition = tuple(columns[n] for n in expr.partition_by)
        keys = self.order(expr.order_by or (), columns)
        name = None if expr.window_name is None else self.window_names.setdefault(expr.window_name, len(self.window_names))
        constructor = replace(expr, window_input=None, partition_by=None, order_by=None, window_name=None)
        can_fail = (value in self.partial or not self.partial.isdisjoint(partition)
                    or any(v in self.partial for v, _ in keys))
        return self.field(("window", constructor, value, partition, keys, name), can_fail)


@dataclass(frozen=True, slots=True)
class _Consumer:
    """The input fields, effects and identity visible at one use site."""

    site: int
    ports: tuple[int, ...]
    inputs: dict[str, int]
    calls: tuple
    virtual: dict[str, int]

    @property
    def scope(self):
        return self.inputs | self.virtual if self.virtual else self.inputs


@dataclass(frozen=True, slots=True)
class _Layout:
    """Original choices erased from the consumer signature."""

    projections: tuple
    required_keys: tuple[str, ...]
    rejected_keys: tuple[str, ...]
    prefixes: tuple[Step, ...]
    constant_sort_keys: tuple[str, ...]

    def checks(self, other):
        for side, layout in (("before", self), ("after", other)):
            if layout.prefixes:
                yield step("private_union_prefixes", layout.prefixes, side=side)
        if self.required_keys or other.required_keys:
            yield step("required_join_keys", before=self.required_keys, after=other.required_keys)
        if self.rejected_keys or other.rejected_keys:
            yield step("rejected_null_pairs", before=self.rejected_keys, after=other.rejected_keys)
        if self.constant_sort_keys or other.constant_sort_keys:
            yield step("constant_sort_keys", before=self.constant_sort_keys, after=other.constant_sort_keys)


@dataclass(frozen=True, slots=True)
class _Graph:
    operators: tuple
    root: int
    outputs: tuple[int, ...]
    visits: frozenset[tuple[int, VisitChange]]

    def keys_may_explain(self, other):
        """A different key mode can affect only the operator records."""
        return (self.root == other.root and self.outputs == other.outputs and self.visits == other.visits
                and len(self.operators) == len(other.operators) and self.operators != other.operators)


class _Signature:
    """Compare operator occurrences in dependency order, preserving DAG sharing."""

    def __init__(self, context, intern, *, abstract_body, abstract_inputs, prefixes,
                 selector_payloads_total, preserve_traits, product_filters, normalize_keys):
        self.context = context
        self.terms = _FieldTerms(intern, product_filters)
        self.abstract_body = abstract_body
        self.abstract_inputs = abstract_inputs
        self.expand_top_sort = prefixes is not None
        self.selector_payloads_total = selector_payloads_total
        self.preserve_traits = preserve_traits
        self.records = []
        self.layouts = []
        self.normalize_keys = normalize_keys
        self.required_keys = []
        self.rejected_keys = []
        self.constant_sort_keys = []
        self.seen = {}
        self.binding_ids = {}
        self.composite_joins = {}
        self.join_sites = {}
        self.needed = None
        self.private_prefixes = prefixes
        self.removed_prefixes = []
        # Each input is a proved bag in a caller-specified column order. Keep
        # the proof's pair index distinct from traversal order and field names.
        self.inputs_by_site = {v.snapshot.plan.root: (i, v.snapshot.plan.output) for i, v in enumerate(abstract_inputs)}
        if len(self.inputs_by_site) != len(abstract_inputs):
            raise _OutsideProjectionProof

    def live_fields(self, key):
        if self.needed is None:
            self.needed = self.context.demanded_columns()
        return self.needed[key]

    def subplan_call(self, subplan, body, inputs, site):
        binding = self.binding_ids.setdefault(subplan.binding, len(self.binding_ids))
        captures = {name: inputs[name] for name in subplan.dependencies}
        if subplan is self.abstract_body:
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
            scope = {name: self.terms.field(("outer value", site, binding, v), v in self.terms.partial)
                     for name, v in captures.items()}
            scope.update({name: self.terms.field(("inner value", site, binding, v), v in self.terms.partial)
                          for name, v in inner.items()})
            predicate = self.terms.scalar(subplan.predicate, scope)
            if isinstance(subplan, InSubplan) and subplan.element is not None:
                element = self.terms.scalar(subplan.element, scope)
        if isinstance(subplan, ExistsSubplan):
            return (*spec, predicate)
        if isinstance(subplan, InSubplan):
            lookup, result = subplan.lookup, subplan.output
            selected = ("field", inner[result.column]) if element is None else ("expression", element)
            return (*spec, predicate, inputs[lookup.column], lookup.type, lookup.nullable,
                    selected, result.type, result.nullable, subplan.nullable)
        raise _OutsideProjectionProof

    def _equivalent_input(self, key):
        # The caller checks every path on which a change of visitation
        # order could be seen. Bind every use to the same proved lane.
        index, names = self.inputs_by_site[key]
        site = len(self.records)
        schema = self.context.schemas[key]
        # The compared input can expose additional proof columns. Its
        # projection must supply the entire original row, with the exact
        # names and types. Keep positions in the wider tuple at every use.
        proved = self.abstract_inputs[index].output_schema
        if len(set(names)) != len(names) or not schema.items() <= dict(zip(names, proved)).items():
            raise _OutsideProjectionProof
        types = tuple(replace(column, name="") for column in proved)
        self.records.append(("equivalent input", index, types))
        return site, {k: self.terms.field(("input field", index, i)) for i, k in enumerate(names) if k in schema}

    def _canonical_node(self, key):
        node = self.context.nodes[key]
        if isinstance(node, Aggregate) and not self.abstract_inputs and self.abstract_body is None:
            folded = fold_double_deduplication(node, self.context)
            if folded is not node:
                self.layouts.append((Aggregate, node.keys, node.aggregates))
                node = folded
        if (self.abstract_body is None and not self.abstract_inputs and _plain_global_count(node)
                and not self.live_fields(key)
                and _closed_probe_input(node.input, self.context.nodes, self.context.subplans_by_consumer)):
            # No consumer uses a count, and evaluating its closed input cannot
            # fail. Preserve multiplicity with the single empty tuple. Keep
            # this producer's site and any other uses of its input separate.
            self.layouts.append((Aggregate, node.aggregates))
            node = EmptySource(key)
        return node

    def _consumer(self, key, children):
        ports = tuple(stream for stream, _ in children)
        subplans = self.context.subplans_by_consumer.get(key, ())
        bodies = [None if sub is self.abstract_body else self.visit(sub.root) for sub in subplans]
        site = len(self.records)
        inputs = children[0][1] if children else {}
        # A scalar body can fail on its second row. Attach each invocation to
        # this consumer even if it appears inside a conditional expression.
        calls = tuple(self.subplan_call(sub, body, inputs, site) for sub, body in zip(subplans, bodies))
        virtual = {sub.binding: self.terms.field(("invocation", site, i), True) for i, sub in enumerate(subplans)}
        return _Consumer(site, ports, inputs, calls, virtual)

    def _scan(self, node, site):
        if not node.can_summarize_as_bag:
            raise _OutsideProjectionProof
        columns = {c.output: self.terms.field(("field", site, c.source)) for c in node.columns}
        private = {c.output: self.terms.field(("field", site, c.source)) for c in node.predicate_columns}
        predicate = self.terms.scalar(node.predicate, columns | private) if node.predicate is not None else None
        # An unlimited logical read visits the same storage rows. Bind
        # every actual use (including the private predicate) by source.
        self.layouts.append((Scan, node.columns))
        spec = (node.table, node.storage, predicate)
        return spec, columns

    def _project(self, node, consumer):
        """Forward a checked demand or keep its computation at this site."""
        site, inputs, virtual = consumer.site, consumer.inputs, consumer.virtual
        key, scope = node.id, consumer.scope
        columns, definitions, aliases, evaluation = {}, [], [], []
        computed = {}
        input_can_fail = not self.terms.partial.isdisjoint(scope.values())
        for p in node.columns:
            expr = p.expression
            if node.logical_window and expr.kind in WINDOW_KINDS:
                value = self.terms.window(expr, inputs)
            else:
                value = self.terms.scalar(expr, scope)
            count = inputs[p.require_at_most_one] if p.require_at_most_one is not None else None
            checked = p.error_on_null or p.require_total or count is not None
            if expr.kind == "column" and not checked and expr.column not in virtual:
                columns[p.output] = value
                aliases.append((p.output, expr.column))
                if value in self.terms.partial and p.output in self.live_fields(key):
                    evaluation.append(("forward", value))
            elif not checked and not input_can_fail and _total_at_site(expr):
                # The same expression on the same row has the same value.
                # Dropping or duplicating it cannot raise an error. Field
                # identities still distinguish both sides of an outer join.
                columns[p.output] = value
                aliases.append((p.output, value))
            else:
                result_type = replace(self.context.schemas[key][p.output], name="")
                previous = computed.get((value, result_type))
                if not checked and value not in self.terms.partial and previous is not None and _total_at_site(expr):
                    # Both definitions evaluate on this very row at this
                    # Map. Reusing the first leaves all partial lanes and
                    # the Map's evaluation boundary in place.
                    columns[p.output] = previous
                    aliases.append((p.output, value))
                    continue
                i = len(definitions)
                columns[p.output] = self.terms.field(("definition", site, i), checked or value in self.terms.partial)
                if not checked and value not in self.terms.partial:
                    computed[value, result_type] = columns[p.output]
                definitions.append((value, result_type, p.error_on_null, p.require_total, count))
                evaluation.append(("define", i))
        self.layouts.append(tuple(aliases))
        if (not definitions and not consumer.calls and not node.logical_window
                and len(evaluation) == len(set(evaluation))):
            return None, columns  # An alias alone adds no evaluation site.
        spec = (node.ordered, node.logical_window, tuple(definitions), tuple(evaluation))
        return spec, columns

    def _lateral(self, node, children, site):
        key = node.id
        domain, body = (c for _, c in children)
        # Each domain row invokes this body with these exact formal
        # parameters. Closed input producers are shared across invocations.
        bindings = tuple((self.seen[bind][0], domain[name]) for bind, name in node.bindings)
        closed = tuple(self.seen[k][0] for k in self.context.lateral_closed_inputs[key])
        spec = (bindings, closed)
        # A same-named domain column wins in the result of a dependent join.
        columns = {name: self.terms.field(("apply field", site, side, v), v in self.terms.partial)
                   for side, source in enumerate((body, domain)) for name, v in source.items()}
        return spec, columns

    def _mark(self, node, children, site):
        left, right = (c for _, c in children)
        # Group equality selects eligible rows. A NULL comparison in
        # the mark tuple can make IN unknown, so keep the two lists
        # separate, including each key's null mode and input port.
        spec = tuple(tuple((left[k.left], right[k.right], replace(k, left="", right="")) for k in keys)
                     for keys in (node.keys, node.mark_keys))
        checked = any(a in self.terms.partial or b in self.terms.partial for keys in spec for a, b, _ in keys)
        columns = left | {node.output: self.terms.field(("mark", site), checked)}
        return spec, columns

    def _join_key(self, node, index, key, left, right):
        """Only the TRUE set matters for a Join. MarkJoin also observes UNKNOWN."""
        a, b = left[key.left], right[key.right]
        mode = replace(key, left="", right="")
        if (not self.normalize_keys or not key.equal_nulls or key.equal_nan
                or a in self.terms.partial or b in self.terms.partial):
            return a, b, mode
        # Check the immediate inputs, including any earlier NULL padding.
        # Use the original node for traversal, sharing and demand checks.
        lhs = self.context.schemas[node.left][key.left]
        rhs = self.context.schemas[node.right][key.right]
        if lhs.type != rhs.type or lhs.type not in REFLEXIVE_TYPES:
            return a, b, mode
        if required := required_operand(self.context, node, key):
            self.required_keys.append(f"{node.id}[{index}] {required} ({lhs.type})")
        elif parent := rejecting_parent(self.context, node, key):
            self.rejected_keys.append(f"{node.id}[{index}] rejected by {parent}")
        else:
            return a, b, mode
        return a, b, replace(mode, equal_nulls=False)

    def _join(self, node, children, site):
        key = node.id
        self.join_sites[key] = site
        left, right = (c for _, c in children)
        # Even a shared scan supplies independent left and right row
        # occurrences. Outer joins can NULL-extend one of these copies.
        payloads = shape(node.kind).payloads
        sides = [
            {name: self.terms.join_field((site, side), value, payloads[side] is Payload.PRESENT)
             for name, value in source.items()}
            for side, source in enumerate((left, right))
        ]
        keys = tuple(self._join_key(node, i, k, left, right) for i, k in enumerate(node.keys))
        combined = sides[0] | sides[1]
        spec = (node.kind, keys, self.terms.scalar(node.predicate, combined))
        if node.kind == "inner" and len(keys) > 1:
            self.composite_joins[site] = key
        if payloads[1] is Payload.ABSENT:
            columns = sides[0]
        elif payloads[0] is Payload.ABSENT:
            columns = sides[1]
        else:
            columns = combined
        return spec, columns

    def _aggregate(self, node, inputs, site):
        keys = tuple(inputs[name] for name in node.keys)
        columns = {} if node.distinct_all else {
            name: self.terms.field(("group key", site, i), keys[i] in self.terms.partial)
            for i, name in enumerate(node.keys)
        }
        traits, reductions = [], {}
        for trait in node.aggregates:
            argument = inputs[trait.input]
            descriptor = (argument, replace(trait, input="", output=""))
            # Ordinary logical accumulators in this group receive the same
            # rows in the same order. Even a rounded AVG or Welford update
            # therefore produces the same bits at both output aliases.
            reusable = (not self.preserve_traits and node.phase == "undefined" and not node.distinct_all
                        and not trait.distinct and not trait.unwrap and argument not in self.terms.partial
                        and not (trait.floating_reduction and trait.function in {"min", "max"})
                        and trait.function in {"count", "min", "max", "sum", "avg", "stddev_samp"})
            if (reusable and (stable_companion(trait) or trait.integral_average)
                    and trait.output not in self.live_fields(node.id)):
                # This lane is total and does not select a visit, flush
                # or representative. Keep a distinct term for aliases
                # forwarded through dead columns. All other uses, even
                # a sort key on a second branch, keep the full reduction.
                columns[trait.output] = self.terms.field(("unused accumulator", site, descriptor))
                continue
            index = reductions.get(descriptor) if reusable else None
            if index is None:
                index = len(traits)
                traits.append(descriptor)
                if reusable:
                    reductions[descriptor] = index
            columns[trait.output] = self.terms.field(("aggregate", site, index), argument in self.terms.partial)
        if len(traits) != len(node.aggregates):
            self.layouts.append(tuple(columns.values()))
        spec = (node.phase, node.distinct_all, keys, tuple(traits))
        return spec, columns

    def _union(self, node, children, site):
        spec, columns = (node.ordered,), {}
        for i, name in enumerate(node.output):
            values = tuple(c[arm.columns[i]] for arm, (_, c) in zip(node.inputs, children))
            columns[name] = self.terms.field(("union field", site, values), not self.terms.partial.isdisjoint(values))
        return spec, columns

    def _sort(self, node, consumer):
        inputs, ports, site = consumer.inputs, consumer.ports, consumer.site
        keys = self.terms.order(node.order, inputs)
        # A constant on this input ties on every pair. Keep the key and
        # comparator, including its position among the nonconstant keys.
        snapshot = self.context.snapshot
        trace = not self.abstract_inputs and not snapshot.plan.subplans and snapshot.stage_graph is None
        fixed = [k.column for k in node.order if inputs[k.column] in self.terms.constants
                 or (trace and _fixed_sort_column(self.context, node.input, k.column))]
        if fixed:
            self.constant_sort_keys.extend(f"{node.id}.{column}" for column in fixed)
            self.layouts.append((Sort, keys))
            tied = {inputs[k] for k in fixed}
            keys = tuple((v, replace(k, ascending=True, nulls_first=True) if v in tied else k)
                         for v, k in keys)
        if (node.phase == "undefined" and node.limit is None and not self.abstract_inputs
                and not self.context.snapshot.plan.subplans and not self.terms.partial
                and closed_single_pick(node.input, self.context.nodes, self.context.subplans_by_consumer) is not None):
            # Only the complete sort disappears. Its input port still points
            # to the original selection, even across multiple UNION ALL arms.
            self.layouts.append((Sort, keys))
            return ports[0], inputs
        # A TopSort can evaluate payloads on rows discarded by a later
        # Limit. Keep the boundary unless their evaluation is total.
        if (self.expand_top_sort and node.phase == "undefined" and node.limit is not None
                and (self.terms.partial.isdisjoint(inputs.values()) or self.selector_payloads_total)):
            if node.id in self.private_prefixes:
                self.removed_prefixes.append(self.private_prefixes[node.id])
                return ports[0], inputs
            self.records.append((Sort, ports, (node.phase, None, keys)))
            if _page_within_prefix(self.context, node):
                return site, inputs
            # Only the complete prefix can be shared.
            self.records.append((Limit, (site,), (node.phase, node.limit, None, False)))
            return site + 1, inputs
        return self._record(node, consumer, (node.phase, node.limit, keys), inputs)

    def _record(self, node, consumer, spec, columns):
        if consumer.calls:
            spec = ("with subplans", consumer.calls, spec)
        self.records.append((type(node), consumer.ports, spec))
        return consumer.site, columns

    def _operator(self, node, children, consumer):
        site, inputs = consumer.site, consumer.inputs
        if isinstance(node, EmptySource):
            spec, columns = (), {}
        elif isinstance(node, Scan):
            spec, columns = self._scan(node, site)
        elif isinstance(node, Project):
            spec, columns = self._project(node, consumer)
            if spec is None:
                return consumer.ports[0], columns
        elif isinstance(node, Filter):
            spec, columns = self.terms.filter_tests(node.predicate, consumer.scope), inputs
        elif isinstance(node, OuterBind):
            spec = (node.dependency, node.type, node.nullable)
            columns = inputs | {node.local_column: self.terms.field(("formal", site), True)}
        elif isinstance(node, LateralApply):
            spec, columns = self._lateral(node, children, site)
        elif isinstance(node, Limit):
            spec, columns = (node.phase, node.count, node.offset, node.ensure_at_most_one), inputs
        elif isinstance(node, Sort):
            return self._sort(node, consumer)
        elif isinstance(node, MarkJoin):
            spec, columns = self._mark(node, children, site)
        elif isinstance(node, Join):
            spec, columns = self._join(node, children, site)
        elif isinstance(node, Aggregate):
            spec, columns = self._aggregate(node, inputs, site)
        elif isinstance(node, UnionAll):
            spec, columns = self._union(node, children, site)
        else:
            raise _OutsideProjectionProof
        return self._record(node, consumer, spec, columns)

    def visit(self, key):
        if key not in self.seen:
            if key in self.inputs_by_site:
                self.seen[key] = self._equivalent_input(key)
            else:
                node = self._canonical_node(key)
                children = [self.visit(k) for k in plan_node_inputs(node)]
                self.seen[key] = self._operator(node, children, self._consumer(key, children))
        return self.seen[key]

    def _bindings(self):
        expected = ({self.abstract_body.binding} if self.abstract_body is not None
                    else {s.binding for s in self.context.snapshot.plan.subplans})
        if self.abstract_inputs:
            if not self.inputs_by_site.keys() <= self.seen.keys():
                raise _OutsideProjectionProof
            expected = set()  # All subquery invocations must be inside the proved input.
        if self.binding_ids.keys() != expected:
            raise _OutsideProjectionProof

    def _join_order(self):
        if (self.composite_joins and not self.terms.partial and not self.context.snapshot.plan.subplans
                and not self.expand_top_sort):
            hidden = _order_hidden_by_sort(self.context)
            for site, key in self.composite_joins.items():
                if key in hidden:
                    op, ports, (kind, keys, predicate) = self.records[site]
                    # Hashing the same conjunction in another key order can change
                    # the visitation. Only forget it behind the checked full sort.
                    # The same fields can be compared under different
                    # NULL policies. Compare the multiset without imposing
                    # an order on the comparison descriptors.
                    modes = frozenset(Counter(keys).items())
                    self.records[site] = (op, ports, (kind, "unordered conjunction", modes, predicate))
        # A pass-through map can hide a direct scan or change the projected
        # key used to compact a later join. Match the orientation at every
        # site where some consumer can observe it. Synthetic products have
        # already checked both original orders.
        visits = {}
        if self.join_sites and not self.terms.product_filters:
            bags = {} if self.context.logical_result_ordered() else bag_observed_nodes(self.context, self.context.nodes)
            relevant = {name: site for name, site in self.join_sites.items() if not bags.get(name)}
            if relevant:
                for name, change in traversal_changes(self.context).items():
                    if name in relevant:
                        if change is None:
                            raise _OutsideProjectionProof
                        visits[relevant[name]] = change
        return visits

    def build(self):
        plan = self.context.snapshot.plan
        stream, columns = self.visit(plan.root)
        self._bindings()
        outputs = tuple(columns[n] for n in plan.output)
        visits = self._join_order()
        layout = _Layout(tuple(self.layouts), tuple(self.required_keys), tuple(self.rejected_keys),
                         tuple(self.removed_prefixes), tuple(self.constant_sort_keys))
        return _Graph(tuple(self.records), stream, outputs, frozenset(visits.items())), layout


def _signature(context, intern, *, abstract_body=None, abstract_inputs=(), prefixes=None,
               selector_payloads_total=False, preserve_traits=False, product_filters=False, normalize_keys=False):
    """Match operator occurrences by input port, resolving column names at each use.

    A shared producer has one site. Two equal-looking producers have two distinct
    sites, with independent choices of order, peers and aggregate visitation.
    """
    return _Signature(
        context, intern, abstract_body=abstract_body, abstract_inputs=abstract_inputs,
        prefixes=prefixes, selector_payloads_total=selector_payloads_total,
        preserve_traits=preserve_traits, product_filters=product_filters, normalize_keys=normalize_keys,
    ).build()


def same_boolean_enclosure(left, right, left_body, right_body):
    """Match consumer sites, virtual values and all outer operators around one body."""
    return same_enclosure(left, right, bodies=(left_body, right_body))


def same_enclosure(left, right, *, bodies=(None, None), inputs=((), ())):
    """Compare the streams assuming equivalent bodies or paired, validated input plans.

    The caller must prove equality in each pair's output order and justify
    any change of visitation. Each proved input must project to its entire
    original typed row by name. Its extra columns have no consumer.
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


def projected_observation(before, after, **options) -> str | None:
    match = projection_match(before, after, **options)
    return match.observation if match else None


def projection_match(before, after, *, require_layout_change=True, expand_top_sort=False, row_bound=None,
                     preserve_traits=False, product_filters=False) -> ObservationMatch | None:
    """Match projected field computations at their uses and preserve observable traversal."""
    left, right = before.snapshot, after.snapshot
    if (left.stage_graph is not None or right.stage_graph is not None
            or left.tables != right.tables or left.semantic_mode != right.semantic_mode
            or left.unordered_result != right.unordered_result or before.output_schema != after.output_schema
            or (require_layout_change and left.plan == right.plan)):
        return None
    if expand_top_sort:
        def top_count(plan):
            return sum(isinstance(n, Sort) and n.phase == "undefined" and n.limit is not None for n in plan.nodes)

        a, b = top_count(left.plan), top_count(right.plan)
        if a == b and (a < 2 or row_bound is None):
            return None
    identifiers = {}

    def intern(key):
        return identifiers.setdefault(key, len(identifiers))

    try:
        context = analyze_validated(before)
        other = analyze_validated(after)

        def signature(plan, validated, *, normalize=False):
            prefixes = None
            if expand_top_sort:
                def capacity(source):
                    return _arm_capacity(plan, source, row_bound)

                prefixes = private_union_prefixes(plan.snapshot.plan, plan.nodes,
                                                  capacity=capacity if row_bound is not None else None)
            return _signature(plan, intern, prefixes=prefixes, normalize_keys=normalize,
                              preserve_traits=preserve_traits, product_filters=product_filters,
                              selector_payloads_total=expand_top_sort and _selector_payloads_total(validated))

        first, left_layout = signature(context, before)
        second, right_layout = signature(other, after)
        # Facts can be easier to derive on one side of an otherwise
        # identical projection. Preserve an exact match first.
        if (not product_filters and first.keys_may_explain(second)
                and any(isinstance(n, Join) and any(k.equal_nulls for k in n.keys)
                        for plan in (left.plan, right.plan) for n in plan.nodes)):
            first, left_layout = signature(context, before, normalize=True)
            second, right_layout = signature(other, after, normalize=True)
        if first == second and (not require_layout_change or left_layout != right_layout):
            check = step("equal_consumer_signatures", tuple(left_layout.checks(right_layout)),
                         operator_sites=len(first.operators), output_terms=len(first.outputs),
                         join_traversals=len(first.visits), layout_changed=left_layout != right_layout,
                         expanded_top_sort=expand_top_sort)
            return ObservationMatch("sequence" if context.logical_result_ordered() else "bag", check)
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
            elif expr.kind != "column" and expr.kind not in STRUCTURAL_TERMS:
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
