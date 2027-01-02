"""What may a proof change about the evaluation of a well-typed expression?

These are *local* facts. The type checker resolves overloads and exact optionality.
A scalar term in a signature keeps its operation, type, flags and argument
identities. Moving, skipping or merging an evaluation needs a stronger fact:
every reachable descendant must be repeatable and total in that context.
Operator checks such as Unwrap, scalar cardinality and scan errors are separate.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from types import MappingProxyType

from . import decimal
from .model import (
    DECIMAL_KEY_ORDERS, DOUBLE_UNARY, NATIVE_UDF_FINGERPRINT_PREFIX, WINDOW_KINDS,
    Aggregate, EmptySource, Expr, Filter, Join, Limit, Project, Scan, Sort, UnionAll, _plan_descendants,
)
from .operations import ARITHMETIC, COMPARISONS, OPERATIONS, TEXT_ARITIES
from .types import (
    BIT_OPERATIONS, INTEGER_TYPES, SCALAR_EXTREMA, STRING_TYPES, TEMPORAL_CASTS, TEMPORAL_UNARY,
    TEXT_CONVERSIONS, TOTAL_TEXT_PREDICATES, UNICODE_CASE, UNICODE_TEXT, UTC_TYPES,
)


def decimal_excludes_nan(term: Expr) -> bool:
    """A present result can be infinite even though it cannot be NaN."""
    return (term.kind == "cast_decimal" and term.source_type in INTEGER_TYPES
            or term.kind == "literal" and isinstance(term.value, decimal.Literal) and term.value.kind != decimal.NAN_KIND)


class Evaluation(Enum):
    INPUT = "binding or value"
    SCALAR = "row expression"
    BOOLEAN = "three-valued fold"
    BRANCH = "selected branch"
    WINDOW = "partition and order"
    CALL = "typed call"


class Nulls(Enum):
    INPUT = "input declaration"
    NEVER = "required"
    PROPAGATE = "propagate"
    SQL = "three-valued logic"
    COMPARISON = "required if null-safe"
    MEMBERSHIP = "lookup and list mode"
    BRANCH = "branch and condition"
    PRESENT = "branch result"
    OVERLOAD = "type-specific"
    PARTIAL = "may return NULL"
    CONTRACT = "call signature"


class Failure(Enum):
    TOTAL = "no local error"
    SIZE = "byte bound"
    CONTRACT = "call contract"
    WINDOW = "window checks"
    NAMED = "see named call"


class Repeatability(Enum):
    VALUE = "same inputs"
    FUNCTION = "same function and inputs"
    CONTEXT = "preserve evaluation site"
    WINDOW = "same partition and schedule"


class Probe(Enum):
    """Sufficient conditions for reuse inside a closed, repeatable bag."""

    NONE = "decline"
    ALWAYS = "admit"
    INTEGER = "integer result"
    ARITHMETIC = "integer or enabled Decimal"
    UTC = "UTC result"
    UDF = "reviewed total UDF"
    NAMED = "see named call"


@dataclass(frozen=True, slots=True)
class Effects:
    nulls: Nulls
    evaluation: Evaluation = Evaluation.SCALAR
    failure: Failure = Failure.TOTAL
    repeatability: Repeatability = Repeatability.VALUE
    probe: Probe = Probe.NONE
    # True only for the shared structural term grammar. Columns, windows,
    # text and opaque calls have dedicated, context-dependent admission.
    structural: bool = True

    def __post_init__(self):
        if self.probe not in {Probe.NONE, Probe.NAMED, Probe.UDF} and (
            self.failure is not Failure.TOTAL or self.repeatability is not Repeatability.VALUE
        ):
            raise ValueError("unconditional probe reuse requires a total repeatable value")
        if self.probe is Probe.UDF and self.repeatability is not Repeatability.FUNCTION:
            raise ValueError("UDF reuse must preserve function identity")


def _registry(expected, groups):
    entries = {}
    for kinds, facts in groups:
        for kind in sorted(kinds):
            if kind in entries:
                raise ValueError(f"duplicate effect rule for {kind!r}")
            entries[kind] = facts
    if entries.keys() != expected.keys():
        raise ValueError(f"effect rules and grammar disagree: {sorted(entries.keys() ^ expected.keys())}")
    return MappingProxyType(entries)


# Review the proof permissions alongside the scalar grammar. The default probe
# policy declines even some total expressions whose semantics need more context.
EFFECTS = _registry(OPERATIONS, (
    ({"product"}, Effects(Nulls.NEVER, probe=Probe.ALWAYS)),
    ({"column"}, Effects(Nulls.INPUT, Evaluation.INPUT, probe=Probe.ALWAYS, structural=False)),
    ({"literal", "null", "void", "parameter", "bound"}, Effects(Nulls.INPUT, Evaluation.INPUT, probe=Probe.ALWAYS)),
    ({"and", "or"}, Effects(Nulls.SQL, Evaluation.BOOLEAN, probe=Probe.ALWAYS)),
    ({"not", "in"}, Effects(Nulls.PROPAGATE, probe=Probe.ALWAYS)),
    ({"exists"}, Effects(Nulls.NEVER, probe=Probe.ALWAYS)),
    (DECIMAL_KEY_ORDERS, Effects(Nulls.NEVER, probe=Probe.ALWAYS, structural=False)),
    (COMPARISONS, Effects(Nulls.COMPARISON, probe=Probe.ALWAYS)),
    ({"in_parameter"}, Effects(Nulls.MEMBERSHIP, structural=False)),
    ({"if"}, Effects(Nulls.BRANCH, Evaluation.BRANCH, probe=Probe.ALWAYS)),
    ({"if_present"}, Effects(Nulls.PRESENT, Evaluation.BRANCH, probe=Probe.ALWAYS)),
    (ARITHMETIC, Effects(Nulls.OVERLOAD, probe=Probe.ARITHMETIC)),
    ({"cast_decimal"}, Effects(Nulls.PROPAGATE, probe=Probe.ALWAYS)),
    ({"widen_integral", "wrap_integral"}, Effects(Nulls.PROPAGATE, probe=Probe.INTEGER)),
    ({"cast_integral", "decimal_to_int", "temporal_to_int"}, Effects(Nulls.PARTIAL, probe=Probe.INTEGER)),
    ({"int_to_utc"}, Effects(Nulls.PARTIAL, probe=Probe.UTC)),
    # A range failure produces a SQL NULL. Reuse of these expressions on
    # the same input cannot change whether a correlated probe succeeds.
    (TEMPORAL_CASTS.keys(), Effects(Nulls.OVERLOAD, probe=Probe.ALWAYS)),
    (TEMPORAL_UNARY - {"int_to_utc", "temporal_to_int", *TEMPORAL_CASTS}, Effects(Nulls.OVERLOAD)),
    ({"utf8_bytes", "cast_double", "cast_float"}, Effects(Nulls.PROPAGATE, probe=Probe.ALWAYS)),
    ({"integer_abs", "decimal_abs", *DOUBLE_UNARY}, Effects(Nulls.PROPAGATE)),
    ({"double_to_int", "float_to_int"}, Effects(Nulls.PARTIAL, probe=Probe.INTEGER)),
    ({"round_double", *SCALAR_EXTREMA, *BIT_OPERATIONS}, Effects(Nulls.OVERLOAD)),
    ({"stable_pickle"}, Effects(Nulls.NEVER, failure=Failure.SIZE)),
    ({"text_call"}, Effects(Nulls.CONTRACT, Evaluation.CALL, Failure.NAMED, probe=Probe.NAMED, structural=False)),
    (WINDOW_KINDS, Effects(Nulls.OVERLOAD, Evaluation.WINDOW, Failure.WINDOW,
                           Repeatability.WINDOW, structural=False)),
    ({"opaque"}, Effects(Nulls.CONTRACT, Evaluation.CALL, Failure.CONTRACT,
                         Repeatability.FUNCTION, Probe.UDF, structural=False)),
    ({"opaque_double"}, Effects(Nulls.CONTRACT, Evaluation.CALL, Failure.CONTRACT, Repeatability.FUNCTION)),
    ({"checked_concat"}, Effects(Nulls.CONTRACT, Evaluation.CALL, Failure.SIZE,
                                 Repeatability.CONTEXT, structural=False)),
))


def _text(nulls, probe=Probe.NONE, failure=Failure.TOTAL):
    return Effects(nulls, Evaluation.CALL, failure, probe=probe, structural=False)


TEXT_EFFECTS = _registry(TEXT_ARITIES, (
    ({"StartsWith", "EndsWith", "StringContains", *UNICODE_TEXT}, _text(Nulls.PROPAGATE, Probe.ALWAYS)),
    (TOTAL_TEXT_PREDICATES, _text(Nulls.NEVER, Probe.ALWAYS)),
    ({"ParseInteger", "ParseDate", "ParseTimestamp"}, _text(Nulls.PARTIAL, Probe.ALWAYS)),
    (TEXT_CONVERSIONS - {"ParseInteger"}, _text(Nulls.PROPAGATE, Probe.ALWAYS)),
    ({"ValidateUtf8"}, _text(Nulls.PARTIAL)),
    ({"Size", "Substring"}, _text(Nulls.OVERLOAD)),
    ({"Concat", *UNICODE_CASE}, _text(Nulls.PROPAGATE, failure=Failure.SIZE)),
))

STRUCTURAL_TERMS = frozenset(kind for kind, facts in EFFECTS.items() if facts.structural)
TOTAL_TEXT_TERMS = frozenset(name for name, facts in TEXT_EFFECTS.items() if facts.failure is Failure.TOTAL)


def local_effects(term: Expr) -> Effects | None:
    if term.kind == "text_call":
        return TEXT_EFFECTS.get(term.fingerprint)
    return EFFECTS.get(term.kind)


def preserve_demand(term: Expr) -> bool:
    """Even matching signatures must preserve demand on these projection lanes."""
    facts = local_effects(term)
    if facts is None or facts.evaluation is Evaluation.CALL:
        return True
    if term.kind == "stable_pickle":
        return term.source_type in STRING_TYPES
    return facts.failure is not Failure.TOTAL


def _probe_at_site(term, *, decimal_arithmetic, native_udfs):
    facts = local_effects(term)
    if facts is None:
        return False
    policy = facts.probe
    if policy is Probe.ALWAYS:
        return True
    if policy is Probe.INTEGER:
        return term.result_type in INTEGER_TYPES
    if policy is Probe.ARITHMETIC:
        # Integral / and % return NULL on a bad divisor. Decimal arithmetic
        # can produce in-band infinities or NaN. Neither fact authorizes an Unwrap.
        return term.result_type in INTEGER_TYPES or (decimal_arithmetic and decimal.is_type(term.result_type))
    if policy is Probe.UTC:
        return term.result_type in UTC_TYPES
    if policy is Probe.UDF:
        return native_udfs and (term.fingerprint or "").startswith(NATIVE_UDF_FINGERPRINT_PREFIX)
    return False


def total_probe_expression(expression: Expr, *, decimal_arithmetic=False, native_udfs=False) -> bool:
    """Sufficient condition for reuse. Check both branches of a conditional."""
    pending = [expression]
    while pending:
        term = pending.pop()
        if not _probe_at_site(term, decimal_arithmetic=decimal_arithmetic, native_udfs=native_udfs):
            return False
        pending.extend(term.args)
    return True


def total_scan(node) -> bool:
    """A full read with a total row predicate and no possible scan failure."""
    return (isinstance(node, Scan) and node.can_summarize_as_bag
            and (node.predicate is None or total_probe_expression(node.predicate)))


def row_local(node, *, checked_counts=False, total=total_probe_expression) -> bool:
    """A filter or map that needs only the current row and its bound inputs."""
    if isinstance(node, Filter):
        return total(node.predicate)
    return isinstance(node, Project) and not node.logical_window and all(
        total(c.expression) and not c.error_on_null and not c.require_total
        and (checked_counts or c.require_at_most_one is None) for c in node.columns
    )


def row_source(nodes, root, *, consumer=None):
    """Peel total row-local operations, optionally requiring one use along the path."""
    node = nodes[root]
    while row_local(node):
        if node.id == consumer:
            consumer = None
        node = nodes[node.input]
    return node if consumer is None else None


def closed_probe_input(root, nodes, virtual_columns, *, allow_full_sort=False, allow_outer_joins=False):
    """Every invocation produces the same bag for the same database.

    Only callers preserving the actual padded rows may admit outer joins.
    In particular, a nullable lookup parameter can originate in padding.
    """
    return _closed_input(root, nodes, virtual_columns, allow_full_sort=allow_full_sort,
                         allow_outer_joins=allow_outer_joins)


def discardable_input(snapshot, root, nodes) -> bool:
    """An unobserved logical input can run without failing the query.

    This says nothing about the values it returns or whether two visits
    agree. In particular, changing the order of a Decimal SUM can change
    its result. Even saturation produces a value in the Decimal domain.
    """
    if snapshot.stage_graph is not None or snapshot.plan.subplans or snapshot.semantic_mode is not None:
        return False

    def total(expr):
        return total_probe_expression(expr, decimal_arithmetic=True)

    for name in _plan_descendants(nodes, root):
        node = nodes[name]
        if isinstance(node, (EmptySource, UnionAll)) or total_scan(node) or row_local(node, total=total):
            continue
        if isinstance(node, Join) and total(node.predicate):
            continue
        if isinstance(node, Aggregate) and node.phase == "undefined":
            if all(not t.unwrap and t.state is None and (
                    t.function in {"count", "min", "max", "distinct"}
                    or t.function == "sum" and (t.output_type in INTEGER_TYPES or decimal.is_type(t.output_type)))
                   for t in node.aggregates):
                continue
        if isinstance(node, Sort) and node.phase == "undefined" and (node.limit is None or total(node.limit)):
            continue
        if (isinstance(node, Limit) and node.phase == "undefined" and not node.ensure_at_most_one
                and total(node.count) and (node.offset is None or total(node.offset))):
            continue
        return False
    return True


def total_paired_input(root, nodes, virtual_columns):
    """Total under matching executions, without claiming repeatable values.

    The caller must pair the original group inputs, visits and states.
    Decimal SUM can overflow to an in-band value in one order but not
    another. It cannot fail the query or introduce an error on demand.
    """
    return _closed_input(root, nodes, virtual_columns, paired_groups=True)


def _paired_group(node):
    return (isinstance(node, Aggregate) and node.phase == "undefined" and bool(node.keys) and not node.distinct_all
            and all(not t.distinct and not t.unwrap and t.state is None
                    and (t.function == "count" or t.function == "sum"
                         and (t.output_type in INTEGER_TYPES or decimal.is_type(t.output_type)))
                    for t in node.aggregates))


def _closed_input(root, nodes, virtual_columns, *, allow_full_sort=False, allow_outer_joins=False, paired_groups=False):
    joins = {"inner", "cross"}
    if allow_outer_joins:
        joins.update(("left", "right", "full"))
    pending, seen = [root], set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        if key in virtual_columns:
            return False
        source = nodes[key]
        if isinstance(source, Scan):
            if not total_scan(source):
                return False
        elif row_local(source):
            pending.append(source.input)
        elif paired_groups and _paired_group(source):
            pending.append(source.input)
        elif allow_full_sort and isinstance(source, Sort) and source.phase == "undefined" and source.limit is None:
            pending.append(source.input)
        elif isinstance(source, Join) and source.kind in joins and total_probe_expression(source.predicate):
            pending.extend((source.left, source.right))
        elif isinstance(source, UnionAll):
            pending.extend(item.node for item in source.inputs)
        elif not isinstance(source, EmptySource):
            return False
    return True
