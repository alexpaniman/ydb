"""A counterexample may contain many rows with the same observed columns.

Check only result presence. N copies pass a row predicate together and
produce either no keyed group or one. Replace its COUNTs by expressions
on one representative, then ask for different presence on that row.
An agreement here says nothing about other rows or result values.
"""

from dataclasses import dataclass, replace
from typing import Any

from . import admission, verify
from .analysis import ValidatedPlan
from .deadline import construction_deadline
from .effects import row_local, total_probe_expression, total_scan
from .errors import VerificationError
from .ir import Aggregate, Expr, Filter, Plan, Project, Projection, ResultObservation, Scan, Snapshot, Sort, query_parameters
from .types import BOOL, INTEGER_TYPES, STRING_TYPES, integer_bounds


@dataclass(frozen=True)
class RepeatedWitness:
    """Expand by setting the sequence column to each integer in [0, copies)."""

    table: str
    row: dict[str, Any]
    copies: int
    sequence_column: str | None

    def rows(self):
        for i in range(self.copies):
            row = self.row.copy()
            if self.sequence_column is not None:
                row[self.sequence_column] = i
            yield row


def _total(expr):
    if expr.kind == "text_call" and expr.fingerprint == "Size":
        return all(total_probe_expression(a, native_udfs=True) for a in expr.args)
    return total_probe_expression(expr, native_udfs=True)


def _literal(value):
    return Expr("literal", result_type="Uint64", nullable=False, value=value)


def _counts(group, source, copies):
    # Discard only total, unobserved values. Rounding or a choice of
    # representative for MIN/MAX need not agree across different sizes.
    keys = INTEGER_TYPES | STRING_TYPES | {BOOL}
    if not group.keys or group.phase != "undefined" or any(source[k].type not in keys for k in group.keys):
        raise VerificationError("expected a keyed logical aggregate with ordinary equality")
    for trait in group.aggregates:
        if trait.unwrap:
            raise VerificationError("an aggregate can raise an error")
        if trait.function in ("min", "max") or trait.integral_average:
            continue
        if trait.function != "count" or trait.output_type != "Uint64":
            raise VerificationError("expected a count or an unused total aggregate")
        field = source[trait.input]
        if trait.distinct and field.type not in keys:
            raise VerificationError("count distinct needs ordinary equality")
        value = _literal(1 if trait.distinct else copies)
        if field.nullable:
            present = Expr("exists", (Expr("column", column=trait.input),))
            value = Expr("if", (present, value, _literal(0)), result_type="Uint64", nullable=False)
        yield Projection(trait.output, value)


def _presence(side: ValidatedPlan, copies: int) -> tuple[Snapshot, Scan]:
    original = side.snapshot
    if original.stage_graph is not None or original.plan.subplans or query_parameters(original):
        raise VerificationError("expected a logical plan with no parameters or subplans")
    nodes = original.plan.node_map()
    node = nodes[original.plan.root]
    # At most one group. Dropping these operators preserves emptiness.
    while True:
        if isinstance(node, Sort):
            if node.limit is not None and (node.limit.kind != "literal" or node.limit.value <= 0):
                raise VerificationError("expected a full sort or positive constant top limit")
        elif not (isinstance(node, Project) and row_local(node, total=_total)):
            break
        node = nodes[node.input]
    having = []
    while isinstance(node, Filter) and row_local(node, total=_total):
        having.append(node)
        node = nodes[node.input]
    if not isinstance(node, Aggregate):
        raise VerificationError("expected HAVING directly above a keyed aggregate")
    group = node
    counts = tuple(_counts(group, side.schemas[group.input], copies))
    if not counts:
        raise VerificationError("expected at least one COUNT")
    source = []
    node = nodes[group.input]
    while row_local(node, total=_total):
        source.append(node)
        node = nodes[node.input]
    if not total_scan(node):
        raise VerificationError("expected a total scan and row-local projections or predicates")

    # The ordinary validator runs again on this plan. A HAVING clause
    # referencing a discarded key or aggregate must fail to bind.
    chain = [node, *reversed(source), Project(group.id, group.input, counts, False), *reversed(having)]
    name = "presence"
    while name in nodes:
        name += "_"
    chain.append(Project(name, chain[-1].id, (Projection(name, _literal(1)),), False))
    return replace(original, plan=Plan(tuple(chain), name, (name,), ()), unordered_result=True), node


def _sequence(table, scans, copies):
    # Include columns read only by a pushed predicate. A common varying
    # column makes every declared key unique, even for NULLS NOT DISTINCT.
    keys = [k.columns for k in table.unique_keys]
    if table.primary_key:
        keys.append(table.primary_key)
    if not keys:
        return None
    read = {c.source for scan in scans for c in (*scan.columns, *scan.predicate_columns)}
    for field in table.columns:
        if (field.type in INTEGER_TYPES and copies <= integer_bounds(field.type)[1]
                and field.name not in read and all(field.name in key for key in keys)):
            return field.name
    raise VerificationError("no unread integer column can distinguish every key")


def repeated_presence(
    before: Snapshot, after: Snapshot, copies: int, solver, *,
    observation_snapshot: Snapshot | ResultObservation,
    row: dict[str, Any] | None = None, timeout_ms: int | None = None,
) -> RepeatedWitness | None:
    """Find or replay one compact input. Return no proof on a negative search."""
    if not isinstance(before, Snapshot) or not isinstance(after, Snapshot):
        raise VerificationError("expected two logical plans")
    if type(copies) is not int or not 1 <= copies < 2**64:
        raise VerificationError("the repetition count must fit a positive Uint64")
    with construction_deadline(timeout_ms):
        left, right, _ = admission.validate_transformation(before, after, observation_snapshot, copies)
        if before.tables != after.tables or len(before.tables) != 1 or before.tables[0].derived_from is not None:
            raise VerificationError("expected one common base table")
        table = before.tables[0]
        a, first = _presence(left, copies)
        b, second = _presence(right, copies)
        sequence = _sequence(table, (first, second), copies)
        if row is None:
            problem = verify.build_transformation_pair_problem(
                a, b, 1, timeout_ms, observation_snapshot=a, explicit_rows=True)
    if row is None:
        candidate = verify.solve(problem, solver, 1, timeout_ms)
        if candidate.status != "COUNTEREXAMPLE" or candidate.witness is None:
            return None
        if len(candidate.witness[table.name]) != 1:
            raise VerificationError("a presence difference requires one input row")
        row, = candidate.witness[table.name]
        if sequence is not None:
            row = {**row, sequence: 0}
    elif not isinstance(row, dict) or sequence is not None and row.get(sequence) != 0:
        raise VerificationError("the representative must contain the first sequence value")
    # Rebuild with the exact first row. No choice of a function meaning
    # may make the two one-row presence tests agree.
    replay = verify.replay_transformation_input(
        a, b, 1, solver, {table.name: [row]}, observation_snapshot=a,
        timeout_ms=timeout_ms, construction_timeout_ms=timeout_ms)
    if replay.status == "COUNTEREXAMPLE":
        return RepeatedWitness(table.name, row.copy(), copies, sequence)
    return None
