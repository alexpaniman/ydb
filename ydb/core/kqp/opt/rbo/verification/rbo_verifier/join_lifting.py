"""Lift an SMT comparison of two-row databases to independent logical joins.

Fix a legal database, all scalar functions, and one output tuple. Put a
0/1 variable on each input occurrence. Multiplicity after deleting rows
is a multilinear polynomial. A matched pair contributes x*y. Each x may
also contribute

    x * (a + b * product(1 - y for y matching x))

and similarly for y. This covers padding, semi/anti, and a row-local
use of EXISTS. The two coefficients allow a different result with and
without a match. Total filters and projections simply change the weights.

The values on all subdatabases with at most two rows per table fix their
coefficients by inclusion-exclusion. Every remaining monomial has one
center x and at least three neighbors from the *other* table. Its signed
weight is b iff every neighbor matches. All pairwise x*y1*y2 coefficients
determine this: they must all have the same nonzero b, or the higher
coefficient is zero. Distinct tables make the center unambiguous. There
must be at most one existence test per center in each plan.

Use the original plans for SMT. The recognizers below only justify the
support bound. No equality of predicates, bindings or output is assumed.
"""

from dataclasses import dataclass

from . import smt
from .analysis import ValidatedPlan
from .effects import row_source, total_scan
from .evidence import Step, step
from .existence_join import domain_lookup
from .full_join import restore_full_join
from .ir import Aggregate, ExistsSubplan, Join, MarkJoin, _total_probe_expression
from .join import SHAPES
from .methods import Method
from .rows import RelationFamily


@dataclass(frozen=True)
class _Support:
    tables: frozenset[str]
    form: str
    floating_domain: bool

    def covers(self, result: RelationFamily) -> bool:
        if result.sequence or len(result.outcomes) != 1:
            return False
        outcome, = result.outcomes
        # The grammar permits only one source of choice, the representative
        # of a floating domain whose uses all passed _peer_invariant.
        return (outcome.enabled == smt.TRUE and outcome.error == smt.FALSE
                and not outcome.decisions and (not outcome.choices or self.floating_domain))


def _inputs(validated):
    snapshot = validated.snapshot
    nodes = snapshot.plan.node_map()
    calls = snapshot.plan.subplans
    if calls:
        if len(calls) != 1:
            return None
        call, = calls
        if (not isinstance(call, ExistsSubplan) or call.bound_body or len(call.consumers) != 1
                or call.predicate is not None and not _total_probe_expression(call.predicate)):
            return None
        a = row_source(nodes, snapshot.plan.root, consumer=call.consumers[0])
        return a, row_source(nodes, call.root), "exists"

    node = row_source(nodes, snapshot.plan.root)
    if isinstance(node, MarkJoin) and not node.mark_keys:
        return row_source(nodes, node.left), row_source(nodes, node.right), "exists_mark"
    if not isinstance(node, Join) or node.kind not in SHAPES or not _total_probe_expression(node.predicate):
        return None
    if node.kind == "full" and (restored := restore_full_join(validated)) is not None:
        # The independent unique-key proof also checks that no field of
        # the matching-pair lookup is read by a later operator.
        simple = restored.snapshot.plan.node_map()
        full = row_source(simple, restored.snapshot.plan.root)
        return simple[full.left], simple[full.right], "reattached_full"
    if (lookup := domain_lookup(node, nodes, validated.schemas)) is not None:
        return nodes[node.left], row_source(nodes, lookup.pairs.right), "domain_" + node.kind
    return row_source(nodes, node.left), row_source(nodes, node.right), node.kind


def _support(validated):
    snapshot = validated.snapshot
    if snapshot.stage_graph is not None or snapshot.has_scan_error:
        return None
    inputs = _inputs(validated)
    if inputs is None:
        return None
    a, b, form = inputs
    if not total_scan(a) or not total_scan(b) or a.table == b.table:
        return None
    catalog = snapshot.table_map()
    if any(catalog[s.table].derived_from is not None for s in (a, b)):
        return None
    floating_domain = any(isinstance(n, Aggregate) and n.has_floating_keys(validated.schemas[n.input])
                          for n in snapshot.plan.nodes)
    return _Support(frozenset((a.table, b.table)), form, floating_domain)


@dataclass(frozen=True, slots=True)
class JoinSupport:
    before: _Support
    after: _Support
    method = Method.JOIN_SUPPORT
    rows = method.support_rows

    @property
    def check(self) -> Step:
        return step("independent_join_inputs", before=self.before.form, after=self.after.form,
                    tables=2, floating_peers=self.before.floating_domain or self.after.floating_domain)

    def covers(self, families: tuple[RelationFamily, RelationFamily]) -> bool:
        return self.before.covers(families[0]) and self.after.covers(families[1])


def certify(roots: tuple[ValidatedPlan, ValidatedPlan]) -> JoinSupport | None:
    """Compare two bags on the same pair of independently deletable tables."""
    a, b = map(_support, roots)
    if a is None or b is None or a.tables != b.tables:
        return None
    return JoinSupport(a, b)
