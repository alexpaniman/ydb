"""Lift an SMT comparison of two-row databases to independent logical joins.

Fix a legal database, all scalar functions, and one output tuple. Put a
0/1 variable on each input occurrence. Multiplicity after deleting rows
is a multilinear polynomial. A matched pair contributes x*y. Each x may also contribute

    x * (a + sum(b_i * product(1 - y for y in S_i) for i in thresholds))

where the neighbor sets S_i are nested. The symmetric form holds for y.
One threshold models padding or EXISTS. IN and mark joins need two,
the TRUE matches and the TRUE-or-UNKNOWN matches. A total consumer can
read the answer repeatedly. Each Boolean outcome determines its own
weight for the observed tuple.

Values on all subdatabases of at most two rows per table fix their
coefficients by inclusion-exclusion. Each higher monomial has a unique
center x and a set S of at least three neighbors from the other table.
Its coefficient divided by (-1)^len(S) is the sum of b_i over S_i
containing S. Since the S_i are nested, dropping one neighbor can
change this normalized coefficient only when that neighbor is the
unique last to enter the chain. Hence the majority of the normalized
coefficients for S minus one neighbor determines the coefficient for S.
Induction fixes every coefficient. Two independent tests on the same
probe would break nesting and are excluded.

Use the original plans for SMT. The recognizers below only justify the
support bound. No equality of predicates, bindings or output is assumed.
"""

from dataclasses import dataclass
from enum import Enum, auto

from . import membership_support, smt
from .analysis import ValidatedPlan
from .bounds import RowBound
from .effects import row_source, total_scan
from .evidence import Step, step
from .existence_join import domain_lookup
from .full_join import restore_full_join
from .ir import Aggregate, ExistsSubplan, InSubplan, Join, MarkJoin, _total_probe_expression
from .join import SHAPES
from .methods import Method
from .rows import RelationFamily


class _Dependence(Enum):
    """How deleting neighbors can change one probe's contribution."""

    PAIRS_AND_PADDING = auto()
    HIGHEST_RANK = auto()
    GLOBAL_FLAGS = auto()


@dataclass(frozen=True, slots=True)
class _Support:
    probe: str
    other: str
    form: str
    dependence: _Dependence
    floating_domain: bool

    def covers(self, result: RelationFamily) -> bool:
        if result.sequence or len(result.outcomes) != 1:
            return False
        outcome, = result.outcomes
        # The grammar permits only one source of choice, the representative
        # of a floating domain whose observable uses all preserve peer identity.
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
        if (not isinstance(call, (ExistsSubplan, InSubplan)) or call.bound_body or len(call.consumers) != 1
                or call.predicate is not None and not _total_probe_expression(call.predicate)):
            return None
        if isinstance(call, InSubplan) and call.element is not None and not _total_probe_expression(call.element):
            return None
        a = row_source(nodes, snapshot.plan.root, consumer=call.consumers[0])
        form = "in" if isinstance(call, InSubplan) else "exists"
        return a, row_source(nodes, call.root), form, _Dependence.HIGHEST_RANK

    node = row_source(nodes, snapshot.plan.root)
    if isinstance(node, MarkJoin):
        form = "in_mark" if node.mark_keys else "exists_mark"
        return row_source(nodes, node.left), row_source(nodes, node.right), form, _Dependence.HIGHEST_RANK
    if not isinstance(node, Join) or node.kind not in SHAPES or not _total_probe_expression(node.predicate):
        return None
    if node.kind == "full" and (restored := restore_full_join(validated)) is not None:
        # The independent unique-key proof also checks that no field of
        # the matching-pair lookup is read by a later operator.
        simple = restored.snapshot.plan.node_map()
        full = row_source(simple, restored.snapshot.plan.root)
        return simple[full.left], simple[full.right], "reattached_full", _Dependence.PAIRS_AND_PADDING
    if (lookup := domain_lookup(node, nodes, validated.schemas)) is not None:
        return nodes[node.left], row_source(nodes, lookup.pairs.right), "domain_" + node.kind, _Dependence.PAIRS_AND_PADDING
    a, b = row_source(nodes, node.left), row_source(nodes, node.right)
    if total_scan(a) and total_scan(b):
        return a, b, node.kind, _Dependence.PAIRS_AND_PADDING
    if pair := membership_support.keyed_attachments(validated, node):
        return *pair, "keyed_attachments", _Dependence.PAIRS_AND_PADDING
    return None


def _support(validated, bound):
    snapshot = validated.snapshot
    if snapshot.stage_graph is not None or snapshot.has_scan_error:
        return None
    inputs = _inputs(validated)
    if inputs is None:
        pair = membership_support.global_flags(validated, bound)
        if pair is None:
            return None
        inputs = *pair, "global_flags", _Dependence.GLOBAL_FLAGS
    a, b, form, dependence = inputs
    if not total_scan(a) or not total_scan(b) or a.table == b.table:
        return None
    catalog = snapshot.table_map()
    if any(catalog[s.table].derived_from is not None for s in (a, b)):
        return None
    floating_domain = any(isinstance(n, Aggregate) and n.has_floating_keys(validated.schemas[n.input])
                          for n in snapshot.plan.nodes)
    return _Support(a.table, b.table, form, dependence, floating_domain)


def _compatible(a: _Support, b: _Support) -> bool:
    """Check that the two support arguments compose.

    The general polynomial proof allows swapped inputs. For global flags,
    compare a single ranked answer against two independent bits for the
    same probe x. It suffices to check a single x since both outputs sum
    over x. The empty right table is tested separately.

    On a nonempty right table retain a row r giving the highest rank on
    the first side. Retain one witness for each true bit on the other.
    If three rows seem necessary, r sets neither bit and two different
    rows s,t set them. Adding r to either singleton leaves its bits
    unchanged. Agreement on singletons and pairs thus forces both s and t
    to have r's observable answer. The ranked answer on {s,t} must also be
    that answer, and {s,t} preserves both bits. This covers any total
    consumer, even one identifying UNKNOWN with FALSE or with TRUE.
    """
    if a.dependence is _Dependence.GLOBAL_FLAGS:
        a, b = b, a
    if b.dependence is _Dependence.GLOBAL_FLAGS:
        return (a.dependence is _Dependence.HIGHEST_RANK
                and a.probe == b.probe and a.other == b.other)
    return {a.probe, a.other} == {b.probe, b.other}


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


def certify(roots: tuple[ValidatedPlan, ValidatedPlan], bound: RowBound | None = None) -> JoinSupport | None:
    """Compare two bags on the same pair of independently deletable tables."""
    a, b = (_support(p, bound) for p in roots)
    if a is None or b is None or not _compatible(a, b):
        return None
    return JoinSupport(a, b)
