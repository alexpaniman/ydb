"""An equality forced by two reads of a table with at most two rows."""

from dataclasses import dataclass, replace

from .analysis import AnalyzedPlan, ValidatedPlan, analyze_validated
from .bounds import RowBound, table_rows
from .effects import row_local, total_paired_input, total_probe_expression
from .evidence import Step, step
from .group_cardinality import integer_requirements, scan_source
from .ir import Filter, Join, JoinKey, Project, Scan
from .types import INTEGER_TYPES


@dataclass(frozen=True)
class _Lookup:
    table: str
    field: str
    tag: str
    value: int
    shifted: bool

    def complementary(self, other) -> bool:
        return (self.table == other.table and self.field == other.field and self.tag == other.tag
                and self.value != other.value and self.shifted != other.shifted)


def _shifted(context, source, field, target) -> bool | None:
    """Is target a copy of field or a strict nonzero translation of it?"""
    dtype = context.schemas[source][field].type
    if dtype not in INTEGER_TYPES:
        return None
    if target == field:
        return False
    node = context.nodes[source]
    if not isinstance(node, Project):
        return None
    columns = {c.output: c.expression for c in node.columns}
    base, result = columns[field], columns.get(target)
    if base.kind != "column" or result is None or result.kind not in ("add", "sub"):
        return None
    x, k = result.args
    # In the same width, adding or subtracting a nonzero representable
    # literal cannot fix any non-NULL input, including at a wraparound.
    if (x == base and k.kind == "literal" and k.result_type == result.result_type == dtype
            and type(k.value) is int and k.value):
        return True
    return None


def _lookups(context: AnalyzedPlan, pair: Join, key: JoinKey, target: str):
    """One port supplies a stored value, the other selects a row by a tag."""
    if not key.sql_equality:
        return
    nodes = context.nodes
    ports = (pair.left, key.left), (pair.right, key.right)
    for (source, field), (lookup, name) in (ports, ports[::-1]):
        where = nodes[lookup]
        if not isinstance(where, Filter) or not isinstance(nodes[where.input], Scan):
            continue
        shifted = _shifted(context, source, field, target)
        if shifted is None:
            continue
        origin = scan_source(context, nodes, source, field)
        if not origin or origin != scan_source(context, nodes, lookup, name):
            continue
        for (_, tag), value in integer_requirements(context, nodes, where):
            yield _Lookup(*origin, tag, value, shifted)


def _omitted_key(strong, weak):
    """The entire validated pair must differ only in one inner join key."""
    if len(strong.plan.nodes) != len(weak.plan.nodes):
        return None
    for a, b in zip(strong.plan.nodes, weak.plan.nodes, strict=True):
        if not (isinstance(a, Join) and a.kind == "inner" and isinstance(b, Join)
                and len(a.keys) == len(b.keys) + 1):
            continue
        nodes = tuple(a if n.id == b.id else n for n in weak.plan.nodes)
        if replace(weak, plan=replace(weak.plan, nodes=nodes)) != strong:
            return None
        for i, key in enumerate(a.keys):
            if replace(a, keys=a.keys[:i] + a.keys[i + 1:]) == b:
                return a, key
    return None


def redundant_pair_key(strong: ValidatedPlan, weak: ValidatedPlan, bound: RowBound) -> Step | None:
    """Show every pair surviving the parent already satisfies the key.

    Two different tags exhaust the stored rows. A strict comparison of x
    with a nonzero translation of y needs two distinct, present stored
    values. The retained lookup pins one to its tagged row, so the other
    must belong to the remaining row. Multiplicities are unchanged.
    """
    snapshot = strong.snapshot
    if (snapshot.stage_graph is not None or snapshot.semantic_mode is not None or snapshot.plan.subplans
            or isinstance(bound, int) and bound > 2):
        return None
    change = _omitted_key(snapshot, weak.snapshot)
    if change is None:
        return None
    pair, omitted = change
    context = analyze_validated(strong)
    nodes = context.nodes
    root = nodes[snapshot.plan.root]
    while row_local(root, total=lambda e: total_probe_expression(e, decimal_arithmetic=True)):
        root = nodes[root.input]
    if (not isinstance(root, Join) or root.kind != "inner" or root.left == root.right
            or context.parents[pair.id] != {root.id} or pair.id not in (root.left, root.right)):
        return None
    first = pair.id == root.left
    peer = nodes[root.right if first else root.left]
    if not isinstance(peer, Join) or peer.kind != "inner":
        return None
    # Pair all unchanged aggregate visits below the two lookups. Extra
    # intermediate pairs must neither fail nor reach a different consumer.
    if not total_paired_input(root.id, nodes, context.subplans_by_consumer):
        return None
    tables = snapshot.table_map()
    for test in root.keys:
        if not test.sql_equality:
            continue
        x, y = (test.left, test.right) if first else (test.right, test.left)
        for a in _lookups(context, pair, omitted, x):
            table = tables[a.table]
            if table.derived_from is not None or table_rows(bound, table) > 2:
                continue
            others = (b for key in peer.keys for b in _lookups(context, peer, key, y))
            if b := next(filter(a.complementary, others), None):
                return step("exhausted_lookup_rows", table=a.table, column=a.field, tag=a.tag,
                            required=a.value, other=b.value, lookup=pair.id, peer=peer.id,
                            parent=root.id, maximum_rows=table_rows(bound, table))
    return None
