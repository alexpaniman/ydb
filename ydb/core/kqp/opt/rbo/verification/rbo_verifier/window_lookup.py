"""Compare a whole-partition window with an aggregate joined to its input.

Only deterministic row-local maps can supply partition and argument columns.
Numeric and order obligations remain with the logical algebra.
"""

from collections import defaultdict
from dataclasses import replace

from . import decimal
from .dataflow import demanded_columns
from .effects import row_local
from .ir import Aggregate, AverageStateType, Expr, Join, Project, Projection, Scan, ScanColumn, _conjuncts
from .logical_terms import TRUE, VOID_LITERAL
from .types import FLOAT_TYPES, is_exact_group_type, partition_reduction_type


def share_full_scans(snapshot, schemas):
    """Expose the underlying row of independently pruned reads to the partition lookup."""
    reads = defaultdict(list)
    consumers = {c for sub in snapshot.plan.subplans for c in sub.consumers}
    for node in snapshot.plan.nodes:
        if isinstance(node, Scan) and node.predicate is None and node.can_summarize_as_bag and node.id not in consumers:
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


def repeatable_inputs(nodes, schemas, aliases, *, computed):
    """Identify copies of the same bag and their surviving fields.

    Full reads already have a shared source. A projection can drop fields,
    and a repeated equijoin can give both ports fresh names. Keep the port
    in every field identity, even when a table occurs on both sides.
    """
    identities = {}

    def intern(key):
        return identities.setdefault(key, len(identities))

    def expression(expr, fields):
        if expr.kind == "column":
            return fields[expr.column]
        if expr.kind == "void":
            return None
        # Preserve every checked attribute and argument position. Refer to
        # previously computed columns by token, without expanding a shared DAG.
        args = tuple(expression(arg, fields) for arg in expr.args)
        return intern(("expr", replace(expr, args=()), args))

    # Synthetic full scans can occur after their projections in schemas.
    layouts = {
        n.id: (intern(("scan", n.id)), {c.output: intern(("field", c.source)) for c in n.columns})
        for n in nodes.values() if isinstance(n, Scan) and n.can_summarize_as_bag and n.predicate is None
    }
    # Ordinary producers precede their consumers in the validated schemas.
    for ident in schemas:
        if ident in aliases:
            source, names = aliases[ident]
            if source in layouts:
                bag, fields = layouts[source]
                layouts[ident] = bag, {k: fields[v] if v is not None else None for k, v in names.items()}
            continue
        node = nodes[ident]
        if computed and isinstance(node, Project) and node.input in layouts and row_local(node):
            bag, fields = layouts[node.input]
            layouts[ident] = bag, {c.output: expression(c.expression, fields) for c in node.columns}
            continue
        if (not isinstance(node, Join) or node.predicate != TRUE
                or node.left not in layouts or node.right not in layouts):
            continue
        left, a = layouts[node.left]
        right, b = layouts[node.right]
        if not a.keys().isdisjoint(b):
            continue
        keys = tuple((a[k.left], b[k.right], k.equal_nulls, k.equal_nan) for k in node.keys)
        bag = intern(("join", node.kind, left, right, keys))
        fields = {k: intern(("port", i, v)) for i, port in enumerate((a, b))
                  for k, v in port.items() if k in schemas[ident]}
        layouts[ident] = bag, fields
    return layouts


class PartitionLookups:
    """Facts shared by all candidate window expansions in one input graph."""

    def __init__(self, plan, nodes, schemas, aliases):
        self.nodes = nodes
        self.schemas = schemas
        self.aliases = aliases
        # A subplan can supply different outer bindings to identical maps.
        self.layouts = repeatable_inputs(nodes, schemas, aliases, computed=not plan.subplans)
        self.demand = demanded_columns(plan, nodes, schemas)

    def projections(self):
        return {node.id: window for node in self.nodes.values()
                if isinstance(node, Join) and (window := self._fold_join(node)) is not None}

    def _fold_join(self, join):
        if join.kind not in {"inner", "cross"} or join.kind == "cross" and (join.keys or join.predicate != TRUE):
            return None
        return (_fold(self, join, self.nodes[join.right], join.left)
                or _fold(self, join, self.nodes[join.left], join.right))


def _partition_links(context, join, group, row_input):
    """Every link must be equality of the exact classes used by the group."""
    links = []
    for link in join.keys:
        field, key = (link.left, link.right) if row_input == join.left else (link.right, link.left)
        if key not in group.keys:
            return None
        column = context.schemas[group.input][key]
        if not is_exact_group_type(column.type) or not link.matches_copy(column):
            return None
        links.append((field, key))
    if join.predicate != TRUE:
        # A floating logical key lowers to peer equality over the two
        # original columns. Even one cast or extra filter needs a new proof.
        rows = context.schemas[row_input]
        for term in _conjuncts(join.predicate):
            if term.kind != "eq" or not term.null_safe or any(a.kind != "column" for a in term.args):
                return None
            field, key = (a.column for a in term.args)
            if field not in rows:
                field, key = key, field
            if field not in rows or key not in group.keys or key in rows:
                return None
            dtype = rows[field].type
            if dtype not in FLOAT_TYPES or context.schemas[group.input][key].type != dtype:
                return None
            # A grouping may retain another occurrence's zero sign or NaN
            # payload. The surviving row must supply every observed bit.
            if key in context.demand[join.id]:
                return None
            links.append((field, key))
    if len(links) != len(group.keys) or {k for _, k in links} != set(group.keys):
        return None
    return links


def _fold(context, join, group, row_input):
    """A complete lookup of the row's own partition supplies one aggregate value per row."""
    if not isinstance(group, Aggregate) or group.phase != "undefined" or group.distinct_all or not group.aggregates:
        return None
    links = _partition_links(context, join, group, row_input)
    if links is None:
        return None
    schemas, aliases, layouts = context.schemas, context.aliases, context.layouts

    def origin(node_id):
        if node_id in aliases:
            return aliases[node_id]
        return node_id, {k: k for k in schemas[node_id]}

    source, rows = origin(row_input)
    other, grouped = origin(group.input)
    if source != other:
        if source not in layouts or other not in layouts or layouts[source][0] != layouts[other][0]:
            return None
        # The argument and every grouping key must still be available at
        # the surviving input. Fields used only inside a join may be pruned.
        names = {identity: name for name, identity in layouts[source][1].items()}
        required = (*group.keys, *(t.input for t in group.aggregates))
        copied = {}
        for name in required:
            original = grouped[name]
            if original is None:
                copied[name] = None  # COUNT(*) unit
                continue
            token = layouts[other][1][original]
            if token not in names:
                return None
            copied[name] = names[token]
        grouped = copied
    if any(rows[field] != grouped[key] for field, key in links):
        return None
    partition = tuple(grouped[key] for key in group.keys)
    columns = {name: VOID_LITERAL if value is None else Expr("column", column=value) for name, value in rows.items()}
    columns.update((key, Expr("column", column=grouped[key])) for key in group.keys)
    for trait in group.aggregates:
        column = schemas[group.input][trait.input]
        result = partition_reduction_type(trait.function, column.type, column.nullable)
        if result is None or trait.distinct or trait.unwrap:
            return None
        dtype, nullable = result
        widened = not group.keys and trait.function != "count"
        if trait.output_type != dtype or trait.output_nullable != (nullable or widened):
            return None
        state = AverageStateType(decimal.sum_type(dtype), "Uint64", column.nullable) if trait.function == "avg" else None
        if trait.state != state:
            return None
        columns[trait.output] = Expr("window_" + trait.function, result_type=dtype, nullable=nullable,
                                     window_input=grouped[trait.input], partition_by=partition)
    return Project(join.id, source, tuple(Projection(name, expr) for name, expr in columns.items()), False, True)
