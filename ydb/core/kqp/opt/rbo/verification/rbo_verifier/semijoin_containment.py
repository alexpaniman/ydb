"""Containment of conjunctive lookups behind logical semijoins.

Fix one probe occurrence. A successful lookup supplies one stored row
per scan occurrence. A containment map reuses those same rows to meet
every requirement of the other lookup. Check both directions. Rows may
be reused only inside the Boolean test. Their multiplicities in the
probe and in every other consumer still matter.
"""

from dataclasses import dataclass, field
from itertools import product
from math import prod

from . import join_padding
from .analysis import AnalysisError, ValidatedPlan, analyze_validated
from .effects import discardable_input
from .evidence import ObservationMatch, step
from .ir import Expr, Filter, Join, Scan, _conjuncts, plan_node_inputs
from .predicate_facts import equality_components, required_by_filter
from .types import REFLEXIVE_TYPES


_TRUE = Expr("literal", result_type="Bool", nullable=False, value=True)
_PROBE = 0
_MAX_SCANS = 8
_MAX_MAPS = 4096
_Field = tuple[int, str]  # 0 is the fixed probe. Number each lookup occurrence from 1.
_Pair = tuple[_Field, _Field]


class _OutsideLookup(Exception):
    pass


@dataclass
class _Test:
    scans: list[Scan] = field(default_factory=list)
    equal: list[_Pair] = field(default_factory=list)
    unequal: list[_Pair] = field(default_factory=list)

    def witness_for(self, other):
        """Show self implies other, with a row of self for each row of other."""
        choices = [tuple(i for i, row in enumerate(self.scans, 1)
                         if (row.table, row.storage) == (target.table, target.storage))
                   for target in other.scans]
        if not all(choices) or prod(map(len, choices)) > _MAX_MAPS:
            return None

        # A true strict comparison implies presence even if its two
        # operands map to the very same stored field.
        present = {x for pair in (*self.equal, *self.unequal) for x in pair}
        leaders, _ = equality_components(self.equal)

        def term(x):
            return leaders.get(x, x)

        different = {frozenset((term(a), term(b))) for a, b in self.unequal}
        for indices in product(*choices):
            assignment = (_PROBE, *indices)

            def bind(x):
                source = assignment[x[0]], x[1]
                return term(source) if source in present else None

            if (all(bind(a) is not None and bind(a) == bind(b) for a, b in other.equal)
                    and all(frozenset((bind(a), bind(b))) in different for a, b in other.unequal)):
                return tuple(f"{row.id}={self.scans[i - 1].id}" for row, i in zip(other.scans, indices, strict=True))
        return None


def _chain(context, root):
    """Compile the existential test. Every atom uses ordinary equality on one exact type."""
    test = _Test()

    def compare(left, a, right, b, unequal=False):
        x, y = left[a], right[b]
        if x[1] != y[1] or x[1] not in REFLEXIVE_TYPES:
            raise _OutsideLookup
        (test.unequal if unequal else test.equal).append((x[0], y[0]))

    def join(node, left, right):
        if node.predicate != _TRUE:
            raise _OutsideLookup
        for key in node.keys:
            if not key.sql_equality:
                raise _OutsideLookup
            compare(left, key.left, right, key.right)

    def lookup(source, required=frozenset()):
        node = context.nodes[source]
        if isinstance(node, Scan) and node.can_summarize_as_bag and node.predicate is None:
            if len(test.scans) >= _MAX_SCANS:
                raise _OutsideLookup
            test.scans.append(node)
            return {c.output: ((len(test.scans), c.source), context.schemas[source][c.output].type)
                    for c in node.columns}
        if isinstance(node, Filter):
            columns = lookup(node.input, required | required_by_filter(node.predicate))
            for atom in _conjuncts(node.predicate):
                if atom == _TRUE:
                    continue
                unequal = atom.kind == "not"
                expr = atom.args[0] if unequal else atom
                if expr.kind != "eq" or expr.null_safe or any(a.kind != "column" for a in expr.args):
                    raise _OutsideLookup
                a, b = expr.args
                compare(columns, a.column, columns, b.column, unequal)
            return columns
        if not isinstance(node, Join):
            raise _OutsideLookup
        node, left_need, right_need = join_padding.join_inputs(node, required, context.schemas)
        # Existence of a left join depends only on the preserved row if
        # the right fields are unused. Omit their bindings so any use
        # above this point fails. The entire tree must already be total.
        if node.kind == "left":
            return lookup(node.left, left_need)
        if node.kind == "right":
            return lookup(node.right, right_need)
        if node.kind not in {"inner", "cross"}:
            raise _OutsideLookup
        left, right = lookup(node.left, left_need), lookup(node.right, right_need)
        join(node, left, right)
        return left | right

    node = context.nodes[root]
    if not discardable_input(context.snapshot, root, context.nodes):
        raise _OutsideLookup
    while _semi(node):
        probe = {k: ((_PROBE, k), c.type) for k, c in context.schemas[node.id].items()}
        if node.kind == "left_semi":
            join(node, probe, lookup(node.right))
            node = context.nodes[node.left]
        else:
            join(node, lookup(node.left), probe)
            node = context.nodes[node.right]
    return node.id, test


def _semi(node):
    return isinstance(node, Join) and node.kind in {"left_semi", "right_semi"}


def _match(a, b, root):
    try:
        x, first = _chain(a, root)
        y, second = _chain(b, root)
    except (_OutsideLookup, KeyError, RecursionError):
        return None
    if x != y or a.schemas[x] != b.schemas[y] or a.schemas[root] != b.schemas[root]:
        return None
    forward = first.witness_for(second)
    if forward is None or (reverse := second.witness_for(first)) is None:
        return None
    return x, step("mutual_lookup_containment", root=root, probe=x, after_from_before=forward,
                   before_from_after=reverse)


def semijoin_match(before: ValidatedPlan, after: ValidatedPlan) -> ObservationMatch | None:
    """Check all consumers around matching filters of the same probe stream."""
    left, right = before.snapshot, after.snapshot
    if (left.stage_graph is not None or right.stage_graph is not None
            or left.semantic_mode is not None or right.semantic_mode is not None
            or left.plan.subplans or right.plan.subplans or left.tables != right.tables
            or left.unordered_result != right.unordered_result or left.plan.root != right.plan.root
            or left.plan.output != right.plan.output or not any(_semi(n) for n in left.plan.nodes)
            or left.plan == right.plan or any(t.derived_from is not None for t in left.tables)):
        return None
    try:
        a, b = analyze_validated(before), analyze_validated(after)
    except AnalysisError:
        return None

    # Compare every node outside a proved lookup, including any second
    # use of one of its inputs. A semijoin emits the surviving probe
    # occurrences once each in probe order, regardless of lookup fanout.
    pending, seen, checks = [left.plan.root], set(), []
    while pending:
        source = pending.pop()
        if source in seen:
            continue
        seen.add(source)
        first, second = a.nodes.get(source), b.nodes.get(source)
        if _semi(first) and _semi(second) and (pair := _match(a, b, source)):
            probe, check = pair
            checks.append(check)
            pending.append(probe)
        elif first != second or first is None:
            return None
        else:
            pending.extend(plan_node_inputs(first))
    if not checks:
        return None
    return ObservationMatch("sequence" if a.logical_result_ordered() else "bag",
                            step("same_semijoin_survivors", tuple(checks)))
