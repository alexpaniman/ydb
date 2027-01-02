"""Canonicalize SQL-TRUE conjunctions on a single bag of joined rows.

Term identifiers describe expressions. A fact about rows selected by a
predicate is valid only in a conjunction that requires that predicate.
In particular, one join cannot make a nullable key present in a sibling.
"""

from collections import defaultdict
from dataclasses import dataclass, field, replace
import math
import struct

from .ir import Expr
from .types import FLOAT, INTEGER_TYPES, integer_bounds


def required_for_value(expr: Expr, known_true: frozenset[Expr] = frozenset()) -> frozenset[str]:
    """Which columns must be present for a non-NULL result?

    Trace just the operands that propagate NULL. The converse can fail,
    e.g. integer division by zero. In a conditional keep only facts
    shared by every branch that could supply a present value.
    """
    if expr.kind == "column":
        return frozenset((expr.column,))
    if expr.kind == "if":
        condition, yes, no = expr.args
        # Coalesce(test, default) returns TRUE on a row that passed
        # that exact test, irrespective of how it handles NULL.
        if condition.kind == "if_present" and condition.args[1] == Expr("bound", depth=0):
            condition = condition.args[0]
        if no.kind == "null" or condition in known_true:
            return required_for_value(yes, known_true)
        if yes.kind == "null":
            return required_for_value(no, known_true)
        return required_for_value(yes, known_true) & required_for_value(no, known_true)
    if expr.kind in {"not", "in"}:
        # A nonempty static IN list compares the lookup against each
        # item. A NULL lookup makes all comparisons UNKNOWN. One match
        # is sufficient, so no individual list item is required.
        return required_for_value(expr.args[0], known_true)
    if (expr.kind in {"add", "sub", "mul", "div", "rem", "cast_double", "cast_float"}
            or (expr.kind in {"eq", "lt", "lte", "gt", "gte"} and not expr.null_safe)):
        # A strict comparison has to be present even when its caller
        # needs it to be FALSE, as in NOT (x = y).
        return frozenset().union(*(required_for_value(arg, known_true) for arg in expr.args))
    return frozenset()


def required_by_filter(predicate: Expr, known_true: frozenset[Expr] = frozenset()) -> frozenset[str]:
    """Operands present on every passing row. Prior facts must hold on this exact input."""
    if predicate.kind == "and":
        return frozenset().union(*(required_by_filter(arg, known_true) for arg in predicate.args))
    if predicate.kind == "or" and predicate.args:
        # A different arm can accept each row, even when all other
        # arms are UNKNOWN. Keep only facts common to every arm.
        return frozenset.intersection(*(required_by_filter(arg, known_true) for arg in predicate.args))
    if predicate.kind == "not" and predicate.args[0].kind == "not":
        return required_by_filter(predicate.args[0].args[0], known_true)
    if predicate.kind in {"in", "not", "eq", "lt", "lte", "gt", "gte"}:
        return required_for_value(predicate, known_true)
    if predicate.kind == "exists":
        return required_for_value(predicate.args[0], known_true)
    return frozenset()


def integer_cut(expr: Expr) -> Expr:
    """Use a cut between adjacent exactly representable source integers.

    If K-1 and K are exact in the destination, monotonic nearest
    rounding preserves which side of that cut an integer is on.
    Equality at the precision boundary can fail just outside this
    interval. Leave the full conversion to the explicit evaluator.
    """
    if expr.kind not in ("lt", "lte", "gt", "gte") or expr.null_safe:
        return expr
    kind = expr.kind
    cast, literal = expr.args
    if cast.kind == "literal":
        cast, literal = literal, cast
        kind = {"lt": "gt", "lte": "gte", "gt": "lt", "gte": "lte"}[kind]
    if (cast.kind not in ("cast_double", "cast_float") or cast.source_type not in INTEGER_TYPES
            or literal.kind != "literal" or literal.result_type != cast.result_type or literal.nullable
            or type(literal.value) is not int):
        return expr
    width, precision = (4, 24) if cast.result_type == FLOAT else (8, 53)
    value, = struct.unpack(">f" if width == 4 else ">d", literal.value.to_bytes(width, "big"))
    if not math.isfinite(value):
        return expr
    threshold = math.ceil(value) if kind in ("lt", "gte") else math.floor(value) + 1
    low, end = integer_bounds(cast.source_type)
    if not (low <= threshold < end and -(1 << precision) < threshold <= 1 << precision):
        return expr
    constant = replace(literal, result_type=cast.source_type, value=threshold)
    return replace(expr, kind="lt" if kind in ("lt", "lte") else "gte", args=(cast.args[0], constant))


def integer_comparison_interval(dtype, op, literal, *, reverse=False):
    """Half-open range of a present integer passing a literal comparison."""
    low, high = integer_bounds(dtype)
    if op == "eq":
        return max(low, literal), min(high, literal + 1)
    if op not in {"gt", "gte", "lt", "lte"}:
        raise ValueError("expected an integer comparison")
    if (op in {"gt", "gte"}) != reverse:
        low = max(low, literal + (op in {"gt", "lt"}))
    else:
        high = min(high, literal + (op in {"gte", "lte"}))
    return low, high


def equality_components(edges):
    """Return one representative and the full set of peers of each value."""
    parents = {}

    def leader(x):
        while parents[x] != x:
            parents[x] = parents[parents[x]]
            x = parents[x]
        return x

    for a, b in edges:
        parents.setdefault(a, a)
        parents.setdefault(b, b)
        x, y = sorted((leader(a), leader(b)))
        parents[y] = x
    groups = defaultdict(list)
    for value in parents:
        parents[value] = leader(value)
        groups[parents[value]].append(value)
    return parents, groups


@dataclass(frozen=True, slots=True)
class _Coalesce:
    op: Expr
    source: int
    bound: int
    default: int


@dataclass(frozen=True, slots=True)
class _FieldPredicate:
    """A test whose inputs are all available after a change of row identity."""

    op: Expr
    args: tuple[int | _Coalesce, ...]
    negated: bool = False

    def project(self, aliases, literals, call):
        def project_arg(arg):
            if isinstance(arg, _Coalesce):
                # The bound variable and literal belong to IfPresent itself.
                return call(arg.op, (aliases[arg.source], arg.bound, arg.default))
            return arg if arg in literals else aliases[arg]

        predicate = call(self.op, tuple(map(project_arg, self.args)))
        return call(Expr("not"), (predicate,)) if self.negated else predicate


@dataclass(slots=True)
class PredicateFacts:
    """Metadata for interned terms in one plan's algebraic signature."""

    literals: dict[int, Expr] = field(default_factory=dict)
    comparisons: dict[int, tuple[Expr, tuple[int, int]]] = field(default_factory=dict)
    equalities: dict[int, tuple[int, int]] = field(default_factory=dict)
    disequalities: dict[int, tuple[int, int]] = field(default_factory=dict)
    equality_types: dict[int, str] = field(default_factory=dict)
    disjunctions: dict[int, frozenset[frozenset[int]]] = field(default_factory=dict)
    integer_ranges: dict[int, tuple[int, int, int]] = field(default_factory=dict)
    coalesced: dict[int, _Coalesce] = field(default_factory=dict)
    null_tests: dict[int, _FieldPredicate] = field(default_factory=dict)

    def integer_complement(self, key):
        """SQL NOT reverses an integer comparison and preserves UNKNOWN."""
        if key not in self.comparisons:
            return None
        op, args = self.comparisons[key]
        inverse = {"lt": "gte", "lte": "gt", "gt": "lte", "gte": "lt"}.get(op.kind)
        if inverse is None or op.null_safe or any(self.equality_types.get(a) not in INTEGER_TYPES for a in args):
            return None
        return replace(op, kind=inverse), args

    def record_test(self, key, op, args):
        if (op.kind == "if_present" and len(op.args) == 3 and op.result_type in INTEGER_TYPES
                and op.args[1] == Expr("bound", depth=0) and op.args[2].kind == "literal"):
            self.coalesced[key] = _Coalesce(op, *args)
        elif op.kind == "exists":
            self.null_tests[key] = _FieldPredicate(op, args)
        elif op.kind == "not" and args[0] in self.equalities:
            self.disequalities[key] = self.equalities[args[0]]
        elif op.kind == "not" and args[0] in self.null_tests:
            child = self.null_tests[args[0]]
            self.null_tests[key] = replace(child, negated=not child.negated)

    def _field_test(self, predicate, fields):
        if predicate in self.null_tests:
            test = self.null_tests[predicate]
            return test if test.args[0] in fields else None
        if predicate not in self.comparisons:
            return None
        op, args = self.comparisons[predicate]
        operands = []
        for value in args:
            if value in fields or value in self.literals:
                operands.append(value)
            elif value in self.coalesced and self.coalesced[value].source in fields:
                operands.append(self.coalesced[value])
            else:
                return None
        if any(isinstance(v, _Coalesce) or v in fields for v in operands):
            return _FieldPredicate(op, tuple(operands))
        return None

    def separate(self, domain, fields, *, choices=False):
        """Move tests depending only on the designated fields and constants.

        On the preserved input of a LEFT or RIGHT JOIN the values, including
        NULLs, survive all matches and misses. A test on group keys keeps
        or rejects the whole group. Never move a constant across a global
        aggregate. Each movable clause is a tuple of alternatives.
        A disjunction can move only as a unit, with all tests available.
        """
        factors, predicates = domain
        movable = {}
        for p in predicates:
            if choices and p in self.disjunctions:
                arms = self.disjunctions[p]
                if not arms or any(len(arm) != 1 for arm in arms):
                    continue
                tests = tuple(self._field_test(key, fields) for arm in arms for key in arm)
                if None not in tests:
                    movable[p] = tests
            elif (test := self._field_test(p, fields)) is not None:
                movable[p] = (test,)
        return (factors, predicates.difference(movable)), movable.values()

    def _typed_equalities(self, predicates):
        # Only ordinary equality in a transitive type establishes presence.
        # Keep NULL-safe and mixed-type equalities as independent predicates.
        for p in predicates:
            if p in self.equalities:
                a, b = self.equalities[p]
                if a in self.equality_types and self.equality_types[a] == self.equality_types.get(b):
                    yield p, (a, b)

    def representatives(self, predicates):
        """Only positive, same-type equalities within this conjunction."""
        leaders, _ = equality_components(pair for _, pair in self._typed_equalities(predicates))
        return leaders

    def integer_representatives(self, predicates):
        """Identify equal present integers only on rows satisfying this conjunction."""
        leaders, _ = equality_components((a, b) for _, (a, b) in self._typed_equalities(predicates)
                                 if self.equality_types[a] in INTEGER_TYPES)
        return leaders

    def normalize(self, predicates, call, *, propagate_ranges):
        # A disjunction is implied when the conjunction requires one full arm.
        redundant = {p for p in predicates & self.disjunctions.keys()
                     if any(arm <= predicates for arm in self.disjunctions[p])}
        predicates = predicates - redundant

        edges = dict(self._typed_equalities(predicates))
        if not edges:
            return predicates
        leaders, groups = equality_components(edges.values())
        terms = set()
        fixed = {}
        for root, group in groups.items():
            # A common literal keeps each component of a composite key visible.
            # A singleton still needs x = x to reject NULL.
            root = min((x for x in group if x in self.literals), default=root)
            terms.update(call(Expr("eq"), (root, x)) for x in group if x != root or len(group) == 1)
            if root in self.literals and self.literals[root].result_type in INTEGER_TYPES:
                fixed.update((x, self.literals[root].value) for x in group)
        remaining = predicates.difference(edges)
        if propagate_ranges:
            # Keep all positive equalities, so each substitution is on a
            # present, same-type value of this conjunction. A negated
            # equality never contributes an edge to the component.
            negated = remaining & self.disequalities.keys()
            for predicate in negated:
                a, b = self.disequalities[predicate]
                if a in leaders or b in leaders:
                    same = call(Expr("eq"), (leaders.get(a, a), leaders.get(b, b)))
                    terms.add(call(Expr("not"), (same,)))
                else:
                    terms.add(predicate)
            remaining = self._ranges(remaining - negated, leaders, groups, fixed, call)
        return remaining | terms

    def _ranges(self, predicates, leaders, groups, fixed, call):
        """Keep the same integer intervals wherever a key was filtered."""
        ranges = set()
        removed = set()
        added = set()
        for predicate in predicates & self.comparisons.keys():
            op, (value, literal) = self.comparisons[predicate]
            if op.kind not in {"lt", "lte", "gt", "gte"}:
                continue
            if predicate in self.integer_ranges:
                key, low, high = self.integer_ranges[predicate]
                if key in fixed and low <= fixed[key] < high:
                    removed.add(predicate)
                    continue
            if literal not in self.literals or self.literals[literal].result_type not in INTEGER_TYPES:
                continue
            # COALESCE(key, default) returns key on *these* matching rows.
            # Preserve the range on key even if spreading it to peers is too costly.
            if value in self.coalesced and self.coalesced[value].source in leaders:
                value = self.coalesced[value].source
                removed.add(predicate)
                added.add(call(op, (value, literal)))
            if value in leaders and self.equality_types[value] in INTEGER_TYPES:
                ranges.add((leaders[value], replace(op, args=()), literal))

        # Prevent quadratic expansion of a compact set of filters.
        if sum(len(groups[root]) for root, _, _ in ranges) <= 256:
            for root, op, literal in ranges:
                added.update(call(op, (x, literal)) for x in groups[root] if x not in self.literals)
        return (predicates - removed) | added
