"""Conditional premises shared by the two signatures of one comparison.

Only Initial records inputs. A normalization attempt gets a fresh recorder.
The candidate may reuse an entry only by reproducing its full structural key.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Mapping

from .aggregate_inputs import moment_kind
from .bounds import validate_group_limit
from .ir import (
    Aggregate, ExistsSubplan, Filter, InSubplan, Join, PlanNode, Project, Scan, Snapshot, _plan_descendants,
)
from .logical_terms import LogicalRows, OutsideAlgebra


@dataclass(frozen=True, slots=True)
class GroupPremises:
    """Local consequences for the current group, after matching each argument."""

    maximum: int | None = None
    exact_outputs: frozenset[str] = frozenset()


def _group_premises(node, source, shape, maximum, moments, include_deviation) -> GroupPremises:
    # The group identity contains the entire producer bag and its keys.
    # An average and a deviation of the same column have different kernels.
    # DISTINCT also changes which multiset reaches the kernel.
    if not moments:
        return GroupPremises(maximum)
    outputs = frozenset(
        t.output for t in node.aggregates
        if (shape, source.columns[t.input], moment_kind(t, include_deviation)) in moments
    )
    return GroupPremises(maximum, outputs)


@dataclass(frozen=True, slots=True)
class RecordedInputs:
    """Immutable view used on the other endpoint. The default has no assumptions."""

    group_limit: int | None = None
    groups: frozenset[tuple] = frozenset()
    moments: frozenset[tuple] = frozenset()
    include_deviation: bool = False
    concats: frozenset[int] | None = None

    def group(self, snapshot: Snapshot, nodes: Mapping[str, PlanNode], node: Aggregate,
              source: LogicalRows, keys: frozenset[int]) -> GroupPremises:
        if not self.groups and not self.moments:
            return GroupPremises()
        shape = source.bag(), keys
        maximum = self.group_limit if shape in self.groups else None
        return _group_premises(node, source, shape, maximum, self.moments, self.include_deviation)

    def bounded_concat(self, value: int) -> bool:
        if self.concats is None:
            return False
        if value not in self.concats:
            raise OutsideAlgebra
        return True


def _positive_input(snapshot: Snapshot, nodes: Mapping[str, PlanNode], node: Aggregate) -> bool:
    # IN and EXISTS supply predicates over their captured input bags.
    # Scalar bindings can fail or add a factor and need a separate proof.
    if any(not isinstance(sub, (InSubplan, ExistsSubplan)) for sub in snapshot.plan.subplans):
        return False
    inputs = set(_plan_descendants(nodes, node.input))
    for sub in snapshot.plan.subplans:
        inputs.update(_plan_descendants(nodes, sub.root))
    return all(isinstance(n, Filter) or isinstance(n, Scan) and n.pushed_limit is None
               or isinstance(n, Project) and not n.logical_window
               or isinstance(n, Join) and n.kind in {"cross", "inner"}
               for n in (nodes[k] for k in inputs))


@dataclass(frozen=True, slots=True, kw_only=True)
class InitialInputs:
    """Record only the assumptions explicitly requested by a conditional check."""

    group_limit: int | None = None
    exact_averages: bool = False
    include_deviation: bool = False
    bounded_concats: bool = False
    _groups: set[tuple] = field(init=False, default_factory=set)
    _moments: set[tuple] = field(init=False, default_factory=set)
    _concats: set[int] = field(init=False, default_factory=set)

    def __post_init__(self):
        if self.group_limit is not None:
            validate_group_limit(self.group_limit)

    def group(self, snapshot: Snapshot, nodes: Mapping[str, PlanNode], node: Aggregate,
              source: LogicalRows, keys: frozenset[int]) -> GroupPremises:
        if self.group_limit is None and not (self.exact_averages or self.include_deviation):
            return GroupPremises()
        shape = source.bag(), keys
        # A folded DISTINCT consumes more rows than the original group.
        # The exact (key, integer) deduplication used by moment_requirements
        # still preserves the DISTINCT histogram for a deviation.
        original = node is nodes[node.id]
        folded = (len(node.aggregates) == 1 and node.aggregates[0].function == "stddev_samp"
                  and node.aggregates[0].distinct)
        record_limit = self.group_limit is not None and original
        record_moments = ((self.exact_averages or self.include_deviation)
                          and snapshot.semantic_mode is not None and (original or folded))
        if (record_limit or record_moments) and _positive_input(snapshot, nodes, node):
            if record_limit:
                self._groups.add(shape)
            if record_moments:
                for trait in node.aggregates:
                    kind = moment_kind(trait, self.include_deviation)
                    if kind is not None:
                        self._moments.add((shape, source.columns[trait.input], kind))
        maximum = self.group_limit if shape in self._groups else None
        return _group_premises(node, source, shape, maximum, self._moments, self.include_deviation)

    def bounded_concat(self, value: int) -> bool:
        # The term includes the producer bag and all typed, ordered arguments.
        if self.bounded_concats:
            self._concats.add(value)
        return self.bounded_concats

    def freeze(self) -> RecordedInputs:
        return RecordedInputs(self.group_limit, frozenset(self._groups), frozenset(self._moments),
                              self.include_deviation, frozenset(self._concats) if self.bounded_concats else None)
