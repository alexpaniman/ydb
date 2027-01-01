"""Build typed before/after plans. Each example changes a named rule decision."""

from __future__ import annotations

from dataclasses import dataclass

from rbo_verifier.bounds import RowBound
from rbo_verifier.ir import (
    Aggregate, AggregateTrait, Column, Expr, Join, JoinKey, Plan, Project, Projection,
    Scan, ScanColumn, Snapshot, SortOrder, Table,
)


@dataclass(frozen=True)
class Case:
    name: str
    source: str
    change: str
    before: Snapshot
    after: Snapshot
    rows: RowBound = 2
    expected: str = "DETECTED"
    error_side: str | None = None
    rejection: str | None = None
    control: Snapshot | None = None

    def __post_init__(self):
        if self.before == self.after or self.before.stage_graph is not None:
            raise ValueError(f"{self.name} needs a logical baseline and a changed plan")
        if self.expected not in {"DETECTED", "EQUIVALENT", "REJECTED", "SCHEMA_MISMATCH", "OUTSIDE", "TIMING_HAZARD"}:
            raise ValueError(f"unrecognized historical result {self.expected!r}")
        if (self.expected in {"REJECTED", "OUTSIDE"}) != bool(self.rejection):
            raise ValueError(f"{self.name} must declare a reason exactly for an expected refusal")
        if self.error_side not in (None, "before", "after"):
            raise ValueError(f"unexpected error side {self.error_side!r}")
        if self.expected == "TIMING_HAZARD" and self.error_side is None:
            raise ValueError("specify which side acquires the early error")


def table(name, *columns):
    return Table(name, tuple(Column(*spec) for spec in columns), ())


def scan(t, *columns, alias=None):
    """Use distinct column names on the two ports of a join."""
    names = columns or tuple(c.name for c in t.columns)
    return Scan(alias or t.name, t.name, tuple(ScanColumn(name, name) for name in names), None, None)


def plan(tables, output, *nodes, subplans=(), **options):
    return Snapshot(tuple(tables), Plan(nodes, nodes[-1].id, tuple(output), subplans), **options)


def value(v, dtype="Int32"):
    return Expr("literal", result_type=dtype, value=v, nullable=False)


def col(name):
    return Expr("column", column=name)


def ascending(name):
    return SortOrder(name, True, True)


TRUE = value(True, "Bool")


def join(name, left, right, kind, *keys, predicate=TRUE):
    return Join(name, left.id, right.id, kind, tuple(JoinKey(*k) for k in keys), predicate)


def project(name, source, **expressions):
    return Project(name, source.id, tuple(Projection(k, v) for k, v in expressions.items()), False)


def count(source, keys, field, *, distinct=False, output="n"):
    trait = AggregateTrait(field, "count", output, "Uint64", False, distinct, False)
    return Aggregate(output, source.id, keys, (trait,), "undefined", False)


def distinct(source, *keys):
    return Aggregate("distinct", source.id, keys, (), "undefined", False)
