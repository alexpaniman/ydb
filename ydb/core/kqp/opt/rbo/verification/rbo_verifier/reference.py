"""Read the verifier's own contracts without constructing a plan or calling Z3.

The CLI and the checked-in reference render the same tables. This module
describes supported forms. The admission checks decide individual cases.
"""

from __future__ import annotations

import argparse
import textwrap
from dataclasses import dataclass, fields
from typing import get_args

from . import decimal, ir, operations, types
from .list_parameters import LIST_TYPES
from .methods import Method, ReportMethod, WitnessMethod
from .stages import TASKS


TOPICS = ("verdicts", "methods", "types", "expressions", "nodes")
OVERVIEW = """Offline verifier reference

  --explain verdicts       What each result says about the two plans
  --explain methods        Proof rules, solver checks, diagnostics and witness replay
  --explain types          Scalar representations and permitted uses
  --explain expressions    Expression kinds, arities and named text operations
  --explain nodes          Plan nodes, subplans, joins, aggregates and stage connections

Look up one name directly, for example --explain logical_keyed_scalar_congruence,
--explain UNKNOWN, --explain 'Decimal(7,2)' or --explain window_frame_sum.
Read the status and input bounds before interpreting any nested proof method."""

VERDICTS = {
    "VERIFIED_BOUNDED": "All admitted inputs in the reported domain satisfy the comparison.",
    "COUNTEREXAMPLE": "A difference exists in the model. Check the witness or the reason it could not be decoded.",
    "UNKNOWN": "The check is inconclusive. A smaller proof, projection or inclusion has only its stated scope.",
    "SCHEMA_MISMATCH": "The observable output interfaces differ. No solver witness is needed.",
    "UNSUPPORTED": "The plan, type or observation lies outside the accepted model.",
    "INVALID_ARGUMENT": "Correct the request before checking the plans.",
    "SOLVER_ERROR": "The solver process or its protocol failed. No conclusion follows.",
    "FORMULA_EMITTED": "The requested SMT obligation was written without deciding it.",
    "WITNESS_NOT_REPRODUCED": "The fixed input failed to reproduce the difference. Other inputs remain unchecked.",
    "VERIFIED_BOUNDED_CONDITIONAL": "The reported extra premises are required for equality.",
    "COUNTEREXAMPLE_CONDITIONAL": "The reported extra premises are required for this difference.",
    "NO_CANDIDATE": "The targeted diagnostic found no candidate. Overall equivalence remains open.",
    "VERIFIED_BOUNDED_FOR_SOURCE_CSV": "The proof covers the supplied source tables under the reported checks.",
    "VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS": "The proof covers subsets of those sources up to the stated row limits.",
    "VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS": "The proof uses the reported size limits derived from the CSV inputs.",
    "VERIFIED_BOUNDED_FOR_CSV_SIZE_AND_ROW_LIMITS": "The proof uses both CSV size limits and smaller row limits.",
}


@dataclass(frozen=True)
class Table:
    title: str
    note: str
    headers: tuple[str, ...]
    rows: tuple[tuple[str, ...], ...]

    def render(self, markdown: bool) -> str:
        if markdown:
            def cells(row):
                return "| " + " | ".join(row) + " |"

            lines = [f"## {self.title}", "", self.note, "", cells(self.headers), cells(["---"] * len(self.headers))]
            for row in self.rows:
                # The document lives under contracts/. Link every checker to its implementation.
                items = list(row)
                items[0] = f"`{row[0]}`"
                if "Source" in self.headers:
                    pos = self.headers.index("Source")
                    items[pos] = f"[{row[pos]}](../{row[pos]})"
                lines.append(cells(items))
            return "\n".join(lines)
        lines = [self.title, textwrap.fill(self.note, 96), ""]
        if self.headers[0] in ("Code", "Status"):
            for row in self.rows:
                lines.append("    ".join(row[:-1]))
                lines.append(textwrap.fill(row[-1], 96, initial_indent="  ", subsequent_indent="  "))
            return "\n".join(lines)
        widths = [max(map(len, column)) for column in zip(self.headers, *self.rows, strict=True)]
        for row in (self.headers, *self.rows):
            prefix = "".join(value.ljust(width + 2) for value, width in zip(row[:-1], widths[:-1], strict=True))
            lines.append(textwrap.fill(row[-1], max(96, len(prefix) + 32),
                                       initial_indent=prefix, subsequent_indent=" " * len(prefix)))
        return "\n".join(lines)


def _names(items) -> str:
    return ", ".join(sorted(items)) or "-"


def _checker(method) -> str:
    if method.checker.startswith("../"):
        return method.checker[3:] + ".py"
    return "rbo_verifier/" + method.checker + ".py"


def _methods():
    for group, title, note in (
        (Method, "Checked reductions",
         "A reduction may leave SMT or domain obligations. Only the enclosing verdict establishes its scope."),
        (ReportMethod, "Solver, composition and diagnostics",
         "Read the enclosing status, conditions and output positions. A diagnostic can establish only part of the claim."),
        (WitnessMethod, "Witness replay",
         "Replay fixes the decoded inputs and leaves the remaining admissible choices free."),
    ):
        yield Table(title, note, ("Code", "Source", "What it checks"),
                    tuple((entry.code, _checker(entry), entry.claim) for entry in group))


def _type_row(name: str) -> tuple[str, ...]:
    kind = types.scalar_kind(name)
    flags = (kind.stored, types.supports_parameter(name), types.is_ordered_type(name),
             types.supports_null_equal_join(name), types.supports_stable_pickle(name))
    return (name, kind.label, kind.sort, *("yes" if flag else "no" for flag in flags))


def _types():
    fixed = sorted(types.FIXED_SCALAR_TYPES, key=lambda name: (types.scalar_kind(name).label, name))
    decimal_row = ("Decimal(p,s)", *_type_row("Decimal(1,0)")[1:])
    yield Table(
        "Scalar types",
        "NULL uses a separate Boolean flag. Sort means ordinary ORDER BY. Double storage requires explicit "
        "binary64 semantics and Double ordering needs a checked comparison tag. Opaque values support transport only.",
        ("Type", "Meaning", "SMT", "Stored", "Parameter", "Sort", "NULL-equal join", "StablePickle"),
        (*map(_type_row, fixed), decimal_row, _type_row(types.VOID)),
    )
    yield Table(
        "Other input rules",
        "Type identity matters even when two payloads have the same SMT sort.",
        ("Form", "Scope"),
        (("Decimal(p,s)", f"1 <= p <= {decimal.MAX_PRECISION}, 0 <= s <= p. Scaled integer or a special value "
          f"({_names(decimal.LITERAL_KINDS - {decimal.FINITE})})."),
         (_names(LIST_TYPES), "External IN membership only. A list is never a stored scalar."),
         ("Double", "Derived passive carrier in default mode. Explicit binary64 mode checks its own arithmetic contract."),
         ("String, Utf8", "Integer ranks encode byte order. Some operations also track lengths or abstract functions.")),
    )


def _expressions():
    yield Table(
        "Canonical expression kinds",
        f"{len(operations.OPERATIONS)} kinds. Arity counts expression children. Window inputs are named columns. "
        "The type checker verifies operand overloads, scopes and nullability.",
        ("Group", "Arity", "Result", "Kinds"),
        tuple((s.group, s.arity, "declared" if s.declares_result else "inferred", _names(s.kinds))
              for s in operations.SIGNATURES),
    )
    calls = operations.TEXT_ARITIES
    yield Table(
        "Named text calls",
        f"{len(calls)} operations use text_call. A recognized name alone cannot authorize an arbitrary signature.",
        ("Arity", "Names"),
        tuple((str(n), _names(k for k in calls if calls[k] == n)) for n in sorted(set(calls.values()))),
    )


def _nodes():
    for union, title, note in (
        (ir.PlanNode, "Relational nodes",
         "Logical windows are projects with window expressions. Column order and output names are observable."),
        (ir.Subplan, "Logical subplans",
         "Consumers bind a value to an outer row. Eliminate all subplans before the physical stage graph."),
    ):
        yield Table(title, note, ("IR class", "Fields"),
                    tuple((node.__name__, ", ".join(field.name for field in fields(node))) for node in get_args(union)))
    yield Table(
        "Operator settings",
        "Admission also checks phases, state descriptors, demand, dataflow and storage restrictions.",
        ("Setting", "Names"),
        (("Join", _names(ir.JOIN_KINDS)), ("Aggregate", _names(ir.AGGREGATE_FUNCTIONS)),
         ("State required", _names(ir.AGGREGATE_STATES)), ("Phase", _names(ir.OPERATOR_PHASES)),
         ("Hash function", _names(ir.HASH_FUNCTIONS))),
    )
    yield Table(
        "Stage connections",
        f"At most {TASKS} tasks per stage. Every stream occurrence has a producer port and a consumer slot.",
        ("Kind", "Required settings"),
        tuple((name, _names(settings)) for name, settings in ir.STAGE_CONNECTION_FIELDS.items()),
    )


def _tables(topic: str):
    if topic == "verdicts":
        yield Table(
            "Verdicts",
            "A row bound caps each base table. Read all table and value restrictions, assumptions and the observation.",
            ("Status", "Interpretation"), tuple(VERDICTS.items()),
        )
    else:
        yield from {"methods": _methods, "types": _types, "expressions": _expressions, "nodes": _nodes}[topic]()


def _describe_type(name: str) -> str:
    table = next(_types())
    lines = [f"{key}  {value}" for key, value in zip(table.headers, _type_row(name), strict=True)]
    bounds = types.integer_bounds(name) or types.DATE_TIME_BOUNDS.get(name)
    if bounds:
        lines.append(f"Inclusive input range  {bounds[0]}..{bounds[1] - 1}")
    if dtype := decimal.parse_type(name):
        maximum = 10 ** dtype.precision - 1
        lines.append(f"Finite scaled integers  {-maximum}..{maximum} with scale {dtype.scale}")
        lines.append("Special values  NaN, positive infinity and negative infinity")
    if name == types.DOUBLE:
        lines.append("Stored Double requires explicit binary64 semantics. ORDER BY requires a checked comparison tag.")
    if types.scalar_kind(name) is types.ScalarKind.OPAQUE:
        lines.append("Opaque token. The row model can transport it without interpreting its payload.")
    if name in types.STRING_TYPES:
        lines.append("Integer ranks encode byte order. Length and function constraints depend on the expression.")
    if name in types.MICROS_PER_UNIT:
        lines.append(f"Microseconds per unit  {types.MICROS_PER_UNIT[name]}")
    return "\n".join(lines)


def describe(topic: str | None) -> str:
    if topic is None:
        return OVERVIEW
    if topic in TOPICS:
        return "\n\n".join(table.render(False) for table in _tables(topic))
    if topic in VERDICTS:
        return f"{topic}\n{VERDICTS[topic]}"
    for table in _methods():
        for code, source, claim in table.rows:
            if topic == code:
                return f"{code}\n{claim}\n\n{table.title}\n{table.note}\nSource  {source}"
    if types.is_scalar_type(topic) or topic == types.VOID:
        return _describe_type(topic)
    if topic in LIST_TYPES:
        return f"{topic}\nExternal parameter for IN membership only."
    if signature := operations.OPERATIONS.get(topic):
        result = "declared" if signature.declares_result else "inferred"
        return (f"{topic}\n{signature.group}, arity {signature.arity}, {result} result.\n"
                "Check overloads and scopes in rbo_verifier/expression_types.py.")
    if topic in operations.TEXT_ARITIES:
        return f"{topic}\nNamed text_call with arity {operations.TEXT_ARITIES[topic]}."
    raise ValueError(f"unrecognized topic or name {topic!r}. Available topics include {_names(TOPICS)}.")


def explain(arguments) -> int:
    parser = argparse.ArgumentParser(description="Look up verifier contracts offline.")
    parser.add_argument("name", nargs="?", help="topic, method code, verdict, type or expression")
    options = parser.parse_args(arguments)
    try:
        print(describe(options.name))
    except ValueError as error:
        parser.error(str(error))
    return 0


def markdown() -> str:
    parts = [
        "# Verifier reference",
        "Start with [the proof path](../ARCHITECTURE.md) and [the theorem](THEOREM.md). "
        "These tables describe the semantic IR. The [native adapter](../native_adapter/README.md) "
        "checks which captured YQL programs can be lowered to it.",
        "Look up a name with `python3 -m rbo_verifier --explain NAME`. "
        "Regenerate this file from the verification directory with "
        "`python3 -m rbo_verifier.reference > contracts/CATALOG.md`.",
    ]
    parts.extend(table.render(True) for topic in TOPICS for table in _tables(topic))
    return "\n\n".join(parts) + "\n"


if __name__ == "__main__":
    print(markdown(), end="")
