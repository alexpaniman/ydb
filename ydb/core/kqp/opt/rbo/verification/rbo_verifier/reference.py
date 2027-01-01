"""Read the verifier's own contracts without constructing a plan or calling Z3.

The CLI and the checked-in reference render the same tables. This module
describes supported forms. The admission checks decide individual cases.
"""

from __future__ import annotations

import argparse
import textwrap
from dataclasses import dataclass, fields
from typing import get_args

from . import construction, decimal, effects, ir, join, operations, products, types
from .conditions import Condition
from .dq_hash import RoutingEvidence
from .expression_types import TYPE_HANDLERS
from .input_options import RESTRICTIONS
from .list_parameters import LIST_TYPES
from .method_examples import EXAMPLES
from .evidence import Origin
from .methods import Method, ReportMethod, WitnessMethod
from .scalar import VALUE_HANDLERS
from .stages import TASKS
from .witness_policy import WitnessCheck


TOPICS = ("verdicts", "methods", "conditions", "witnesses", "types", "expressions", "nodes", "limits")
OVERVIEW = """Offline verifier reference

  --explain verdicts       What each result says about the two plans
  --explain methods        Proof rules, solver checks, diagnostics and witness replay
  --explain conditions     Extra premises, eligible plans and the fields to inspect
  --explain witnesses      What a satisfying solver model can establish
  --explain types          Scalar representations and permitted uses
  --explain expressions    Expression kinds, effects, type rules and SMT encoders
  --explain nodes          Plan nodes, subplans, joins, aggregates and stage connections
  --explain limits         Model restrictions and explicit construction budgets

Look up one name directly, for example --explain logical_keyed_scalar_congruence,
--explain UNKNOWN, --explain 'Decimal(7,2)', --explain window_frame_sum or --explain full.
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
    sources: tuple[str, ...] = ()

    def description(self, markdown: bool) -> str:
        if not self.sources:
            return self.note
        files = (f"rbo_verifier/{module}.py" for module in self.sources)
        paths = [f"[{path}](../{path})" if markdown else path for path in files]
        sources = paths[0] if len(paths) == 1 else ", ".join(paths[:-1]) + " and " + paths[-1]
        return self.note + " See " + sources + "."

    def render(self, markdown: bool) -> str:
        if markdown:
            def cells(row):
                return "| " + " | ".join(row) + " |"

            lines = [f"## {self.title}", "", self.description(True), "", cells(self.headers), cells(["---"] * len(self.headers))]
            for row in self.rows:
                # The document lives under contracts/. Link every checker to its implementation.
                items = list(row)
                items[0] = f"`{row[0]}`"
                if self.headers[0] == "Rule":
                    items[1:] = [f"`{name}`" for name in row[1:]]
                if "Source" in self.headers:
                    pos = self.headers.index("Source")
                    items[pos] = f"[{row[pos]}](../{row[pos]})"
                    if self.headers[0] == "Code":
                        example = EXAMPLES[row[0]]
                        items[0] = f"[{items[0]}](../TRUSTED_CORE.md#{example.anchor})"
                        items[pos] += f" [test](../{example.path})"
                lines.append(cells(items))
            return "\n".join(lines)
        lines = [self.title, textwrap.fill(self.description(False), 96), ""]
        if self.headers[0] == "IR class":
            for name, path, names, meaning in self.rows:
                lines.append(f"{name}    {path}")
                lines.append(textwrap.fill(meaning, 96, initial_indent="  ", subsequent_indent="  "))
                lines.append(textwrap.fill(f"Fields  {names}", 96, initial_indent="  ", subsequent_indent="          "))
            return "\n".join(lines)
        if self.headers[0] == "Command":
            for name, pair, capture, contracts, premise in self.rows:
                lines.append(name)
                lines.append(textwrap.fill(premise, 96, initial_indent="  ", subsequent_indent="  "))
                for label, value in zip(self.headers[1:4], (pair, capture, contracts), strict=True):
                    if value != "-":
                        lines.append(f"  {label}  {value}")
            return "\n".join(lines)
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


def _condition_fields(check: Condition) -> tuple[str, ...]:
    fields = []
    if check.accepts_pair:
        fields.append(check.pair_field)
    if check.accepts_capture:
        fields.append(check.initial_field)
    return tuple(fields)


def _conditions():
    yield Table(
        "Conditional comparisons",
        "Run these commands with python3 -m native_adapter. A pair needs the original observation. "
        "A capture covers every result slot. Read the status before using any conditional conclusion.",
        ("Command", "Pair field", "Capture field", "Contracts", "Extra premise"),
        tuple((c.command, c.pair_field if c.accepts_pair else "-", c.initial_field if c.accepts_capture else "-",
               ", ".join(c.contracts) or "-", c.premise) for c in Condition),
        ("conditions", "conditional_proofs", "bundle"),
    )


def _condition_details(name: str):
    for check in Condition:
        if name not in (check.command, *check.contracts, *_condition_fields(check)):
            continue
        lines = [check.command, check.premise]
        if check.contracts:
            lines.append("Contracts  " + ", ".join(check.contracts))
        if check.accepts_pair:
            lines.append(f"Logical pair  {check.pair_field}")
        if check.accepts_capture:
            lines.append(f"Buffered capture  {check.initial_field} for each result")
        lines.append(f"Usage  python3 -m native_adapter {check.command} --help")
        yield "\n".join(lines)


def _type_row(name: str) -> tuple[str, ...]:
    kind = types.scalar_kind(name)
    flags = (kind.stored, types.supports_parameter(name), types.is_ordered_type(name),
             types.supports_null_equal_join(name), types.supports_stable_pickle(name))
    return (name, kind.label, kind.sort, *("yes" if flag else "no" for flag in flags))


def _types():
    fixed = sorted(types.FIXED_SCALAR_TYPES, key=lambda name: (types.scalar_kind(name).label, name))
    decimal_row = ("Decimal(p,s)", *_type_row("Decimal(1,0)")[1:])
    product_row = ("Tuple, Struct, inner Optional", *_type_row("Tuple<Bool>")[1:])
    yield Table(
        "Scalar types",
        "NULL uses a separate Boolean flag. Sort means ordinary ORDER BY. Float and Double storage require explicit "
        "binary64 semantics and Double ordering needs a checked comparison tag. Opaque values support transport only.",
        ("Type", "Meaning", "SMT", "Stored", "Parameter", "Sort", "NULL-equal join", "StablePickle"),
        (*map(_type_row, fixed), decimal_row, product_row, _type_row(types.VOID)),
    )
    yield Table(
        "Other input rules",
        "Type identity matters even when two payloads have the same SMT sort.",
        ("Form", "Scope"),
        (("Decimal(p,s)", f"1 <= p <= {decimal.MAX_PRECISION}, 0 <= s <= p. Scaled integer or a special value "
          f"({_names(decimal.LITERAL_KINDS - {decimal.FINITE})})."),
         ("Products", f"Derived values with 1..{products.MAX_FIELDS} integer or Bool fields. "
          "A missing field and a missing product differ. Physical key packing is unsupported."),
         (_names(LIST_TYPES), "External IN membership only. A list is never a stored scalar."),
         ("Double", "Derived passive carrier in default mode. Explicit binary64 mode checks its own arithmetic contract."),
         ("Float", "32-bit IEEE storage in explicit binary64 mode. Extrema choose an original peer payload."),
         ("String, Utf8", "Integer ranks encode byte order. Some operations also track lengths or abstract functions.")),
    )


def _expressions():
    yield Table(
        "Canonical expression kinds",
        f"{len(operations.OPERATIONS)} kinds. Arity counts expression children. Window inputs are named columns. "
        "The type checker verifies operand overloads, scopes and nullability.",
        ("Group", "Rule", "Arity", "Result", "Kinds"),
        tuple((s.group, s.rule.name.lower(), s.arity, "declared" if s.declares_result else "inferred", _names(s.kinds))
              for s in operations.SIGNATURES),
        sources=("operations",),
    )

    yield Table(
        "Scalar rules",
        "Each rule checks an expression before symbolic execution. A window value comes from the enclosing projection.",
        ("Rule", "Type checker", "SMT encoder"),
        tuple(dict.fromkeys(
            (s.rule.name.lower(), TYPE_HANDLERS[kind].__qualname__, VALUE_HANDLERS[kind].__qualname__)
            for kind, s in operations.OPERATIONS.items()
        )),
        sources=("expression_types", "scalar"),
    )
    calls = operations.TEXT_ARITIES
    yield Table(
        "Named text calls",
        f"{len(calls)} operations use text_call. A recognized name alone cannot authorize an arbitrary signature.",
        ("Arity", "Names"),
        tuple((str(n), _names(k for k in calls if calls[k] == n)) for n in sorted(set(calls.values()))),
        sources=("operations", "scalar"),
    )
    grouped = {}
    for registry in (effects.EFFECTS, effects.TEXT_EFFECTS):
        for operation, facts in registry.items():
            grouped.setdefault(facts, []).append(operation)
    yield Table(
        "Expression effects",
        "Read each row after type checking. Effects describe a single operation. "
        "Reusing a probe requires every operand to pass, including both branches. "
        "A declined probe can still be compared in its original evaluation context. "
        "A structural term preserves argument identity and does not authorize changing evaluation. "
        "Projections, aggregates and scans carry separate error checks.",
        ("Evaluation", "NULL", "Error check", "Repeatability", "Probe", "Structural term", "Operations"),
        tuple((fact.evaluation.value, fact.nulls.value, fact.failure.value, fact.repeatability.value,
               fact.probe.value, "yes" if fact.structural else "no", _names(names))
              for fact, names in grouped.items()),
        sources=("effects",),
    )


# Descriptions are keyed by actual IR classes. Adding a node to a union
# without describing its semantics fails reference generation.
_NODE_GUIDE = {
    ir.EmptySource: ("relation", "Emit one row with no columns. This lets a scalar query run without a table."),
    ir.Scan: ("relation", "Check range errors on open and filter initialization on the first input row. Filter shared rows and expose the requested columns."),
    ir.PointLookup: ("relation", "Match each probe on the complete physical key. Two NULL key parts match."),
    ir.Project: ("project_evaluation", "Evaluate output columns and errors per row. Windows may require the whole input."),
    ir.Filter: ("relation", "Keep each occurrence whose predicate is TRUE. Both FALSE and NULL discard it."),
    ir.OuterBind: ("relation", "Attach a captured outer value to every row of one invocation."),
    ir.LateralApply: ("relation", "Invoke the right input once per present left row with its own local choices."),
    ir.Limit: ("limit", "Select a slice. An optional scalar guard checks for a second row."),
    ir.Sort: ("sorting", "Order by the declared keys and NULL policy. Ties can have multiple legal orders."),
    ir.Aggregate: ("aggregate_evaluation", "Group matching keys, including NULL peers. Apply reductions or combine states."),
    ir.MarkJoin: ("relation", "Keep each left row and attach its three-valued IN or EXISTS result within the matching group."),
    ir.Join: ("join", "Use the join kind to emit matching pairs and individual occurrences from each input."),
    ir.UnionAll: ("relation", "Append all occurrences with the declared column mapping. Preserve duplicates."),
    ir.ScalarSubplan: ("subplan_evaluation", "Return NULL for no rows. A demanded second row raises a cardinality error."),
    ir.ExistsSubplan: ("subplan_evaluation", "Test for a present matching row. The result is a non-nullable Boolean."),
    ir.InSubplan: ("subplan_evaluation", "Test membership. A match wins over any unknown comparison."),
}

_AGGREGATE_GUIDE = {
    "avg": "Check the sum, count and final division under the selected numeric semantics.",
    "count": "Count contributing rows. COUNT(*) also includes rows with NULL fields.",
    "distinct": "Return a grouping-key alias from DistinctAll.",
    "max": "Select the greatest contributing value.",
    "min": "Select the least contributing value.",
    "some": "Take the first non-NULL input in the common visitation order.",
    "stddev_samp": "Use the binary64 sample deviation state with mean, count and squared deviations.",
    "sum": "Reduce contributing values with the selected type and overflow rules.",
}

_CONNECTION_GUIDE = {
    "map": "Pass each partition to the corresponding task.",
    "stream_lookup": "Pass each probe partition to the corresponding lookup task.",
    "broadcast": "Give every consumer task the gathered producer rows.",
    "hash_shuffle": "Route each row to one task using its declared hash keys.",
    "union_all": "Gather to one task or assign producer partitions to parallel consumers.",
    "merge": "Merge ordered streams into one sequence, preserving each input order.",
}


def _node_row(node):
    module, meaning = _NODE_GUIDE[node]
    names = ", ".join(field.name for field in fields(node))
    return node.__name__, f"rbo_verifier/{module}.py", names, meaning


def _join_row(name):
    layout = join.shape(name)
    left, right = layout.payloads
    return (name, "yes" if layout.pairs else "no",
            layout.left.value if layout.left else "-", layout.right.value if layout.right else "-",
            left.value, right.value)


def _nodes():
    for union, title, note in (
        (ir.PlanNode, "Relational nodes",
         "Logical windows are projects with window expressions. Column order and output names are observable."),
        (ir.Subplan, "Logical subplans",
         "Consumers bind a value to an outer row. Eliminate all subplans before the physical stage graph."),
    ):
        yield Table(title, note, ("IR class", "Source", "Fields", "Interpretation"),
                    tuple(map(_node_row, get_args(union))))
    yield Table(
        "Join rows",
        "A pair needs two present rows and a TRUE condition. Each side can also emit its own row once, "
        "according to whether any pair matched. NULL extension changes the opposite side's columns.",
        ("Kind", "Pairs", "Left alone", "Right alone", "Left output", "Right output"),
        tuple(map(_join_row, join.SHAPES)),
        sources=("join", "plan_schema"),
    )
    yield Table(
        "Aggregate functions",
        "The state column names the required IR descriptor. Admission checks input types, nullability, "
        "distinctness, phases and state flow separately.",
        ("Function", "State", "Interpretation"),
        tuple((name, ir.AGGREGATE_STATES[name].__name__ if name in ir.AGGREGATE_STATES else "-", _AGGREGATE_GUIDE[name])
              for name in sorted(ir.AGGREGATE_FUNCTIONS)),
        sources=("aggregate_types", "aggregate"),
    )
    yield Table(
        "Operator settings",
        "Only applicable settings are legal on each operator.",
        ("Setting", "Names"),
        (("Phase", _names(ir.OPERATOR_PHASES)), ("Hash function", _names(ir.HASH_FUNCTIONS))),
    )
    yield Table(
        "Stage connections",
        f"At most {TASKS} tasks per stage. Every stream occurrence has a producer port and a consumer slot.",
        ("Kind", "Required settings", "Routing"),
        tuple((name, _names(settings), _CONNECTION_GUIDE[name])
              for name, settings in ir.STAGE_CONNECTION_FIELDS.items()),
        sources=("stage_validation", "stages"),
    )


def _limits():
    yield Table(
        "Input restrictions",
        "Every restriction narrows the claim. Each option can be repeated. "
        "Check the resolved report fields before reusing a result.",
        ("Option", "Report field", "Premise"),
        tuple((option.flag + " " + option.metavar, option.field, option.meaning) for option in RESTRICTIONS),
        sources=("input_options", "bounds"),
    )
    yield Table(
        "Model and admission limits",
        "Selected restrictions on accepted plans. Shape, type and dataflow checks still apply.",
        ("Scope", "Restriction"),
        (
            ("Stage", f"At most {TASKS} tasks."),
            ("Snapshot expression", f"At most {ir.MAX_EXPR_NODES} nodes and depth {ir.MAX_EXPR_DEPTH}."),
            ("Static IN", f"At most {ir.MAX_STATIC_IN_ITEMS} entries."),
            ("Decimal", f"Maximum precision {decimal.MAX_PRECISION}."),
            ("Ranking", f"At most {ir.MAX_WINDOW_RANKS_PER_PROJECT} per Project and "
                        f"{ir.MAX_WINDOW_RANKS_PER_SNAPSHOT} per snapshot."),
            ("Whole partitions", f"At most {ir.MAX_WHOLE_PARTITION_WINDOWS_PER_SNAPSHOT} window leaves."),
            ("TPC-DS Q51 ROWS", f"Exactly {ir.MAX_WINDOW_ROWS_PER_SNAPSHOT} leaves in "
                                f"{ir.MAX_WINDOW_ROWS_PROJECTS_PER_SNAPSHOT} Projects in this specialized encoding."),
        ),
    )
    yield Table(
        "Explicit construction budgets",
        "These limits bound the work of individual encodings. A structural proof can cover a larger database. "
        "Reaching a budget requires another method or an inconclusive result. It never shrinks the reported domain.",
        ("Resource", "Limit"),
        (
            ("Candidate rows", str(construction.MAX_RELATION_ROWS)),
            ("Candidate row pairs", str(construction.MAX_RELATION_ROW_PAIRS)),
            ("Execution alternatives", str(construction.MAX_OUTCOME_ALTERNATIVES)),
            ("Enumerated sequence rows", str(construction.MAX_ENUMERATED_SEQUENCE_ROWS)),
            ("Sorting network comparators", str(construction.MAX_SORT_NETWORK_COMPARATORS)),
            ("Sorting network key columns", str(construction.MAX_SORT_NETWORK_KEY_COLUMNS)),
            ("Sorting network payload cells", str(construction.MAX_SORT_NETWORK_PAYLOAD_CELLS)),
        ),
        sources=("construction",),
    )


_ROUTING = {
    RoutingEvidence.SYMBOLIC: "One permitted task assignment exposes a difference. Check the actual partitioner.",
    RoutingEvidence.INDEPENDENT: "The difference survives every permitted task assignment on this input.",
    RoutingEvidence.HASH_V2: "Two-output DQ HashV2 equations suffice. Unobserved calls and source placement remain free.",
    RoutingEvidence.COLUMN_SHARD: "Two MODULO_N shards have distinct reader tasks. Even independent task numbering "
                                  "for the scan and ColumnShardHashV1 cannot recover agreement.",
}


def _witnesses():
    def evidence(check):
        if check.accepts(None):
            return "Direct SAT"
        return " or ".join(method.code for method in WitnessMethod if check.accepts(method)) or "None"

    yield Table(
        "When a model establishes a counterexample",
        "A model suggesting a difference must satisfy the input domain. "
        "Missing replay evidence leaves the comparison inconclusive.",
        ("Code", "Accepted evidence", "Required check"),
        tuple((check.name, evidence(check), check.value) for check in WitnessCheck),
        sources=("witness_policy", "replay"),
    )
    yield Table(
        "Routing evidence for staged counterexamples",
        "Read witness_routing alongside the witness method. These checks never establish equivalence.",
        ("witness_routing", "What it establishes"),
        tuple((kind.value, _ROUTING[kind]) for kind in RoutingEvidence),
        sources=("dq_hash", "replay"),
    )


def _tables(topic: str):
    if topic == "verdicts":
        yield Table(
            "Verdicts",
            "A row bound caps each base table. Read all table and value restrictions, assumptions and the observation.",
            ("Status", "Interpretation"), tuple(VERDICTS.items()),
        )
        yield Table(
            "Proof origin",
            "Use --explain-proof to see the checked inputs, reductions and residual solver obligations. "
            "The enclosing status decides whether those obligations were discharged.",
            ("proof_origin", "Interpretation"), tuple(o.value for o in Origin), ("evidence", "bound_reports"),
        )
    else:
        tables = {"methods": _methods, "conditions": _conditions, "witnesses": _witnesses, "types": _types,
                  "expressions": _expressions, "nodes": _nodes, "limits": _limits}
        yield from tables[topic]()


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
    if name == types.FLOAT:
        lines.append("Stored Float uses a binary32 payload in explicit binary64 mode.")
    if types.scalar_kind(name) is types.ScalarKind.OPAQUE:
        lines.append("Opaque token. The row model can transport it without interpreting its payload.")
    if fields := products.parse_type(name):
        lines.append(f"Derived product with {len(fields)} fields. Field NULLs are distinct from an outer NULL.")
    if name in types.STRING_TYPES:
        lines.append("Integer ranks encode byte order. Length and function constraints depend on the expression.")
    if name in types.MICROS_PER_UNIT:
        lines.append(f"Microseconds per unit  {types.MICROS_PER_UNIT[name]}")
    return "\n".join(lines)


def _operator_details(topic: str):
    """Match IR classes and corresponding lower-case names, including ambiguous union_all."""
    aliases = {"logical_window": "Project"}
    for node in _NODE_GUIDE:
        name = node.__name__
        alias = "".join("_" + c.lower() if c.isupper() else c for c in name).lstrip("_")
        aliases[alias] = name
    aliases.update(dict.fromkeys(ir.OPERATOR_PHASES, "Phase"))
    aliases.update(dict.fromkeys(ir.HASH_FUNCTIONS, "Hash function"))
    names = {topic, aliases.get(topic)}
    for table in _nodes():
        for row in table.rows:
            if row[0] in names:
                lines = [table.title, *(f"{key}  {value}" for key, value in zip(table.headers, row, strict=True))]
                if row[0] in join.SHAPES:
                    layout = join.shape(row[0])
                    lines.extend((
                        "Example inputs  1 left slot, 2 right slots",
                        f"Candidate slots  {layout.candidate_count(1, 2)}",
                        f"Maximum live rows  {layout.max_rows(1, 2)}",
                    ))
                if "Source" not in table.headers:
                    lines.append(textwrap.fill(table.description(False), 96))
                yield "\n".join(lines)


def _expression_details(kind: str, name: str | None = None) -> str:
    facts = effects.TEXT_EFFECTS[name] if name else effects.EFFECTS[kind]
    return (f"Type rule    rbo_verifier/expression_types.py  {TYPE_HANDLERS[kind].__qualname__}\n"
            f"Value rule   rbo_verifier/scalar.py            {VALUE_HANDLERS[kind].__qualname__}\n"
            f"Evaluation   {facts.evaluation.value}, {facts.repeatability.value}\n"
            f"NULL         {facts.nulls.value}\n"
            f"Error check  {facts.failure.value}\n"
            f"Probe reuse  {facts.probe.value} (all operands must also qualify)\n"
            "Source       rbo_verifier/effects.py")


def describe(topic: str | None) -> str:
    if topic is None:
        return OVERVIEW
    if topic in TOPICS:
        return "\n\n".join(table.render(False) for table in _tables(topic))
    if topic in VERDICTS:
        return f"{topic}\n{VERDICTS[topic]}"
    if topic == "proof_origin" or topic == "proof_evidence":
        return tuple(_tables("verdicts"))[1].render(False)
    for origin in Origin:
        if topic == origin.code:
            return f"{topic}\n{origin.value[1]}\nUse --explain-proof for the derivation."
    if checks := tuple(_condition_details(topic)):
        return "\n\n".join(checks)
    if topic in WitnessCheck.__members__:
        return f"{topic}\n{WitnessCheck[topic].value}\n\nSource  rbo_verifier/witness_policy.py"
    for kind in RoutingEvidence:
        if topic == kind.value:
            return f"{topic}\n{_ROUTING[kind]}\n\nSource  rbo_verifier/dq_hash.py"
    for table in _methods():
        for code, source, claim in table.rows:
            if topic == code:
                example = EXAMPLES[code]
                return (f"{code}\n{claim}\n\n{table.title}\n{table.note}\nSource  {source}\n"
                        f"Review  TRUSTED_CORE.md  {example.heading}\nExample  {example.path}\n\n"
                        f"From the verification directory with RBO_Z3 set\n{example.command}")
    if types.is_scalar_type(topic) or topic == types.VOID:
        return _describe_type(topic)
    if topic in LIST_TYPES:
        return f"{topic}\nExternal parameter for IN membership only."
    if signature := operations.OPERATIONS.get(topic):
        result = "declared" if signature.declares_result else "inferred"
        return (f"{topic}\n{signature.group}, arity {signature.arity}, {result} result.\n"
                f"{_expression_details(topic)}")
    if topic in operations.TEXT_ARITIES:
        return (f"{topic}\nNamed text_call with arity {operations.TEXT_ARITIES[topic]}.\n"
                f"{_expression_details('text_call', topic)}")
    if details := tuple(_operator_details(topic)):
        return "\n\n".join(details)
    raise ValueError(f"unrecognized topic or name {topic!r}. Available topics include {_names(TOPICS)}.")


def explain(arguments) -> int:
    parser = argparse.ArgumentParser(description="Look up verifier contracts offline.")
    parser.add_argument("name", nargs="?", help="topic, method, condition, verdict, type, expression, operator or connection")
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
        "Each method code links to the argument for the rule. Its lookup prints a command to run "
        "one test of the rule or a required premise.",
        "Regenerate this file from the verification directory with "
        "`python3 -m rbo_verifier.reference > contracts/CATALOG.md`.",
    ]
    parts.extend(table.render(True) for topic in TOPICS for table in _tables(topic))
    return "\n\n".join(parts) + "\n"


if __name__ == "__main__":
    print(markdown(), end="")
