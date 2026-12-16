import os
import unittest
from itertools import product

try:
    import yatest.common as yatest_common
except ImportError:
    yatest_common = None

from ydb.core.kqp.opt.rbo.verification.rbo_verifier import smt
from ydb.core.kqp.opt.rbo.verification.rbo_verifier import verify as verifier
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import (
    Column,
    Expr,
    OPAQUE_FINGERPRINT_PREFIX,
    RESTRICTED_CONCAT_FINGERPRINT_PREFIX,
    SnapshotError,
    checked_concat_corridor,
    parse_snapshot,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.relation import (
    Database,
    Evaluator,
    Outcome,
    Relation,
    RelationFamily,
    Row,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.scalar import (
    Encoder,
    Value,
)
from ydb.core.kqp.opt.rbo.verification.rbo_verifier.verify import (
    VerificationError,
    build_problem,
    solve,
)


FINGERPRINT = f"{RESTRICTED_CONCAT_FINGERPRINT_PREFIX}q84-customer-name"
SOLVER = (
    yatest_common.binary_path("contrib/tools/z3/z3")
    if yatest_common is not None
    else os.environ.get("RBO_Z3")
)


def _column(name):
    return {"kind": "column", "column": name}


def _literal(scalar_type, value):
    return {"kind": "literal", "type": scalar_type, "value": value}


def _checked_concat(*columns, fingerprint=FINGERPRINT):
    return {
        "kind": "checked_concat",
        "fingerprint": fingerprint,
        "type": "String",
        "nullable": False,
        "args": [_column(column) for column in columns],
    }


def _table(name="A"):
    return {
        "name": name,
        "columns": [
            {"name": "id", "type": "Int64", "nullable": False},
            {"name": "first", "type": "String", "nullable": True},
            {"name": "last", "type": "String", "nullable": True},
        ],
        "unique_keys": [],
    }


def _logical_snapshot():
    return {
        "format": "ydb-rbo-semantic-snapshot",
        "version": 1,
        "schema": {"tables": [_table()]},
        "plan": {
            "nodes": [
                {
                    "id": "scan",
                    "op": "scan",
                    "table": "A",
                    "columns": [
                        {"source": "id", "output": "a.id"},
                        {"source": "first", "output": "a.first"},
                        {"source": "last", "output": "a.last"},
                    ],
                    "pushed_limit": None,
                },
                {
                    "id": "checked",
                    "op": "project",
                    "input": "scan",
                    "ordered": False,
                    "columns": [
                        {"output": "id", "expression": _column("a.id")},
                        {
                            "output": "name",
                            "expression": _checked_concat("a.last", "a.first"),
                        },
                    ],
                },
                {
                    "id": "sort",
                    "op": "sort",
                    "input": "checked",
                    "order": [
                        {
                            "column": "id",
                            "ascending": True,
                            "nulls_first": False,
                        }
                    ],
                    "limit": None,
                    "phase": "undefined",
                },
                {
                    "id": "alias",
                    "op": "project",
                    "input": "sort",
                    "ordered": True,
                    "columns": [
                        {"output": "id", "expression": _column("id")},
                        {"output": "result", "expression": _column("name")},
                    ],
                },
                {
                    "id": "limit",
                    "op": "limit",
                    "input": "alias",
                    "count": _literal("Uint64", 100),
                    "offset": None,
                    "phase": "undefined",
                },
            ],
            "root": "limit",
            "output": ["id", "result"],
            "subplans": [],
        },
        "stage_graph": None,
    }


def _root_project_snapshot():
    raw = _logical_snapshot()
    raw["plan"]["nodes"] = raw["plan"]["nodes"][:2]
    raw["plan"]["root"] = "checked"
    raw["plan"]["output"] = ["id", "name"]
    return raw


def _staged_snapshot():
    raw = _root_project_snapshot()
    raw["stage_graph"] = {
        "root_stage": "root",
        "stages": [
            {
                "id": "source",
                "nodes": ["scan"],
                "inputs": [],
                "outputs": [{"index": 0, "node": "scan"}],
                "source_storage": "column",
            },
            {
                "id": "root",
                "nodes": ["checked"],
                "inputs": ["scan"],
                "outputs": [{"index": 0, "node": "checked"}],
                "source_storage": None,
            },
        ],
        "edges": [
            {
                "id": "input",
                "producer": "source",
                "consumer": "root",
                "occurrence": 0,
                "producer_output": 0,
                "consumer_input": 0,
                "kind": "map",
            }
        ],
        "assumptions": [],
    }
    return raw


def _staged_top_snapshot():
    physical = _logical_snapshot()
    _, _, sort, _, limit = physical["plan"]["nodes"]
    sort.update(phase="intermediate", limit=limit["count"])
    limit["phase"] = "final"
    graph = _staged_snapshot()["stage_graph"]
    graph["stages"][0].update(nodes=["scan", "checked", "sort"], outputs=[{"index": 0, "node": "sort"}])
    graph["stages"][1].update(nodes=["alias", "limit"], inputs=["sort"], outputs=[{"index": 0, "node": "limit"}])
    graph["edges"][0].update(kind="merge", order=sort["order"])
    physical["stage_graph"] = graph
    return physical


def _native_concat(raw, delimiter=", ", *, fallback="", reverse=False, repeat_first=False, prefix="a", last=None):
    from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan

    def name(column):
        return {"kind": "if_present", "optional": _column(column), "present": {"kind": "bound", "depth": 0},
                "missing": _literal("String", fallback), "type": "String", "nullable": False}

    def concat(left, right):
        return {"kind": "text_call", "name": "Concat", "args": [left, right], "type": "String", "nullable": False}

    left, right = last or prefix + ".last", prefix + ".first"
    if reverse:
        left, right = right, left
    payload = concat(concat(name(left), _literal("String", delimiter)), name(right))
    producer = next(n for n in raw["plan"]["nodes"] if n["id"] == "checked")
    producer["columns"][1]["expression"] = concat(payload, name(right)) if repeat_first else payload
    return ValidatedPlan(parse_snapshot(raw))


def _staged_alias_snapshot():
    raw = _staged_snapshot()
    raw["plan"]["nodes"].append({
        "id": "alias", "op": "project", "input": "checked", "ordered": True,
        "columns": [{"output": "id", "expression": _column("id")},
                    {"output": "result", "expression": _column("name")}],
    })
    raw["plan"]["root"] = "alias"
    raw["plan"]["output"] = ["id", "result"]
    raw["stage_graph"]["stages"][1]["nodes"].append("alias")
    raw["stage_graph"]["stages"][1]["outputs"][0]["node"] = "alias"
    return raw


def _six_scan_snapshot(*, split_name=False):
    tables = [_table("T0")]
    tables.extend(
        {
            "name": f"T{index}",
            "columns": [
                {"name": "id", "type": "Int64", "nullable": False}
            ],
            "unique_keys": [],
        }
        for index in range(1, 6)
    )
    scans = [
        {
            "id": f"scan{index}",
            "op": "scan",
            "table": f"T{index}",
            "columns": (
                [
                    {"source": "id", "output": "t0.id"},
                    {"source": "first", "output": "t0.first"},
                    {"source": "last", "output": "t0.last"},
                ]
                if index == 0
                else [{"source": "id", "output": f"t{index}.id"}]
            ),
            "pushed_limit": None,
        }
        for index in range(6)
    ]
    if split_name:
        tables[1]["columns"].append({"name": "last", "type": "String", "nullable": True})
        scans[1]["columns"].append({"source": "last", "output": "t1.last"})
    joins = []
    left = "scan0"
    for index in range(1, 6):
        node_id = f"join{index}"
        joins.append(
            {
                "id": node_id,
                "op": "join",
                "left": left,
                "right": f"scan{index}",
                "kind": "cross",
                "keys": [],
                "predicate": _literal("Bool", True),
            }
        )
        left = node_id
    nodes = [
        *scans,
        *joins,
        {
            "id": "filter",
            "op": "filter",
            "input": left,
            "predicate": _literal("Bool", True),
        },
        {
            "id": "checked",
            "op": "project",
            "input": "filter",
            "ordered": False,
            "columns": [
                {"output": "id", "expression": _column("t0.id")},
                {
                    "output": "name",
                    "expression": _checked_concat("t1.last" if split_name else "t0.last", "t0.first"),
                },
            ],
        },
        {
            "id": "sort",
            "op": "sort",
            "input": "checked",
            "order": [
                {
                    "column": "id",
                    "ascending": True,
                    "nulls_first": False,
                }
            ],
            "limit": None,
            "phase": "undefined",
        },
        {
            "id": "limit",
            "op": "limit",
            "input": "sort",
            "count": _literal("Uint64", 100),
            "offset": None,
            "phase": "undefined",
        },
    ]
    return {
        "format": "ydb-rbo-semantic-snapshot",
        "version": 1,
        "schema": {"tables": tables},
        "plan": {
            "nodes": nodes,
            "root": "limit",
            "output": ["id", "name"],
            "subplans": [],
        },
        "stage_graph": None,
    }


def _name_product(inner, *, top=False, unique=True, mutation=None):
    """Match one key in the first join. The last scan can repeat that match."""
    raw = _six_scan_snapshot()
    tables = raw["schema"]["tables"][:3]
    if unique:
        tables[1]["unique_keys"] = [{"columns": ["id"], "nulls_distinct": True}]
    raw["schema"]["tables"] = tables
    plan = raw["plan"]
    nodes = plan["nodes"]
    first, second = nodes[6:8]
    gate, project, sort, limit = nodes[-4:]
    terms = []
    for join, left, right in ((first, "t0.id", "t1.id"), (second, "t1.id", "t2.id")):
        if inner:
            join.update(kind="inner", keys=[{"left": left, "right": right, "equal_nulls": False}])
        else:
            terms.append({"kind": "eq", "left": _column(left), "right": _column(right)})
    plan["nodes"] = [*nodes[:3], first, second]
    if not inner:
        gate.update(input=second["id"], predicate={"kind": "and", "args": terms})
        plan["nodes"].append(gate)
    if mutation == "join":
        second["predicate"] = _literal("Bool", False)
    plan["nodes"][-1]["id"] = project["input"] = "rows"
    plan["nodes"].extend((project, sort))
    sort["order"][0]["ascending"] = mutation != "order"
    limit["count"] = _literal("Uint64", 2 if mutation == "limit" else 1)
    if top:
        sort["limit"] = limit["count"]
        plan["root"] = sort["id"]
    else:
        plan["nodes"].append(limit)
    return _native_concat(raw, delimiter="; " if mutation == "separator" else ", ",
                          prefix="t0", reverse=mutation == "operands").snapshot


class CheckedConcatIrTest(unittest.TestCase):
    def test_stored_text_types_are_admitted_without_erasing_type_identity(self):
        for types, result_type in ((("Utf8", "Utf8"), "Utf8"), (("Utf8", "Utf8"), "String"),
                                   (("String", "Utf8"), "String"), (("Utf8", "String"), "String")):
            with self.subTest(types=types, result_type=result_type):
                raw = _root_project_snapshot()
                for column, type_name in zip(raw["schema"]["tables"][0]["columns"][1:], types):
                    column["type"] = type_name
                raw["plan"]["nodes"][1]["columns"][1]["expression"]["type"] = result_type
                snapshot = parse_snapshot(raw)
                corridor = checked_concat_corridor(snapshot)
                self.assertIsNotNone(corridor)
                self.assertEqual(snapshot.plan.node_map()["checked"].columns[1].expression.result_type, result_type)

    def test_utf8_result_cannot_hide_a_string_input(self):
        raw = _root_project_snapshot()
        raw["plan"]["nodes"][1]["columns"][1]["expression"]["type"] = "Utf8"
        with self.assertRaisesRegex(SnapshotError, "Utf8 checked_concat cannot consume a stored String"):
            parse_snapshot(raw)

    def test_exact_logical_corridor_is_admitted(self):
        snapshot = parse_snapshot(_logical_snapshot())
        corridor = checked_concat_corridor(snapshot)

        self.assertIsNotNone(corridor)
        self.assertEqual(corridor.producer.id, "checked")
        self.assertEqual(corridor.output, "name")
        self.assertEqual(
            [selector.id for selector in corridor.selectors],
            ["limit"],
        )

    def test_exact_staged_root_is_admitted(self):
        snapshot = parse_snapshot(_staged_snapshot())
        corridor = checked_concat_corridor(snapshot)

        self.assertIsNotNone(corridor)
        self.assertEqual(corridor.producer.id, "checked")
        self.assertEqual(corridor.selectors, ())

    def test_result_fingerprint_and_arguments_are_strict(self):
        mutations = (
            (
                "result type",
                lambda expression: expression.update(type="Bool"),
                "result must be non-null String",
            ),
            (
                "nullable result",
                lambda expression: expression.update(nullable=True),
                "result must be non-null String",
            ),
            (
                "no arguments",
                lambda expression: expression.update(args=[]),
                "one or two stored-text arguments",
            ),
            (
                "three arguments",
                lambda expression: expression.update(
                    args=[_column("a.last"), _column("a.first"), _column("a.id")]
                ),
                "one or two stored-text arguments",
            ),
            (
                "generic opaque root",
                lambda expression: expression.update(
                    fingerprint=(
                        f"{OPAQUE_FINGERPRINT_PREFIX}"
                        "node:8:callable;content:4:Just;identity"
                    )
                ),
                "audited root-Concat fingerprint prefix",
            ),
            (
                "empty identity",
                lambda expression: expression.update(
                    fingerprint=RESTRICTED_CONCAT_FINGERPRINT_PREFIX
                ),
                "non-empty identity suffix",
            ),
            (
                "scalar argument",
                lambda expression: expression["args"].__setitem__(
                    0, _literal("String", "last")
                ),
                "direct column references",
            ),
            (
                "duplicate argument",
                lambda expression: expression.update(
                    args=[_column("a.last"), _column("a.last")]
                ),
                "distinct columns",
            ),
            (
                "non-String argument",
                lambda expression: expression["args"].__setitem__(
                    0, _column("a.id")
                ),
                "stored String or Utf8 columns",
            ),
        )
        for label, mutate, message in mutations:
            with self.subTest(label=label):
                raw = _root_project_snapshot()
                expression = raw["plan"]["nodes"][1]["columns"][1]["expression"]
                mutate(expression)
                with self.assertRaisesRegex(SnapshotError, message):
                    parse_snapshot(raw)

    def test_expression_must_be_one_complete_top_level_projection(self):
        raw = _root_project_snapshot()
        projection = raw["plan"]["nodes"][1]["columns"][1]
        checked = projection["expression"]
        projection["expression"] = {
            "kind": "opaque",
            "fingerprint": "wrapper",
            "type": "String",
            "nullable": False,
            "args": [checked],
        }

        with self.assertRaisesRegex(
            SnapshotError,
            "one complete top-level Project expression",
        ):
            parse_snapshot(raw)

    def test_arguments_must_be_physical_project_inputs(self):
        raw = _root_project_snapshot()
        raw["schema"]["tables"].append(
            {
                "name": "B",
                "columns": [
                    {"name": "text", "type": "String", "nullable": True}
                ],
                "unique_keys": [],
            }
        )
        raw["plan"]["nodes"].append(
            {
                "id": "sub_scan",
                "op": "scan",
                "table": "B",
                "columns": [{"source": "text", "output": "sub.text"}],
                "pushed_limit": None,
            }
        )
        raw["plan"]["nodes"][1]["columns"][1]["expression"]["args"][0] = (
            _column("$scalar")
        )
        raw["plan"]["subplans"].append(
            {
                "binding": "$scalar",
                "kind": "scalar",
                "root": "sub_scan",
                "output": {
                    "column": "sub.text",
                    "type": "String",
                    "nullable": True,
                },
                "type": "String",
                "nullable": True,
                "dependencies": [],
                "consumers": ["checked"],
            }
        )

        with self.assertRaisesRegex(
            SnapshotError,
            "checked_concat arguments must be physical Project input columns",
        ):
            parse_snapshot(raw)

    def test_expression_is_rejected_outside_a_project(self):
        raw = _root_project_snapshot()
        raw["plan"]["nodes"][1]["columns"][1]["expression"] = _column(
            "a.last"
        )
        raw["plan"]["nodes"].insert(
            1,
            {
                "id": "filter",
                "op": "filter",
                "input": "scan",
                "predicate": {
                    "kind": "opaque",
                    "fingerprint": "observes-checked-concat",
                    "type": "Bool",
                    "nullable": False,
                    "args": [_checked_concat("a.last", "a.first")],
                },
            },
        )
        raw["plan"]["nodes"][2]["input"] = "filter"

        with self.assertRaisesRegex(
            SnapshotError,
            "only as a top-level Project expression",
        ):
            parse_snapshot(raw)

    def test_logical_corridor_rejects_observation_or_row_discard(self):
        mutations = (
            (
                "sort key",
                lambda raw: raw["plan"]["nodes"][2]["order"][0].update(
                    column="name"
                ),
                "may not be consumed as a Sort key",
            ),
            (
                "computed alias",
                lambda raw: raw["plan"]["nodes"][3]["columns"][1].update(
                    expression={
                        "kind": "opaque",
                        "fingerprint": "observe-name",
                        "type": "String",
                        "nullable": False,
                        "args": [_column("name")],
                    }
                ),
                "one direct column transport",
            ),
            (
                "zero offset",
                lambda raw: raw["plan"]["nodes"][4].update(
                    offset=_literal("Uint64", 0)
                ),
                "does not cross a rootward Limit with an offset",
            ),
            (
                "positive offset",
                lambda raw: raw["plan"]["nodes"][4].update(
                    offset=_literal("Uint64", 1)
                ),
                "does not cross a rootward Limit with an offset",
            ),
            (
                "cardinality error",
                lambda raw: raw["plan"]["nodes"][4].update(
                    ensure_at_most_one=True
                ),
                "does not cross an error-bearing Limit",
            ),
            (
                "not returned",
                lambda raw: raw["plan"].update(output=["id"]),
                "output must be returned",
            ),
        )
        for label, mutate, message in mutations:
            with self.subTest(label=label):
                raw = _logical_snapshot()
                mutate(raw)
                with self.assertRaisesRegex(SnapshotError, message):
                    parse_snapshot(raw)

    def test_staged_checked_concat_allows_pure_result_projection(self):
        snapshot = parse_snapshot(_staged_alias_snapshot())
        corridor = checked_concat_corridor(snapshot)
        self.assertEqual(corridor.producer.id, "checked")
        self.assertEqual(corridor.selectors, ())

    def test_checked_concat_copy_retains_and_audits_the_original_column(self):
        for staged in (False, True):
            with self.subTest(staged=staged):
                raw = _staged_alias_snapshot()
                alias = raw["plan"]["nodes"][-1]
                alias["columns"].append({"output": "name", "expression": _column("name")})
                if not staged:
                    raw["stage_graph"] = None
                snapshot = parse_snapshot(raw)
                self.assertEqual(checked_concat_corridor(snapshot).producer.id, "checked")

                # The next copy deliberately reads the retained original, not
                # the first alias. Both remain part of the audited lineage.
                raw["plan"]["nodes"].append({
                    "id": "copy_again", "op": "project", "input": "alias", "ordered": True,
                    "columns": [
                        {"output": "id", "expression": _column("id")},
                        {"output": "name", "expression": _column("name")},
                        {"output": "result", "expression": _column("result")},
                        {"output": "answer", "expression": _column("name")},
                    ],
                })
                raw["plan"]["root"] = "copy_again"
                raw["plan"]["output"] = ["id", "answer"]
                if staged:
                    stage = raw["stage_graph"]["stages"][1]
                    stage["nodes"].append("copy_again")
                    stage["outputs"][0]["node"] = "copy_again"
                self.assertEqual(checked_concat_corridor(parse_snapshot(raw)).producer.id, "checked")

    def test_checked_concat_rejects_transforming_a_retained_original(self):
        raw = _staged_alias_snapshot()
        raw["stage_graph"] = None
        raw["plan"]["nodes"][-1]["columns"].append({"output": "name", "expression": _column("name")})
        raw["plan"]["nodes"].append({
            "id": "transform", "op": "project", "input": "alias", "ordered": True,
            "columns": [
                {"output": "id", "expression": _column("id")},
                {"output": "result", "expression": _column("result")},
                {"output": "changed", "expression": {"kind": "exists", "arg": _column("name")}},
            ],
        })
        raw["plan"]["root"] = "transform"
        with self.assertRaisesRegex(SnapshotError, "one direct column transport"):
            parse_snapshot(raw)

    def test_staged_checked_concat_rejects_computation_selectors_and_fanout(self):
        for mutation in ("computation", "limit", "duplicate", "not_returned"):
            with self.subTest(mutation=mutation):
                raw = _staged_alias_snapshot()
                alias = raw["plan"]["nodes"][-1]
                if mutation == "computation":
                    alias["columns"][0]["expression"] = _literal("Int64", 0)
                    message = "only pure column Projects"
                elif mutation == "limit":
                    raw["plan"]["nodes"][-1] = {
                        "id": "alias", "op": "limit", "input": "checked",
                        "count": _literal("Uint64", 1), "offset": None, "phase": "undefined",
                    }
                    raw["plan"]["output"] = ["id", "name"]
                    message = "only pure column Projects"
                elif mutation == "duplicate":
                    alias["columns"].append({"output": "extra", "expression": _column("name")})
                    message = "one direct column transport"
                else:
                    raw["plan"]["output"] = ["id"]
                    message = "output must be returned"
                with self.assertRaisesRegex(SnapshotError, message):
                    parse_snapshot(raw)

    def test_staged_checked_concat_rejects_transport_across_stage_boundary(self):
        raw = _staged_alias_snapshot()
        graph = raw["stage_graph"]
        graph["stages"][1]["nodes"] = ["checked"]
        graph["stages"][1]["outputs"][0]["node"] = "checked"
        graph["stages"].append({
            "id": "result", "nodes": ["alias"], "inputs": ["checked"],
            "outputs": [{"index": 0, "node": "alias"}], "source_storage": None,
        })
        graph["edges"].append({
            "id": "result_input", "producer": "root", "consumer": "result",
            "occurrence": 0, "producer_output": 0, "consumer_input": 0, "kind": "map",
        })
        graph["root_stage"] = "result"
        with self.assertRaisesRegex(SnapshotError, "must belong to the final stage"):
            parse_snapshot(raw)

    def test_corridor_rejects_filter_join_and_fanout_consumers(self):
        def filtered():
            raw = _root_project_snapshot()
            raw["plan"]["nodes"].append(
                {
                    "id": "filter",
                    "op": "filter",
                    "input": "checked",
                    "predicate": _literal("Bool", True),
                }
            )
            raw["plan"]["root"] = "filter"
            return raw

        def joined(*, fanout):
            raw = _root_project_snapshot()
            if fanout:
                raw["plan"]["nodes"].append(
                    {
                        "id": "branch",
                        "op": "project",
                        "input": "checked",
                        "ordered": False,
                        "columns": [
                            {"output": "b.id", "expression": _column("id")},
                            {
                                "output": "b.name",
                                "expression": _column("name"),
                            },
                        ],
                    }
                )
                right = "branch"
            else:
                raw["schema"]["tables"].append(
                    {
                        "name": "B",
                        "columns": [
                            {"name": "id", "type": "Int64", "nullable": False}
                        ],
                        "unique_keys": [],
                    }
                )
                raw["plan"]["nodes"].append(
                    {
                        "id": "right",
                        "op": "scan",
                        "table": "B",
                        "columns": [{"source": "id", "output": "b.id"}],
                        "pushed_limit": None,
                    }
                )
                right = "right"
            raw["plan"]["nodes"].append(
                {
                    "id": "join",
                    "op": "join",
                    "left": "checked",
                    "right": right,
                    "kind": "cross",
                    "keys": [],
                    "predicate": _literal("Bool", True),
                }
            )
            raw["plan"]["root"] = "join"
            return raw

        for label, raw, message in (
            (
                "filter",
                filtered(),
                "supports only direct Projects, Sort, and offset-free Limit",
            ),
            (
                "join",
                joined(fanout=False),
                "supports only direct Projects, Sort, and offset-free Limit",
            ),
            (
                "fanout",
                joined(fanout=True),
                "must have exactly one consumer",
            ),
        ):
            with self.subTest(label=label):
                with self.assertRaisesRegex(SnapshotError, message):
                    parse_snapshot(raw)


class CheckedConcatScalarTest(unittest.TestCase):
    @staticmethod
    def _expression(kind="checked_concat", fingerprint=FINGERPRINT, args=None):
        return Expr(
            kind=kind,
            fingerprint=fingerprint,
            result_type="String",
            nullable=False,
            args=(
                args
                if args is not None
                else (
                    Expr(kind="column", column="last"),
                    Expr(kind="column", column="first"),
                )
            ),
        )

    def test_value_identity_is_shared_with_the_same_opaque_concat(self):
        script = smt.Script()
        scalar = Encoder(script)
        row = {
            "last": Value("String", smt.FALSE, smt.int_value(7)),
            "first": Value("String", smt.TRUE, smt.int_value(91)),
        }
        checked = scalar.evaluate(self._expression(), row)
        opaque = scalar.evaluate(self._expression(kind="opaque"), row)

        self.assertEqual(checked, opaque)
        self.assertIs(checked.is_null, smt.FALSE)

    def test_failure_is_shared_and_uses_canonical_ordered_arguments(self):
        script = smt.Script()
        scalar = Encoder(script)
        expression = self._expression()
        first_row = {
            "last": Value("String", smt.TRUE, smt.int_value(7)),
            "first": Value("String", smt.FALSE, smt.int_value(3)),
        }
        same_canonical_row = {
            "last": Value("String", smt.TRUE, smt.int_value(99)),
            "first": Value("String", smt.FALSE, smt.int_value(3)),
        }

        failure = scalar.checked_concat_failure(expression, first_row)
        self.assertEqual(
            failure,
            scalar.checked_concat_failure(expression, same_canonical_row),
        )
        self.assertEqual(failure.sort, smt.BOOL)

        renamed = self._expression(
            args=(
                Expr(kind="column", column="family"),
                Expr(kind="column", column="given"),
            )
        )
        renamed_row = {
            "family": first_row["last"],
            "given": first_row["first"],
        }
        self.assertEqual(
            failure,
            scalar.checked_concat_failure(renamed, renamed_row),
        )
        self.assertEqual(
            scalar.evaluate(expression, first_row),
            scalar.evaluate(renamed, renamed_row),
        )

        reversed_arguments = self._expression(
            args=tuple(reversed(expression.args))
        )
        self.assertNotEqual(
            failure,
            scalar.checked_concat_failure(reversed_arguments, first_row),
        )
        self.assertNotEqual(
            failure.operation,
            scalar.checked_concat_failure(
                self._expression(
                    fingerprint=f"{RESTRICTED_CONCAT_FINGERPRINT_PREFIX}other"
                ),
                first_row,
            ).operation,
        )


class CheckedConcatEvaluationTest(unittest.TestCase):
    def test_project_failure_is_eager_for_each_present_input_row(self):
        snapshot = parse_snapshot(_root_project_snapshot())
        script = smt.Script()
        scalar = Encoder(script)
        present = script.fresh_constant("present", smt.BOOL)
        source_row = Row(
            present,
            {
                "a.id": Value("Int64", smt.FALSE, smt.ONE),
                "a.first": Value("String", smt.TRUE, smt.int_value(17)),
                "a.last": Value("String", smt.FALSE, smt.int_value(29)),
            },
        )
        source = RelationFamily(
            (
                Outcome(
                    smt.TRUE,
                    Relation(
                        (
                            Column("a.id", "Int64", False),
                            Column("a.first", "String", True),
                            Column("a.last", "String", True),
                        ),
                        (source_row,),
                    ),
                    smt.FALSE,
                ),
            )
        )
        outcome = Evaluator(
            snapshot,
            Database(snapshot, 0, script),
            scalar,
            node_overrides={"scan": source},
        ).root().outcomes[0]
        expression = snapshot.plan.node_map()["checked"].columns[1].expression

        self.assertEqual(
            outcome.error,
            smt.and_(
                present,
                scalar.checked_concat_failure(expression, source_row.values),
            ),
        )
        result = outcome.relation.rows[0].values["name"]
        opaque = Expr(
            kind="opaque",
            fingerprint=expression.fingerprint,
            result_type="String",
            nullable=False,
            args=expression.args,
        )
        self.assertEqual(result, scalar.evaluate(opaque, source_row.values))

    def test_eager_failure_survives_a_limiting_sort_that_discards_the_row(self):
        # The reference evaluator preserves errors on its materialized input.
        # The public proof separately checks demand on the runtime sort path.
        raw = _root_project_snapshot()
        raw["plan"]["nodes"].append(
            {
                "id": "tail_sort",
                "op": "sort",
                "input": "checked",
                "order": [
                    {
                        "column": "id",
                        "ascending": True,
                        "nulls_first": False,
                    }
                ],
                "limit": _literal("Uint64", 0),
                "phase": "undefined",
            }
        )
        raw["plan"]["root"] = "tail_sort"
        snapshot = parse_snapshot(raw)
        script = smt.Script()
        scalar = Encoder(script)
        present = script.fresh_constant("present", smt.BOOL)
        source_row = Row(
            present,
            {
                "a.id": Value("Int64", smt.FALSE, smt.ONE),
                "a.first": Value("String", smt.FALSE, smt.int_value(17)),
                "a.last": Value("String", smt.FALSE, smt.int_value(29)),
            },
        )
        source = RelationFamily(
            (
                Outcome(
                    smt.TRUE,
                    Relation(
                        (
                            Column("a.id", "Int64", False),
                            Column("a.first", "String", True),
                            Column("a.last", "String", True),
                        ),
                        (source_row,),
                    ),
                    smt.FALSE,
                ),
            )
        )
        family = Evaluator(
            snapshot,
            Database(snapshot, 0, script),
            scalar,
            node_overrides={"scan": source},
        ).root()
        expression = snapshot.plan.node_map()["checked"].columns[1].expression
        expected_error = smt.and_(
            present,
            scalar.checked_concat_failure(expression, source_row.values),
        )

        self.assertTrue(family.outcomes)
        self.assertTrue(
            all(outcome.error == expected_error for outcome in family.outcomes)
        )
        self.assertTrue(
            all(
                all(row.present is smt.FALSE for row in outcome.relation.rows)
                for outcome in family.outcomes
            )
        )


class CheckedConcatCardinalityGateTest(unittest.TestCase):
    def test_q84_six_scan_bound_admits_two_rows_and_rejects_three(self):
        snapshot = parse_snapshot(_six_scan_snapshot())

        verifier._check_checked_concat_eager_bound(snapshot, 2)
        with self.assertRaisesRegex(
            VerificationError,
            "487 rows at row bound 3.*exceeding Limit 'limit' bound 100",
        ):
            verifier._check_checked_concat_eager_bound(snapshot, 3)

    def test_one_representative_per_source_row_is_enough(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds

        raw = _six_scan_snapshot()
        caps = {f"T{i}": 1 for i in range(2, 6)}
        caps.update(T0=2, T1=99)
        snapshot = parse_snapshot(raw)
        verifier._check_checked_concat_eager_bound(snapshot, TableRowBounds(10**6, caps))
        with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
            verifier._check_checked_concat_eager_bound(snapshot, TableRowBounds(10**6, {**caps, "T1": 100}))
        verifier._check_checked_concat_eager_bound(snapshot, TableRowBounds(10**6, {"T0": 1}))
        # Splitting the two name fields across scans breaks the shared origin.
        raw = _six_scan_snapshot(split_name=True)
        with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
            verifier._check_checked_concat_eager_bound(parse_snapshot(raw), TableRowBounds(10**6, {"T0": 1}))

    def test_fixed_name_repeated_by_arbitrary_joins_requires_one_slot(self):
        raw = _six_scan_snapshot(split_name=True)
        predicates = [{"kind": "eq", "left": _column(field), "right": _literal("String", value)}
                      for field, value in (("t0.first", "Ann"), ("t1.last", "Lee"))]
        selected = next(n for n in raw["plan"]["nodes"] if n["id"] == "filter")
        selected["predicate"] = {"kind": "and", "args": predicates}
        raw["plan"]["nodes"][-1]["count"] = _literal("Uint64", 1)
        verifier._check_checked_concat_eager_bound(parse_snapshot(raw), 10**18)
        selected["predicate"] = predicates[0]
        with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
            verifier._check_checked_concat_eager_bound(parse_snapshot(raw), 10**18)

    def test_one_copy_of_each_pair_of_source_rows_is_enough(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds

        snapshot = parse_snapshot(_six_scan_snapshot(split_name=True))
        # Of four possible combinations, at most three can hide the fourth.
        caps = {"T0": 2, "T1": 2, "T2": 33, "T3": 1, "T4": 1, "T5": 1}
        verifier._check_checked_concat_eager_bound(snapshot, TableRowBounds(10**18, caps))
        with self.assertRaisesRegex(VerificationError, "103 rows .*exceeding Limit"):
            verifier._check_checked_concat_eager_bound(snapshot, TableRowBounds(10**18, {**caps, "T2": 34}))

    def test_limiting_sort_uses_the_same_bound(self):
        raw = _six_scan_snapshot()
        raw["plan"]["nodes"][-2]["limit"] = _literal("Uint64", 100)
        raw["plan"]["nodes"].pop()
        raw["plan"]["root"] = "sort"
        snapshot = parse_snapshot(raw)

        verifier._check_checked_concat_eager_bound(snapshot, 2)
        with self.assertRaisesRegex(
            VerificationError,
            "exceeding TopSort 'sort' bound 100",
        ):
            verifier._check_checked_concat_eager_bound(snapshot, 3)

    def test_only_matching_rows_count_toward_hiding_a_source_value(self):
        from dataclasses import replace
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound, TableRowBounds
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Filter

        cross = parse_snapshot(_six_scan_snapshot())
        equal = Expr("eq", (Expr("column", column="t0.id"), Expr("column", column="t1.id")))
        nodes = tuple(replace(n, predicate=equal) if isinstance(n, Filter) else n for n in cross.plan.nodes)
        joined = replace(cross, plan=replace(cross.plan, nodes=nodes))
        caps = {f"T{i}": 1 for i in range(2, 6)}
        for customers, copies, expected in ((10, 11, True), (10, 12, False), (2, 99, True), (2, 100, False)):
            bound = TableRowBounds(10**18, {**caps, "T0": customers},
                                   key_row_bounds=(KeyRowBound("T1", ("id",), copies),))
            with self.subTest(customers=customers, copies=copies):
                if expected:
                    verifier._check_checked_concat_eager_bound(joined, bound)
                else:
                    with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
                        verifier._check_checked_concat_eager_bound(joined, bound)
                with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
                    verifier._check_checked_concat_eager_bound(cross, bound)

        # Each return can match two customers, even when the customer
        # table is large. Fifty returns fit the limit under this reverse cap.
        for returns in (50, 51):
            bound = TableRowBounds(10**18, {**caps, "T1": returns},
                                   key_row_bounds=(KeyRowBound("T0", ("id",), 2),))
            if returns == 50:
                verifier._check_checked_concat_eager_bound(joined, bound)
            else:
                with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
                    verifier._check_checked_concat_eager_bound(joined, bound)
            with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
                verifier._check_checked_concat_eager_bound(cross, bound)

    def test_only_customers_matching_a_dimension_can_hide_a_checked_name(self):
        from dataclasses import replace
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import KeyRowBound, TableRowBounds
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.ir import Filter, UniqueKey

        snapshot = parse_snapshot(_six_scan_snapshot())
        tables = tuple(replace(t, unique_keys=(UniqueKey(("id",), False),)) if t.name == "T2" else t
                       for t in snapshot.tables)
        a, b, d = (Expr("column", column=f"t{i}.id") for i in range(3))
        dimension = Expr("eq", (a, d))
        both = Expr("and", (dimension, Expr("eq", (b, d))))
        for predicate, copies, fits in ((both, 19, True), (both, 20, False), (dimension, 19, False)):
            nodes = tuple(replace(n, predicate=predicate) if isinstance(n, Filter) else n for n in snapshot.plan.nodes)
            joined = replace(snapshot, tables=tables, plan=replace(snapshot.plan, nodes=nodes))
            caps = (KeyRowBound("T0", ("id",), 3), KeyRowBound("T1", ("id",), copies))
            bound = TableRowBounds(10**18, {"T2": 2, "T3": 1, "T4": 1, "T5": 1}, key_row_bounds=caps)
            # At most six customers match. The other five supply at most
            # 95 rows at 19 copies each and can fill the limit at 20.
            with self.subTest(predicate=predicate, copies=copies):
                if fits:
                    verifier._check_checked_concat_eager_bound(joined, bound)
                else:
                    with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
                        verifier._check_checked_concat_eager_bound(joined, bound)

    def test_unknown_producer_spine_fails_closed(self):
        raw = _logical_snapshot()
        raw["plan"]["nodes"].insert(
            1,
            {
                "id": "input_project",
                "op": "project",
                "input": "scan",
                "ordered": False,
                "columns": [
                    {"output": "a.id", "expression": _column("a.id")},
                    {"output": "a.first", "expression": _column("a.first")},
                    {"output": "a.last", "expression": _column("a.last")},
                ],
            },
        )
        raw["plan"]["nodes"][2]["input"] = "input_project"
        snapshot = parse_snapshot(raw)

        with self.assertRaisesRegex(
            VerificationError,
            "q84 Scan/Filter/Cross-or-Inner-Join producer spine.*Project",
        ):
            verifier._check_checked_concat_eager_bound(snapshot, 2)

    def test_public_problem_builder_applies_the_eager_bound(self):
        before = parse_snapshot(_six_scan_snapshot())
        after = parse_snapshot(_staged_snapshot())

        with self.assertRaisesRegex(
            VerificationError,
            "487 rows at row bound 3.*exceeding Limit 'limit' bound 100",
        ):
            build_problem(before, after, 3)


@unittest.skipUnless(SOLVER, "run through ya or set RBO_Z3 for solver tests")
class CheckedConcatProofTest(unittest.TestCase):
    def test_same_selector_sees_the_same_visits_even_when_a_name_can_be_discarded(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bundle import verify_logical_concat_inputs

        for top in (False, True):
            before, after = (_name_product(inner, top=top) for inner in (False, True))
            for a, b in ((before, after), (after, before)):
                with self.subTest(top=top, forward=a is before):
                    problem = verifier.build_transformation_pair_problem(
                        a, b, 10**18, 5000, observation_snapshot=before, structural_only=True)
                    self.assertEqual(problem.proof_method, "logical_checked_concat_congruence")
                    self.assertEqual(problem.observation_kind, "sequence")
                    proved, inputs, kind, _ = verify_logical_concat_inputs(a, b, before, 10**18)
                    self.assertTrue(proved)
                    self.assertEqual(inputs, [])
                    self.assertEqual(kind, "sequence")

    def test_same_visits_need_matching_driver_order_payload_and_selector(self):
        for mutation in ("nonunique", "join", "separator", "operands", "order", "limit", "top"):
            unique = mutation != "nonunique"
            before = _name_product(False, unique=unique)
            after = _name_product(True, unique=unique, top=mutation == "top", mutation=mutation)
            for a, b in ((before, after), (after, before)):
                with self.subTest(mutation=mutation, forward=a is before):
                    self.assertIsNone(verifier.build_transformation_pair_problem(
                        a, b, 10**18, 5000, observation_snapshot=before, structural_only=True))

    def test_lookup_determines_a_name_across_scans_before_fanout(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds

        def endpoint(unique, top):
            raw = _six_scan_snapshot(split_name=True)
            if unique:
                raw["schema"]["tables"][1]["unique_keys"] = [{"columns": ["id"], "nulls_distinct": True}]
            nodes = raw["plan"]["nodes"]
            nodes[6].update(kind="inner", keys=[{"left": "t0.id", "right": "t1.id", "equal_nulls": False}])
            if top:
                limit = nodes.pop()
                nodes[-1]["limit"] = limit["count"]
                raw["plan"]["root"] = "sort"
            return _native_concat(raw, prefix="t0", last="t1.last").snapshot

        for unique in (False, True):
            before, after = endpoint(unique, False), endpoint(unique, True)
            for copies in (99, 100):
                # Only a unique lookup makes both name components constant
                # across all copies of a customer. 100 can hide the other one.
                bound = TableRowBounds(10**18, {"T0": 2, "T2": copies, "T3": 1, "T4": 1, "T5": 1})
                for a, b in ((before, after), (after, before)):
                    with self.subTest(unique=unique, copies=copies, root=a.plan.root):
                        problem = verifier.build_transformation_pair_problem(
                            a, b, bound, 5000, observation_snapshot=before, structural_only=True)
                        if unique and copies == 99:
                            self.assertEqual(problem.proof_method, "logical_checked_concat_congruence")
                        else:
                            self.assertIsNone(problem)

    def test_logical_concat_through_filter_reordering_and_top_requires_each_input_tuple(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bounds import TableRowBounds
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bundle import verify_logical_concat_inputs

        before = _native_concat(_six_scan_snapshot(), prefix="t0").snapshot
        raw = _six_scan_snapshot()
        nodes = raw["plan"]["nodes"]
        # Reverse the first product and turn a full sort plus LIMIT into a top.
        nodes[6].update(left="scan1", right="scan0")
        limit = nodes.pop()
        nodes[-1]["limit"] = limit["count"]
        raw["plan"]["root"] = "sort"
        after = _native_concat(raw, prefix="t0").snapshot
        caps = {f"T{i}": 1 for i in range(2, 6)}
        for customers, returns, covered in ((1, 10**18, True), (10, 11, True), (11, 10, False),
                                            (2, 99, True), (2, 100, False)):
            bound = TableRowBounds(10**18, {**caps, "T0": customers, "T1": returns})
            for a, b in ((before, after), (after, before)):
                with self.subTest(customers=customers, returns=returns, root=a.plan.root):
                    problem = verifier.build_transformation_pair_problem(
                        a, b, bound, 5000, observation_snapshot=before, structural_only=True)
                    proved, inputs, kind, _ = verify_logical_concat_inputs(a, b, before, bound)
                    self.assertTrue(proved)
                    self.assertEqual(kind, "sequence")
                    if covered:
                        self.assertEqual(inputs, [])
                        self.assertEqual(problem.proof_method, "logical_checked_concat_congruence")
                        self.assertEqual(problem.observation_kind, "sequence")
                        self.assertEqual(solve(problem, "unused", bound, 5000).status, "VERIFIED_BOUNDED")
                    else:
                        self.assertIsNone(problem)
                        condition, = inputs
                        self.assertEqual(condition["input"], "filter")
                        self.assertEqual(condition["literal_bytes"], 2)

    def test_logical_concat_condition_rejects_changed_eligibility_sort_limit_and_payload(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bundle import verify_logical_concat_inputs
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_congruence import logical_concat_observation

        before = _native_concat(_six_scan_snapshot(), prefix="t0")
        for mutation in ("filter", "order", "limit", "operand", "delimiter", "default"):
            raw = _six_scan_snapshot()
            nodes = {n["id"]: n for n in raw["plan"]["nodes"]}
            if mutation == "filter":
                nodes["filter"]["predicate"] = _literal("Bool", False)
            if mutation == "order":
                nodes["sort"]["order"][0]["ascending"] = False
            if mutation == "limit":
                nodes["limit"]["count"] = _literal("Uint64", 99)
            after = _native_concat(raw, "; " if mutation == "delimiter" else ", ", prefix="t0",
                                   fallback="x" if mutation == "default" else "", reverse=mutation == "operand")
            with self.subTest(mutation=mutation):
                self.assertIsNone(logical_concat_observation(before, after, 2))
                self.assertFalse(verify_logical_concat_inputs(
                    before.snapshot, after.snapshot, before.snapshot, 10**18)[0])

    def test_base_row_evidence_follows_one_scan_occurrence(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_congruence import _concat_utf8_source

        raw = _six_scan_snapshot()
        for col in raw["schema"]["tables"][0]["columns"]:
            if col["name"] in ("first", "last"):
                col["type"] = "Utf8"
        # Two occurrences of the same table can supply different names.
        second = raw["plan"]["nodes"][1]
        second["table"] = "T0"
        second["columns"].append({"source": "first", "output": "t1.first"})
        plan = ValidatedPlan(parse_snapshot(raw))
        self.assertEqual(_concat_utf8_source(plan, "filter", ["t0.last", "t0.first", "t0.last"]),
                         {"table": "T0", "columns": ["last", "first", "last"]})
        self.assertIsNone(_concat_utf8_source(plan, "filter", ["t0.last", "t1.first"]))
        self.assertIsNone(_concat_utf8_source(plan, "checked", ["name"]))

    def test_native_concat_keeps_the_delimiter_and_eager_row_bound(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_congruence import _checked_text_endpoint, proves_endpoint

        before = _native_concat(_root_project_snapshot(), ", ")
        after = _native_concat(_staged_snapshot(), ", ")
        self.assertTrue(proves_endpoint(before, after, 1000))
        self.assertFalse(proves_endpoint(before, _native_concat(_staged_snapshot(), ": "), 1000))
        observed = _checked_text_endpoint(_native_concat(_logical_snapshot(), ", ")).plan
        verifier._check_checked_concat_eager_bound(observed.snapshot, 100)
        with self.assertRaises(VerificationError):
            verifier._check_checked_concat_eager_bound(observed.snapshot, 101)

        # A common Concat error could mask a mismatch in a sibling result.
        from dataclasses import replace
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.bundle import build_bundle_problem
        from .test_verify import passthrough_stage_snapshot

        sibling = passthrough_stage_snapshot({"kind": "map"})
        scan, project = sibling.plan.nodes
        changed = replace(project.columns[0], expression=Expr("literal", result_type="Int64", nullable=False, value=0))
        sibling = replace(sibling, plan=replace(sibling.plan, nodes=(scan, replace(project, columns=(changed,)))))
        pairs = ((before.snapshot, after.snapshot), (passthrough_stage_snapshot(), sibling))
        for bound, status in ((1, "UNKNOWN"), (0, "VERIFIED_BOUNDED")):
            problem = build_bundle_problem(pairs, bound, 4000, use_physical_congruence=True)
            result = solve(problem, SOLVER, bound, 4000)
            self.assertEqual(result.status, status)
            if bound:
                self.assertTrue(problem.omitted_text_error)
                self.assertIn("mask", result.reason)
                self.assertIsNone(result.witness)
                # Even a successful independent replay of the sibling would
                # not establish that the dropped slot succeeds.
                self.assertEqual(solve(replace(problem, abstract_udf=True), SOLVER, bound, 4000).status, "UNKNOWN")

        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.logical_congruence import proven_observation
        for delimiter, storage, safe in (("", "column", True), (",", "column", True),
                                         (", ", "column", False), ("é", "column", False), (",", None, False)):
            raw = _logical_snapshot()
            if storage:
                raw["plan"]["nodes"][0]["storage"] = storage
            plan = _native_concat(raw, delimiter)
            with self.subTest(delimiter=delimiter, storage=storage):
                result = proven_observation(plan.snapshot, plan.snapshot, before_evaluation=True,
                                            schemas=(plan.schemas, plan.schemas), row_bound=10**6)
                self.assertEqual(result is not None, safe)

    def test_conditional_concat_compares_eligible_rows_and_counts_every_byte_term(self):
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.analysis import ValidatedPlan
        from ydb.core.kqp.opt.rbo.verification.rbo_verifier.physical_congruence import prove_concat_inputs

        def endpoint(raw, **options):
            return _native_concat(raw, "é", fallback="雪", repeat_first=True, **options)

        initial = endpoint(_logical_snapshot())
        final = endpoint(_staged_top_snapshot())
        self.assertEqual(prove_concat_inputs(initial, final, 100), [])
        self.assertEqual(prove_concat_inputs(initial, final, 101), [{
            "node": "checked", "input": "scan", "output": "name", "max_bytes": 2**32 - 1, "literal_bytes": 2,
            "columns": [{"column": name, "if_null_bytes": 3} for name in ("a.last", "a.first", "a.first")],
        }])
        self.assertIsNone(prove_concat_inputs(initial, endpoint(_staged_top_snapshot(), reverse=True), 101))
        self.assertIsNone(prove_concat_inputs(initial, _native_concat(_staged_top_snapshot(), "; "), 101))
        other = _staged_top_snapshot()
        other["schema"]["tables"][0]["name"] = "B"
        other["plan"]["nodes"][0]["table"] = "B"
        self.assertIsNone(prove_concat_inputs(initial, endpoint(other), 101))
        self.assertIsNone(prove_concat_inputs(ValidatedPlan(parse_snapshot(_logical_snapshot())),
                                              ValidatedPlan(parse_snapshot(_staged_top_snapshot())), 101))

    def test_local_top_and_merge_require_every_checked_row(self):
        logical = _logical_snapshot()
        physical = _staged_top_snapshot()
        _, checked, sort, _, _ = physical["plan"]["nodes"]
        graph = physical["stage_graph"]
        before, after = parse_snapshot(logical), parse_snapshot(physical)
        for enabled in (False, True):
            problem = build_problem(before, after, 2, 4000, use_physical_congruence=enabled)
            self.assertEqual(solve(problem, SOLVER, 2, 4000).status, "VERIFIED_BOUNDED")
            self.assertEqual(problem.mismatch_branches[0].name == "physical_plan_congruence", enabled)
        with self.assertRaisesRegex(VerificationError, "exceeding Limit"):
            build_problem(before, after, 101, use_physical_congruence=True)
        checked["columns"][1]["expression"]["kind"] = "opaque"
        mutant = build_problem(before, parse_snapshot(physical), 1, 4000, use_physical_congruence=True)
        self.assertEqual(solve(mutant, SOLVER, 1, 4000).status, "COUNTEREXAMPLE")

        checked["columns"][1]["expression"]["kind"] = "checked_concat"
        sort["limit"] = None
        for raw in (logical, physical):
            raw["plan"]["nodes"].pop()
            raw["plan"]["root"] = "alias"
        graph["stages"][1].update(nodes=["alias"], outputs=[{"index": 0, "node": "alias"}])
        problem = build_problem(parse_snapshot(logical), parse_snapshot(physical), 10**6, 4000, use_physical_congruence=True)
        self.assertEqual(problem.proof_method, "physical_plan_congruence")

    def test_text_types_preserve_values_and_failure_across_stage_gather(self):
        for first, last, result_type in (("Utf8", "Utf8", "Utf8"), ("Utf8", "Utf8", "String"),
                                         ("String", "Utf8", "String"), ("Utf8", "String", "String")):
            for drop_failure in (False, True):
                with self.subTest(first=first, last=last, result_type=result_type, drop_failure=drop_failure):
                    before, after = _root_project_snapshot(), _staged_snapshot()
                    for raw in (before, after):
                        for column, type_name in zip(raw["schema"]["tables"][0]["columns"][1:], (first, last)):
                            column["type"] = type_name
                        raw["plan"]["nodes"][1]["columns"][1]["expression"]["type"] = result_type
                    if drop_failure:
                        after["plan"]["nodes"][1]["columns"][1]["expression"]["kind"] = "opaque"
                    result = solve(build_problem(parse_snapshot(before), parse_snapshot(after), 2, 30_000),
                                   SOLVER, 2, 30_000)
                    self.assertEqual(result.status, "COUNTEREXAMPLE" if drop_failure else "VERIFIED_BOUNDED")

    def test_result_projection_preserves_checked_failure(self):
        for drop_failure, retain_identity in product((False, True), repeat=2):
            with self.subTest(drop_failure=drop_failure, retain_identity=retain_identity):
                after = _staged_alias_snapshot()
                before = _root_project_snapshot()
                before["plan"]["nodes"][1]["columns"][1]["output"] = "result"
                before["plan"]["output"] = ["id", "result"]
                if retain_identity:
                    after["plan"]["nodes"][-1]["columns"].append(
                        {"output": "name", "expression": _column("name")}
                    )
                if drop_failure:
                    after["plan"]["nodes"][1]["columns"][1]["expression"]["kind"] = "opaque"
                result = solve(build_problem(parse_snapshot(before),
                                             parse_snapshot(after), 2, 30_000), SOLVER, 2, 30_000)
                self.assertEqual(result.status, "COUNTEREXAMPLE" if drop_failure else "VERIFIED_BOUNDED")

    def test_shared_checked_value_and_failure_prove_across_stage_gather(self):
        # The final Map is evaluated independently in both source tasks and its
        # errors are gathered at the staged root.  Sharing the audited value and
        # failure UFs makes that physical representation equal to the logical
        # root Project for every bounded row and routing choice.
        result = solve(
            build_problem(
                parse_snapshot(_root_project_snapshot()),
                parse_snapshot(_staged_snapshot()),
                1,
                10_000,
            ),
            SOLVER,
            1,
            10_000,
        )

        self.assertEqual(result.status, "VERIFIED_BOUNDED")

    def test_dropping_checked_failure_has_a_counterexample(self):
        final = _staged_snapshot()
        final["plan"]["nodes"][1]["columns"][1]["expression"]["kind"] = (
            "opaque"
        )
        result = solve(
            build_problem(
                parse_snapshot(_root_project_snapshot()),
                parse_snapshot(final),
                1,
                10_000,
            ),
            SOLVER,
            1,
            10_000,
        )

        self.assertEqual(result.status, "COUNTEREXAMPLE")


if __name__ == "__main__":
    unittest.main()
