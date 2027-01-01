"""The offline manual must describe the checker that ships with it."""

import ast
import io
import subprocess
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from graphlib import TopologicalSorter
from pathlib import Path
from typing import get_args
from unittest.mock import patch

from rbo_verifier import bounds, cli, construction, decimal, input_options, ir, operations, reference, types
from rbo_verifier.conditions import INPUT_CHECKS, Condition
from rbo_verifier.errors import VerificationError
from rbo_verifier.evidence import Origin
from rbo_verifier.expression_types import TYPE_HANDLERS
from rbo_verifier.list_parameters import LIST_TYPES
from rbo_verifier.method_examples import EXAMPLES
from rbo_verifier.dq_hash import RoutingEvidence
from rbo_verifier.methods import Method, ReportMethod, WitnessMethod
from rbo_verifier.problem import ResultStatus
from rbo_verifier.scalar import VALUE_HANDLERS
from rbo_verifier.witness_policy import WitnessCheck


ROOT = Path(__file__).resolve().parents[2]


class RuntimeImports(ast.NodeVisitor):
    """Include lazy imports in functions. Pure type hints have no runtime edge."""

    def __init__(self):
        self.dependencies = set()

    def visit_If(self, node):
        if isinstance(node.test, ast.Name) and node.test.id == "TYPE_CHECKING":
            for statement in node.orelse:
                self.visit(statement)
        else:
            self.generic_visit(node)

    def visit_ImportFrom(self, node):
        if node.level == 1 or node.module == "rbo_verifier":
            if node.level and node.module:
                self.dependencies.add(node.module)
            else:
                self.dependencies.update(item.name for item in node.names)
        elif node.module:
            self._absolute(node.module)

    def visit_Import(self, node):
        for item in node.names:
            self._absolute(item.name)

    def _absolute(self, name):
        package, _, component = name.partition(".")
        if package in {"native_adapter", "offline"}:
            raise AssertionError(f"verifier core cannot depend on {name}")
        if package == "rbo_verifier" and component:
            self.dependencies.add(component)


class ReferenceTest(unittest.TestCase):
    def test_core_dependencies_are_acyclic_and_packaged(self):
        modules = {p.stem: p for p in (ROOT / "rbo_verifier").glob("*.py")}
        manifest = (ROOT / "verifier_sources.inc").read_text(encoding="utf-8").split()
        # The packaged program has its own entry point in bin/__main__.py.
        self.assertCountEqual([path for path in manifest if path.endswith(".py")],
                              [f"rbo_verifier/{module}.py" for module in modules if module != "__main__"])
        graph = TopologicalSorter()
        for module, path in modules.items():
            scan = RuntimeImports()
            scan.visit(ast.parse(path.read_text(encoding="utf-8"), filename=str(path)))
            self.assertFalse(scan.dependencies - modules.keys(), module)
            graph.add(module, *scan.dependencies)
        graph.prepare()  # CycleError reports the entire offending import path.

    def test_ir_admission_loads_without_the_adapter_or_proof_engine(self):
        # A fresh interpreter keeps the assertion independent of test order.
        check = subprocess.run(
            [sys.executable, "-B", "-c",
             "import sys, rbo_verifier.ir\nprint(*sorted(sys.modules), sep='\\n')"],
            cwd=ROOT, text=True, capture_output=True, check=True,
        )
        modules = set(check.stdout.splitlines())
        self.assertIn("rbo_verifier.model", modules)
        self.assertIn("rbo_verifier.snapshot", modules)
        forbidden = {"native_adapter", "rbo_verifier.verify", "rbo_verifier.logical_proofs",
                     "rbo_verifier.logical_congruence", "rbo_verifier.physical_congruence",
                     "rbo_verifier.some_reduction", "rbo_verifier.solver"}
        self.assertEqual(forbidden & modules, set())

    def test_conditional_commands_explain_their_actual_premises(self):
        self.assertEqual(len(INPUT_CHECKS), len(Condition))
        guide = " ".join(reference.describe("conditions").split())
        for name, check in INPUT_CHECKS.items():
            with self.subTest(name=name):
                self.assertIn(name, guide)
                self.assertIn(check.premise, guide)
                details = reference.describe(name)
                self.assertIn(check.premise, details)
                self.assertIn(f"python3 -m native_adapter {name} --help", details)
                self.assertEqual("Logical pair" in details, check.accepts_pair)
                self.assertEqual("Buffered capture" in details, check.accepts_capture)
                for key in (*check.contracts, *reference._condition_fields(check)):
                    self.assertIn(key, details)
                    self.assertIn(name, reference.describe(key))
        self.assertFalse(Condition.SCALAR.accepts_pair)
        self.assertFalse(Condition.SCHEDULE.accepts_capture)

    def test_assumptions_point_to_the_sites_and_pin_the_contract(self):
        for check in Condition:
            for pair in (True, False):
                settings = {}
                if check is Condition.GROUP:
                    settings["group_limit"] = 7
                    contract = {"max_group_rows": 7}
                elif check is Condition.SCHEDULE:
                    settings["schedule"] = check.contracts[-1]
                    contract = {"schedule_condition": settings["schedule"]}
                else:
                    contract = check.input_metadata()
                with self.subTest(condition=check.name, pair=pair):
                    if not (check.accepts_pair if pair else check.accepts_capture):
                        with self.assertRaises(ValueError):
                            check.assumptions(pair=pair, **settings)
                        continue
                    sites = check.pair_field if pair else "results[]." + check.initial_field
                    self.assertEqual(check.assumptions(pair=pair, **settings), [
                        dict(kind=check.command, premise=check.premise, sites=sites, **contract)
                    ])
        for schedule in (None, "unrecognized"):
            with self.assertRaises(VerificationError):
                Condition.SCHEDULE.assumptions(pair=True, schedule=schedule)
        with self.assertRaises(VerificationError):
            Condition.GROUP.assumptions(pair=True, group_limit=True)

    def test_origins_are_explained_and_cannot_relabel_explicit_checks(self):
        from offline.runner import OfflineError, _check_row_mode

        guide = reference.describe("proof_origin")
        for origin in Origin:
            self.assertIn(origin.code, guide)
            self.assertIn(origin.value[1], reference.describe(origin.code))
        proof = dict(status="VERIFIED_BOUNDED", proof_origin="symbolic_rows", explicit_rows=True, proof_method="smt")
        _check_row_mode(proof, True)
        for changes in (dict(status="UNKNOWN"), dict(proof_origin="structural"), dict(proof_origin="chain"),
                        dict(proof_origin="inherited"), dict(proof_origin="reduction_and_smt"),
                        dict(proof_method="native_archive_identity"), dict(proof_origin="unknown-method")):
            with self.assertRaises(OfflineError):
                _check_row_mode({**proof, **changes}, True)

    def test_input_restrictions_reach_both_the_checker_and_the_report(self):
        table = ir.Table("T", (ir.Column("k", "Int32", False), ir.Column("x", "Int64", True),
                               ir.Column("t", "String", True), ir.Column("d", "Decimal(7,2)", False)), ())
        args = ["--rows", "6", "--table-rows", "T=4", "--integer-range", "T.x=-5..10", "--determines", "T:k=x",
                "--not-null", "T.t", "--max-text-bytes", "T.t=7", "--max-key-rows", "T:k=1", "--max-decimal-abs-sum", "T.d=100"]
        options = cli.parser().parse_args(args)
        limits = input_options.resolve_input_bounds(options, [table])
        report = bounds.bound_json(limits)
        fields = input_options.requested_fields(options)
        self.assertEqual(fields, report.keys() - {"row_bound"})
        self.assertEqual(fields, input_options.RESTRICTION_FIELDS)
        self.assertEqual(input_options.resolve_input_bounds(options, [table], rows=2), bounds.at_most_rows(limits, 2))
        interrupted = input_options.unresolved_restrictions(options, {"max_text_bytes": report["max_text_bytes"]})
        self.assertEqual(interrupted, {
            "requested_table_rows": ["T=4"], "requested_integer_ranges": ["T.x=-5..10"],
            "requested_functional_dependencies": ["T:k=x"], "requested_key_row_bounds": ["T:k=1"],
            "requested_max_decimal_abs_sum": ["T.d=100"], "requested_not_null_columns": ["T.t"],
        })
        text = " ".join(reference.describe("limits").split())
        for option in input_options.RESTRICTIONS:
            self.assertIn(option.flag, text)
            self.assertIn(option.field, text)
            self.assertIn(option.meaning, text)

    def test_committed_reference_is_current(self):
        actual = (ROOT / "contracts" / "CATALOG.md").read_text(encoding="utf-8")
        self.assertEqual(actual, reference.markdown(),
                         "Regenerate with python3 -m rbo_verifier.reference > contracts/CATALOG.md")

    def test_every_method_and_status_has_a_description(self):
        text = reference.describe("methods")
        for entry in (*Method, *ReportMethod, *WitnessMethod):
            with self.subTest(entry=entry):
                details = reference.describe(entry.code)
                self.assertIn(entry.code, text)
                self.assertIn(entry.claim, details)
                self.assertTrue((ROOT / "rbo_verifier" / (entry.checker + ".py")).is_file())
        for status in get_args(ResultStatus):
            self.assertIn(status, reference.describe(status))
        self.assertIn("only in the reported direction", reference.describe(ReportMethod.SHARED_REPLAY.code))

    def test_every_method_points_to_an_argument_and_one_existing_test(self):
        codes = [entry.code for entry in (*Method, *ReportMethod, *WitnessMethod)]
        self.assertCountEqual(codes, EXAMPLES.keys())
        guide = (ROOT / "TRUSTED_CORE.md").read_text(encoding="utf-8")
        headings = [line.lstrip("#").strip() for line in guide.splitlines() if line.startswith("#")]
        catalog = reference.markdown()
        tests = {}
        for code, example in EXAMPLES.items():
            with self.subTest(method=code):
                self.assertEqual(headings.count(example.heading), 1)
                self.assertRegex(example.heading, "^[a-zA-Z0-9 -]+$")
                self.assertIn(f"(../TRUSTED_CORE.md#{example.anchor})", catalog)
                self.assertIn(f"[test](../{example.path})", catalog)
                self.assertIn(example.command, reference.describe(code))
                if example.path not in tests:
                    tree = ast.parse((ROOT / example.path).read_text(encoding="utf-8"))
                    tests[example.path] = [item.name for cls in tree.body if isinstance(cls, ast.ClassDef)
                                           for item in cls.body if isinstance(item, ast.FunctionDef)]
                self.assertEqual(tests[example.path].count(example.test), 1)

    def test_type_and_expression_lookups_use_the_live_grammar(self):
        for name in (*types.FIXED_SCALAR_TYPES, *LIST_TYPES, types.VOID, *decimal.TYPES):
            self.assertIn(name, reference.describe(name))
        self.assertIn("-9999999..9999999", reference.describe("Decimal(7,2)"))
        self.assertIn("0..255", reference.describe("Uint8"))
        self.assertIn("opaque input", reference.describe("DyNumber"))
        self.assertIn("binary32", reference.describe("Float"))
        self.assertIn("binary64", reference.describe("Double"))
        for name, signature in operations.OPERATIONS.items():
            self.assertIn(f"arity {signature.arity}", reference.describe(name))
        for name, arity in operations.TEXT_ARITIES.items():
            self.assertIn(f"arity {arity}", reference.describe(name))
        nodes = reference.describe("nodes")
        for node in (*get_args(ir.PlanNode), *get_args(ir.Subplan)):
            self.assertIn(node.__name__, nodes)
        for tag in ir.JOIN_KINDS | ir.AGGREGATE_FUNCTIONS | ir.STAGE_CONNECTION_KINDS:
            self.assertIn(tag, nodes)

    def test_explanation_names_the_functions_that_handle_this_operation(self):
        catalog = reference.markdown()
        for name in (*operations.OPERATIONS, *operations.TEXT_ARITIES):
            kind = name if name in operations.OPERATIONS else "text_call"
            with self.subTest(name=name):
                description = reference.describe(name)
                self.assertIn("Probe reuse", description)
                self.assertIn("rbo_verifier/effects.py", description)
                for handler in (TYPE_HANDLERS[kind], VALUE_HANDLERS[kind]):
                    self.assertIn(handler.__qualname__, description)
                    self.assertIn(handler.__qualname__, catalog)

    def test_every_witness_requirement_and_replay_method_is_visible(self):
        text = reference.describe("witnesses")
        for check in WitnessCheck:
            self.assertIn(check.name, text)
            self.assertIn(check.value, reference.describe(check.name))
        for routing in RoutingEvidence:
            self.assertIn(routing.value, text)
            self.assertIn(routing.value, reference.describe(routing.value))
        for method in WitnessMethod:
            self.assertIn(method.code, text)

    def test_operator_help_covers_the_admitted_grammar_and_points_to_source(self):
        nodes = {*get_args(ir.PlanNode), *get_args(ir.Subplan)}
        self.assertEqual(nodes, set(reference._NODE_GUIDE))
        self.assertEqual(ir.AGGREGATE_FUNCTIONS, set(reference._AGGREGATE_GUIDE))
        self.assertEqual(ir.STAGE_CONNECTION_KINDS, set(reference._CONNECTION_GUIDE))
        for node in nodes:
            details = reference.describe(node.__name__)
            source, meaning = reference._NODE_GUIDE[node]
            self.assertIn(meaning, details)
            self.assertIn(source + ".py", details)
            self.assertTrue((ROOT / "rbo_verifier" / (source + ".py")).is_file())
        tags = ir.JOIN_KINDS | ir.AGGREGATE_FUNCTIONS | ir.STAGE_CONNECTION_KINDS | ir.HASH_FUNCTIONS | ir.OPERATOR_PHASES
        for tag in tags:
            with self.subTest(tag=tag):
                self.assertIn(tag, reference.describe(tag))
        self.assertIn("AverageStateType", reference.describe("avg"))
        self.assertIn("Left output  nullable columns", reference.describe("full"))
        self.assertIn("Candidate slots  5", reference.describe("full"))
        self.assertIn("Maximum live rows  3", reference.describe("full"))
        self.assertIn("Maximum live rows  1", reference.describe("left_semi"))
        self.assertIn("Right output  no columns", reference.describe("left_semi"))
        self.assertIn("Relational nodes", reference.describe("union_all"))
        self.assertIn("Stage connections", reference.describe("union_all"))
        self.assertIn("project_evaluation.py", reference.describe("logical_window"))
        self.assertIn(str(construction.MAX_RELATION_ROWS), reference.describe("limits"))

    def test_cli_explanations_never_start_a_comparison(self):
        with patch.object(cli, "run", side_effect=AssertionError("unexpected comparison")):
            for args in ([], *([topic] for topic in reference.TOPICS), ["logical_keyed_scalar_congruence"]):
                with self.subTest(args=args), redirect_stdout(io.StringIO()) as out:
                    self.assertEqual(cli.main(["--explain", *args]), 0)
                    self.assertTrue(out.getvalue().strip())
            for args in (["Decimal(4,5)"], ["unregistered"], ["--native"], ["types", "--rows", "1"]):
                with self.subTest(args=args), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as stopped:
                    cli.main(["--explain", *args])
                self.assertEqual(stopped.exception.code, 2)
