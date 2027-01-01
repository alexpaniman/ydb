"""No-build command line for portable imports and serial offline verification."""

from __future__ import annotations

import argparse
from dataclasses import fields
import json
from pathlib import Path
import sys

from .corpus import SCOPES, OfflineError, import_case, load_corpus, read_json
from .runner import Limits, compare_runs, run_corpus
from .stage import import_stage


def parser():
    result = argparse.ArgumentParser(description=__doc__)
    commands = result.add_subparsers(dest="command", required=True)
    add = commands.add_parser("import", help="copy a saved native or semantic pair or result bundle into a durable corpus")
    add.add_argument("--corpus", type=Path, required=True)
    add.add_argument("--id", required=True)
    add.add_argument("--provenance", type=Path, required=True, help="JSON with export_kind and description; native origin also needs pinned revision/binary hash")
    add.add_argument("--scope", choices=sorted(SCOPES), default="endpoint")
    for name in ("before", "after", "observation", "bundle"):
        add.add_argument(f"--{name}", type=Path)
    add.add_argument("--via", action="append", type=Path, default=[], metavar="PLAN",
                     help="ordered intermediate archive for a native-pair proof (repeatable)")
    add.add_argument("--attachment", action="append", default=[], metavar="NAME=PATH")
    rules = commands.add_parser("import-rules", help="check adjacent prefixes against Final histories and import individual events")
    stage = commands.add_parser("import-stage", help="import named-stage native captures and report missing benchmark queries")
    for sub in (stage, rules):
        sub.add_argument("--corpus", type=Path, required=True)
        sub.add_argument("--captures", type=Path, required=True)
        sub.add_argument("--queries", type=Path, required=True)
        sub.add_argument("--suite", required=True)
        sub.add_argument("--provenance", type=Path, required=True)
    stage.add_argument("--stage", required=True)
    check = commands.add_parser("check", help="verify all corpus identities and saved bytes")
    check.add_argument("corpus", type=Path)
    replay = commands.add_parser("replay", help="check a concrete input against one saved logical pair")
    replay.add_argument("corpus", type=Path)
    replay.add_argument("--case", required=True, help="native-pair identifier")
    replay.add_argument("--solver", type=Path, required=True)
    replay.add_argument("--timeout-ms", type=int, default=10000)
    inputs = replay.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--input", type=Path, help="a verdict with decoded rows or a previous replay report")
    inputs.add_argument("--copies", type=int, help="search for a presence difference on N repeated rows")
    replay.add_argument("--edit", nargs=2, metavar=("KIND", "NODE"),
                        help="compare the optimized plan with an injected edit of that plan")
    replay.add_argument("--change", help="exact change text to disambiguate edits at the same node")
    run = commands.add_parser("run", help="run current Python source serially; never build native programs")
    run.add_argument("corpus", type=Path)
    run.add_argument("--output", type=Path, required=True)
    run.add_argument("--solver", type=Path, required=True)
    run.add_argument("--verifier-root", type=Path, default=Path(__file__).resolve().parent.parent)
    run.add_argument("--case", action="append", dest="selected")
    run.add_argument("--shard", metavar="I/N", help="run one zero-based, interleaved shard of the selected cases")
    run.add_argument("--rule", help="exact rule or atomic event name in an import-rules corpus")
    run.add_argument("--assume-total-udfs", type=Path, help="pin explicit total, deterministic UDF contracts for native pairs")
    run.add_argument("--stage", help="exact optimizer stage name in an import-rules corpus")
    run.add_argument("--changed-only", action="store_true", help="select only rule pairs with different native archive bytes")
    report = commands.add_parser("report", help="aggregate rule receipts and rank unsupported expressions")
    report.add_argument("corpus", type=Path)
    report.add_argument("runs", type=Path, nargs="+")
    sweep = commands.add_parser("sweep", help="replay complete rule corpora and check logical proof coverage")
    sweep.add_argument("corpora", type=Path, nargs="+")
    sweep.add_argument("--solver", type=Path, required=True)
    sweep.add_argument("--output", type=Path, required=True)
    sweep.add_argument("--workers", type=int, default=1, help="number of independent serial guards")
    sweep.add_argument("--rows", type=int, default=2)
    sweep.add_argument("--solver-ms", type=int, default=45000)
    sweep.add_argument("--minimum-proof-percent", type=int, default=95)
    mutate = commands.add_parser("mutate", help="test the verifier on intentionally altered logical plans")
    mutate.add_argument("--corpus", type=Path, help="also sample mutations of captured after plans")
    mutate.add_argument("--rule", help="limit captured samples to an exact rule name")
    mutate.add_argument("--case", dest="selected", action="append", help="select a captured case ID, repeatable")
    mutate.add_argument("--output", type=Path, required=True, help="new JSON report file")
    mutate.add_argument("--solver", type=Path, required=True)
    mutate.add_argument("--rows", type=int, default=2)
    sampling = mutate.add_mutually_exclusive_group()
    sampling.add_argument("--per-kind", type=int, default=4, help="maximum captured mutations per category")
    sampling.add_argument("--per-case", action="store_true", help="try one predetermined edit per captured result")
    sampling.add_argument("--audit-proofs-at", dest="proof_bound", type=int, metavar="N",
                          help="check structural proofs at N against explicit rows at --rows")
    sampling.add_argument("--all-edits", nargs="*", metavar="KIND",
                          help="check every eligible edit, optionally restricted to the listed categories")
    mutate.add_argument("--workers", type=int, default=1, help="parallel cases for mutation audits")
    mutate.add_argument("--progress", action="store_true", help="print one JSON line per completed audit case to stderr")
    mutate.add_argument("--timeout-ms", type=int, default=10000)
    history = commands.add_parser("history", help="inject historical optimizer faults into typed or captured plans")
    history.add_argument("--native-captures", type=Path, help="directory of optimizer-history SQL and native captures")
    history.add_argument("--output", type=Path, required=True, help="new JSON report file")
    history.add_argument("--solver", type=Path, required=True)
    history.add_argument("--timeout-ms", type=int, default=10000)
    history.add_argument("--case", action="append", dest="selected", help="repeat to select named cases")
    mode = run.add_mutually_exclusive_group()
    mode.add_argument("--emit-smt", action="store_true", help="optional canonical formulas; counts against output and wall budgets")
    mode.add_argument("--search-scalar-witness", action="store_true", help="try a smaller scalar counterexample search on inconclusive native pairs")
    run.add_argument("--explicit-rows", action="store_true",
                     help="check the original plans with symbolic rows, bypassing structural proofs and saved links")
    defaults = Limits()
    for field in fields(Limits):
        run.add_argument("--" + field.name.replace("_", "-"), type=int, default=getattr(defaults, field.name))
    compare = commands.add_parser("compare", help="compare completed runs with identical captures and budgets")
    compare.add_argument("before", type=Path)
    compare.add_argument("after", type=Path)
    return result


def _progress(record):
    print(json.dumps(record, sort_keys=True), file=sys.stderr, flush=True)


def main(arguments=None):
    options = parser().parse_args(arguments)
    try:
        if options.command == "import":
            attachments = {}
            for value in options.attachment:
                name, separator, path = value.partition("=")
                if not separator or not path or name in attachments:
                    raise OfflineError("attachments require distinct NAME=PATH arguments")
                attachments[name] = Path(path)
            result = import_case(options.corpus, options.id, read_json(options.provenance), scope=options.scope,
                                 before=options.before, after=options.after, observation=options.observation,
                                 bundle=options.bundle, via=tuple(options.via), attachments=attachments)
        elif options.command == "import-stage":
            result = import_stage(options.corpus, options.captures, options.queries, options.suite, options.stage,
                                  read_json(options.provenance))
        elif options.command == "import-rules":
            from .rules import import_rules
            result = import_rules(options.corpus, options.captures, options.queries, options.suite,
                                  read_json(options.provenance))
        elif options.command == "report":
            from .rules import report
            result = report(options.corpus, options.runs)
        elif options.command == "sweep":
            from .sweep import sweep
            limits = Limits(rows=options.rows, solver_ms=options.solver_ms, construction_ms=60000, wall_seconds=240)
            result = sweep(options.corpora, options.output, options.solver,
                           limits, options.workers, options.minimum_proof_percent)
        elif options.command == "history":
            from .history.runner import run_history
            result = run_history(options.output, options.solver, selected=options.selected,
                                 timeout_ms=options.timeout_ms, native_captures=options.native_captures)
        elif options.command == "mutate":
            from .mutations import run_mutations
            result = run_mutations(options.output, options.solver, root=options.corpus, rule=options.rule,
                                   rows=options.rows, per_kind=options.per_kind, timeout_ms=options.timeout_ms,
                                   per_case=options.per_case, proof_bound=options.proof_bound,
                                   all_edits=options.all_edits, workers=options.workers,
                                   selected=options.selected, progress=_progress if options.progress else None)
        elif options.command == "replay":
            from .replay import run_replay
            result = run_replay(options.corpus, options.case, options.solver, input_file=options.input,
                                copies=options.copies, edit=options.edit, change=options.change,
                                timeout_ms=options.timeout_ms)
        elif options.command == "check":
            corpus = load_corpus(options.corpus)
            result = {"status": "INTEGRITY_OK", "cases": len(corpus["cases"]),
                      "note": "Integrity is not semantic admission or a proof."}
        elif options.command == "run":
            if options.rule is not None or options.stage is not None or options.changed_only:
                from .rules import select
                if options.selected:
                    raise OfflineError("use --case or rule selection, not both")
                options.selected = select(options.corpus, rule=options.rule, stage=options.stage,
                                          changed_only=options.changed_only)
            limits = Limits(**{field.name: getattr(options, field.name) for field in fields(Limits)})
            result = run_corpus(options.corpus, options.output, options.solver, verifier_root=options.verifier_root,
                                limits=limits, selected=options.selected, emit_smt=options.emit_smt,
                                search_scalar_witness=options.search_scalar_witness, explicit_rows=options.explicit_rows,
                                assume_total_udfs=options.assume_total_udfs, shard=options.shard)
        else:
            result = compare_runs(options.before, options.after)
        print(json.dumps(result, sort_keys=True, indent=2))
        if options.command == "replay":
            return 0 if result["confirmed"] else 1
        if options.command == "run":
            accepted = "VERIFIED_BOUNDED_CONDITIONAL" if options.assume_total_udfs else "VERIFIED_BOUNDED"
            return 0 if set(result["counts"]) <= {accepted} else 1
        if options.command in {"history", "mutate", "sweep"}:
            return 0 if result["passed"] else 1
        if options.command in {"import-stage", "import-rules"} and result["capture_gaps"]:
            return 1
        return 0
    except KeyboardInterrupt:
        print(json.dumps({"status": "INTERRUPTED", "reason": "offline process tree stopped; run has no completion marker"}), file=sys.stderr)
        return 130
    except (OfflineError, OSError, ValueError, TypeError, KeyError) as error:
        print(json.dumps({"status": "OFFLINE_ERROR", "reason": str(error)}, sort_keys=True), file=sys.stderr)
        return 2
