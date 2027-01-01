"""One checked input on an unedited native pair or a named typed mutation."""

from dataclasses import asdict
from pathlib import Path

from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.errors import SolverError
from rbo_verifier.repeated_input import repeated_presence
from rbo_verifier.verify import replay_transformation_input

from .corpus import OfflineError, digest, load_corpus, read_json
from .logical_input import load_role
from .mutation_inputs import load_seed, mutations
from .runner import source_identity


_FORMAT = "ydb-rbo-replay-v1"


def _comparison(root, case, edit, change, timeout_ms):
    if not edit:
        if change is not None:
            raise OfflineError("--change requires --edit")
        with construction_deadline(timeout_ms):
            pair = tuple(load_role(root, case, role, explicit=True) for role in ("before", "after", "observation"))
        return (*pair, None)
    seed = load_seed(root, case, timeout_ms)
    if seed is None:
        raise OfflineError("a typed edit needs a logical result")
    before, observation, _ = seed
    kind, node = edit
    matches = [m for m in mutations(before, extended=True)
               if (m.kind, m.node) == (kind, node) and (change is None or m.detail == change)]
    if not matches:
        raise OfflineError("no matching edit of the optimized plan")
    if len(matches) != 1:
        raise OfflineError(f"select a single edit with --change from {[m.detail for m in matches]}")
    mutant, = matches
    return before, mutant.after, observation, {"kind": kind, "node": node, "change": mutant.detail}


def _input(path, report):
    # Raw verdicts supply data only. Reusing an entire receipt additionally
    # requires the exact same saved case, original roles and edit.
    record = read_json(path)
    if "format" in record:
        if record["format"] != _FORMAT or any(record.get(k) != report[k] for k in ("case", "case_sha256", "edit")):
            raise OfflineError("this replay belongs to a different case or edit")
        if "result" in record:
            if "repeated_witness" in record:
                raise OfflineError("ambiguous replay inputs")
            record = record["result"]
    if not isinstance(record, dict) or ("witness" in record) == ("repeated_witness" in record):
        raise OfflineError("supply one decoded witness or repeated input")
    return record


def _check(report, before, after, anchor, solver, source, copies, timeout_ms):
    if "witness" in source:
        tables = source["witness"]
        if not isinstance(tables, dict) or any(not isinstance(rows, list) for rows in tables.values()):
            raise OfflineError("expected decoded witness rows for every table")
        sizes = {name: len(rows) for name, rows in tables.items()}
        bound = TableRowBounds(max(sizes.values(), default=0), sizes)
        result = replay_transformation_input(
            before, after, bound, solver, tables, source.get("parameters"),
            observation_snapshot=anchor, timeout_ms=timeout_ms, construction_timeout_ms=timeout_ms)
        report.update(result=result.to_json(), confirmed=result.status == "COUNTEREXAMPLE")
        return

    row = None
    if "repeated_witness" in source:
        pattern = source["repeated_witness"]
        if (not isinstance(pattern, dict) or not isinstance(pattern.get("row"), dict)
                or set(pattern) != {"row", "copies", "table", "sequence_column"} or source.get("parameters")):
            raise OfflineError("invalid repeated witness")
        copies, row = pattern["copies"], pattern["row"]
    found = repeated_presence(before, after, copies, solver, observation_snapshot=anchor, row=row, timeout_ms=timeout_ms)
    report.update(confirmed=found is not None, copies=copies)
    if found is None:
        report["reason"] = "could not confirm different result presence on repeated rows"
        return
    checked = asdict(found)
    if row is not None and source["repeated_witness"] != checked:
        raise OfflineError("repeated input does not match the derived table and sequence")
    report["repeated_witness"] = checked


def run_replay(root, case_id, solver, *, input_file=None, copies=None, edit=None, change=None, timeout_ms=10000):
    if (input_file is None) == (copies is None) or timeout_ms <= 0:
        raise OfflineError("supply exactly one of --input or --copies and a positive timeout")
    case = next((c for c in load_corpus(root)["cases"] if c["id"] == case_id), None)
    if case is None or case["scope"] != "native-pair":
        raise OfflineError("select a native pair in the given corpus")
    verifier = Path(__file__).resolve().parents[1]
    report = {"format": _FORMAT, "case": case_id, "case_sha256": case["sha256"],
              "verifier_sha256": source_identity(verifier)["sha256"], "solver_sha256": digest(solver)}
    try:
        a, b, anchor, selected = _comparison(root, case, edit, change, timeout_ms)
        report["edit"] = selected
        source = {} if input_file is None else _input(input_file, report)
        _check(report, a, b, anchor, solver, source, copies, timeout_ms)
    except ConstructionTimeout as error:
        raise OfflineError("witness construction timed out") from error
    except SolverError as error:
        raise OfflineError(str(error)) from error
    if source_identity(verifier)["sha256"] != report["verifier_sha256"] or digest(solver) != report["solver_sha256"]:
        raise OfflineError("verifier or solver changed during replay")
    return report
