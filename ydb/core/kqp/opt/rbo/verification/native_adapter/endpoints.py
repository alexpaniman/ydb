"""Check buffered Final captures and conditional logical transformation pairs."""

from __future__ import annotations

import argparse
import json
import re
from dataclasses import dataclass, replace
from functools import partial
from pathlib import Path

from rbo_verifier.admission import SnapshotPair, union_catalog
from rbo_verifier.bounds import TableRowBounds, bound_json
from rbo_verifier.conditions import Condition, slot_status
from rbo_verifier.deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from rbo_verifier.input_options import (
    COLUMN_RESTRICTIONS, add_input_restrictions, requested_fields, resolve_input_bounds,
)
from rbo_verifier.ir import ResultObservation, Snapshot, SnapshotError, Table
from rbo_verifier.stages import TASKS

from .archive import array, load_json_artifact, require, uint


def load_capture(path, load_endpoint):
    path = Path(path)
    try:
        record, digest = load_json_artifact(path)
        require(isinstance(record, dict) and "requested_root" not in record and record.get("requested_boundary") == "Final"
                and record.get("preparation_succeeded") is True, "expected a successfully prepared Final capture")
        boundaries = array(record["boundaries"])
        slots = {"Initial": {}, "Final": {}}
        count = len(boundaries) // 2
        require(count and len(boundaries) == 2 * count, "capture must have both boundaries for every result")
        paths = set()
        for boundary in boundaries:
            role = boundary["boundary"]
            require(role in slots, "unexpected capture boundary")
            root = uint(boundary["root_ordinal"])
            result = uint(boundary["result_ordinal"])
            require(uint(boundary["root_count"]) == uint(boundary["result_count"]) == count
                    and root < count and result < count and result not in slots[role], "incomplete or duplicate result slot")
            name = boundary["native_structure"]
            require(isinstance(name, str) and re.fullmatch(r"native-structure-[0-9]+\.json", name)
                    and name not in paths and boundary["native_structure_error"] == "", "missing or repeated native archive")
            paths.add(name)
            slots[role][result] = (root, path.parent / name)
        expected = set(range(count))
        for side in slots.values():
            require(side.keys() == expected and {root for root, _ in side.values()} == expected,
                    "capture must cover all roots and results")
        pairs = []
        digests = []
        for result in range(count):
            (initial_root, initial), (final_root, final) = (slots[role][result] for role in ("Initial", "Final"))
            require(initial_root == final_root, "root/result mapping changed between boundaries")
            before, before_hash = load_endpoint(initial)
            after, after_hash = load_endpoint(final)
            pairs.append((before, after))
            digests.append({"before": before_hash, "after": after_hash})
        return tuple(pairs), {"native_capture_sha256": digest,
                              "native_structure_sha256": digests}
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as error:
        raise SnapshotError(f"{path}: {error}") from error


def _parser(command: Condition) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=command.premise)
    parser.set_defaults(capture=None, max_group_rows=None, source_utf8_csv=[], csv_size_only=False)
    if command.accepts_capture:
        parser.add_argument("--capture", type=Path, required=not command.accepts_pair,
                            help="complete Final capture manifest")
    parser.add_argument("--rows", type=int, default=2)
    if command.accepts_pair:
        parser.add_argument("before", nargs="?", type=Path, help="logical before archive defining the inputs")
        parser.add_argument("after", nargs="?", type=Path, help="logical after archive")
        parser.add_argument("--observation", type=Path, help="original logical Initial archive required for a pair")
    if command is Condition.GROUP:
        parser.add_argument("--max-group-rows", type=int, required=True)
    if command.moments:
        parser.add_argument("--source-text-null-marker", default=r"\N",
                            help="exact spelling of a NULL text field in a source export")
    if command is Condition.GROUP or command.moments:
        parser.add_argument("--source-query-timeout-ms", type=int, default=30000,
                            help="deadline for source join indexes and group counts")
    if command.accepts_capture:
        parser.add_argument("--source-utf8-csv", nargs=2, action="append", metavar=("TABLE", "FILE"),
                            help="complete plain UTF-8 table export (repeatable for shards)")
        parser.add_argument("--csv-delimiter", default=",", help="source file field delimiter (default: comma)")
    if command is Condition.CONCAT:
        parser.add_argument("--csv-size-only", action="store_true",
                            help="prove for any valid source shard with the given header and file size")
    parser.add_argument("--construction-timeout-ms", type=int, default=10000)
    add_input_restrictions(parser)
    return parser


def _request(command: Condition, options) -> dict:
    logical = options.capture is None
    scope = "logical_pair_with_before_" if logical else "buffered_results_with_initial_"
    if command is Condition.SCHEDULE:
        from rbo_verifier.conditional_proofs import reduction_schedule_condition
        report = reduction_schedule_condition()
    elif command is Condition.GROUP:
        report = {"scope": scope + "group_limit"}
        report["max_before_group_rows" if logical else "max_initial_group_rows"] = options.max_group_rows
    else:
        suffix = {Condition.SCALAR: "scalar_lookup_limit", Condition.AVERAGE: "avg_inputs",
                  Condition.MOMENT: "moment_inputs", Condition.CONCAT: "concat_inputs"}[command]
        report = {"scope": scope + suffix, **command.input_metadata()}
    if logical:
        report["comparison_scope"] = "OPTIMIZER_TRANSFORMATION_PAIR"
    return {**report, "row_bound": options.rows, "task_bound": TASKS}


def _validate(command: Condition, options) -> None:
    if options.capture is None:
        if not (options.before and options.after and options.observation):
            inputs = "both logical archives and --observation INITIAL"
            raise ValueError("supply " + ("--capture or " if command.accepts_capture else "") + inputs)
    elif command.accepts_pair and (options.before or options.after or options.observation):
        raise ValueError("--capture cannot be combined with logical archives or --observation")
    if options.csv_size_only and not options.source_utf8_csv:
        raise ValueError("--csv-size-only requires --source-utf8-csv")
    if (options.rows < 0 or options.construction_timeout_ms <= 0
            or options.max_group_rows is not None and options.max_group_rows < 0
            or (command is Condition.GROUP or command.moments) and options.source_query_timeout_ms <= 0):
        raise ValueError("row bounds must be nonnegative and timeouts positive")


@dataclass(frozen=True, slots=True)
class _Inputs:
    pairs: tuple[SnapshotPair, ...]
    observation: Snapshot | ResultObservation | None
    catalog: tuple[Table, ...]
    bound: TableRowBounds

    @property
    def logical_pair(self) -> SnapshotPair:
        if self.observation is None or len(self.pairs) != 1:
            raise ValueError("a logical condition requires a pair and its original observation")
        return self.pairs[0]


def _load(command: Condition, options, load_endpoint, load_logical, metadata) -> _Inputs:
    if options.capture is None:
        from rbo_verifier.native_pair import load_native_pair
        before, after, observation, digests = load_native_pair(
            options.before, options.after, options.observation, load_logical, partial(load_logical, observation=True),
        )
        pairs = ((before, after),)
        metadata["native_structure_sha256"] = digests
    else:
        pairs, hashes = load_capture(options.capture, load_endpoint)
        metadata.update(hashes)
        observation = None
    catalog = union_catalog(pairs)
    bound = resolve_input_bounds(options, catalog)
    if command is Condition.SCALAR and options.source_utf8_csv:
        from .source_csv import source_paths
        shards = source_paths(options.source_utf8_csv, catalog, set(), "--source-utf8-csv")
        # A valid shard has at least one separator byte per data record.
        # The CSV pass still checks actual counts against these caps.
        caps = dict(bound.caps)
        for table, paths in shards.items():
            caps[table] = min(caps.get(table, bound.default), sum(p.stat().st_size for p in paths))
        bound = replace(bound, caps=caps)
    metadata.update(bound_json(bound))
    return _Inputs(pairs, observation, catalog, bound)


def _schedules(inputs: _Inputs, metadata: dict) -> dict:
    from rbo_verifier.conditional_proofs import logical_reductions

    check = logical_reductions(*inputs.logical_pair, inputs.observation, inputs.bound)
    if projection := check.prove_projection():
        metadata["schedule_independent_projection"] = projection
    if proof := check.schedule_proof():
        return proof
    if check.left.snapshot.semantic_mode is not None:
        metadata["input_semantic_mode"] = check.left.snapshot.semantic_mode
    return {"status": "UNKNOWN",
            "reason": f"could not match joint reduction inputs, sharing and {check.observation} observations"}


def _source_failure(checked, command, size_only):
    """Identify the first unmet premise for either a pair or a buffered endpoint."""
    count = "row_upper_bound" if size_only else "rows"
    if any(t[count] > t["row_bound"] for t in checked["tables"]):
        return ("source CSV size cannot establish the declared table bound" if size_only else
                "source CSV row count exceeds the declared table bound")
    if command is Condition.CONCAT:
        return "source CSV cannot establish the concat byte limit"
    if command is Condition.GROUP:
        return "source CSV group size estimate exceeds --max-group-rows"
    if command is Condition.SCALAR:
        return "source CSV cannot establish at most one row per scalar lookup"
    failed = next((c for c in checked["checks"] if not c["satisfied"]), None)
    if failed is None:
        return "source CSV did not establish all aggregate premises"
    return f"source CSV cannot establish reduction stability for {failed.get('function', 'avg')} at {failed['node']}"


def _measure(command: Condition, options, inputs: _Inputs, slots) -> dict:
    files, delimiter = options.source_utf8_csv, options.csv_delimiter
    pairs, catalog, bound = inputs.pairs, inputs.catalog, inputs.bound
    if command is Condition.GROUP:
        from .group_csv import check_group_files
        return check_group_files(files, slots, pairs, catalog, bound, options.max_group_rows, delimiter,
                                 options.source_query_timeout_ms)
    if command.moments:
        from .moment_csv import check_moment_files
        return check_moment_files(files, slots, pairs, catalog, bound, delimiter, options.source_query_timeout_ms,
                                  command.initial_field, options.source_text_null_marker)
    if command is Condition.SCALAR:
        from .scalar_csv import check_scalar_files
        return check_scalar_files(files, slots, pairs, catalog, bound, delimiter)
    if command is Condition.CONCAT:
        from .concat_csv import check_source_files
        return check_source_files(files, slots, catalog, bound, delimiter, size_only=options.csv_size_only)
    raise ValueError("a CSV cannot establish a relationship between reduction schedules")


def _source_verdict(command: Condition, options, checked: dict) -> dict:
    """A measurement can establish the listed premises only on the stated source domain."""
    if type(checked.get("satisfied")) is not bool:
        raise ValueError("source CSV check did not report a decision")
    if not checked["satisfied"]:
        return {"status": "UNKNOWN", "reason": _source_failure(checked, command, options.csv_size_only)}
    if requested_fields(options) & COLUMN_RESTRICTIONS:
        return {"status": "VERIFIED_BOUNDED_CONDITIONAL"}
    logical = options.capture is None
    if options.csv_size_only:
        scope = "logical_pair_with_csv_size_limits" if logical else "buffered_results_with_csv_size_limits"
        return {"status": "VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS", "scope": scope}
    scope = "logical_pair_with_csv_source_tables" if logical else "buffered_results_with_csv_source_tables"
    return {"status": "VERIFIED_BOUNDED_FOR_SOURCE_CSV", "scope": scope}


def _verify(command: Condition, options, load_endpoint, load_logical, metadata: dict) -> dict:
    """Only completed checks may add a proof or a verdict to the input metadata."""
    from rbo_verifier.bundle import verify_inputs
    from rbo_verifier.conditional_proofs import verify_logical_inputs
    from rbo_verifier.problem import outcome_equality_metadata

    _validate(command, options)
    with construction_deadline(options.construction_timeout_ms):
        inputs = _load(command, options, load_endpoint, load_logical, metadata)
        if command is Condition.SCHEDULE:
            return _schedules(inputs, metadata)

        logical = None
        if options.capture is None:
            logical = verify_logical_inputs(
                *inputs.logical_pair, inputs.observation, inputs.bound, command, group_limit=options.max_group_rows,
            )
            if logical.semantic_mode is not None:
                metadata["semantic_mode"] = logical.semantic_mode
            metadata[command.pair_field] = logical.inputs
            slots = [logical.initial_slot()]
        else:
            slots = verify_inputs(inputs.pairs, inputs.bound, command, group_limit=options.max_group_rows)
        status = slot_status(slots, len(inputs.pairs), command)
        if logical is None:
            metadata["results"] = slots
        if status == "UNKNOWN":
            if logical is None:
                failed = (str(s["result_ordinal"]) for s in slots if not s["proved"])
                reason = ("physical congruence could not establish equality under the "
                          "reported condition for result ordinals ")
                return {"status": status, "reason": reason + ", ".join(failed)}
            premise = "concat byte limit" if command is Condition.CONCAT else "aggregate condition"
            return {"status": status, "reason": f"logical congruence could not establish {logical.observation} "
                                                f"equality under the reported {premise}"}

    # The source query has its own budget. A failure here leaves the
    # original domain and requirements visible without asserting a proof.
    verdict = {"status": status}
    if options.source_utf8_csv:
        checked = _measure(command, options, inputs, slots)
        metadata["source_csv_check"] = checked
        verdict = _source_verdict(command, options, checked)
    if logical is not None and verdict["status"] != "UNKNOWN":
        if logical.semantic_mode is not None:
            verdict.update(outcome_equality_metadata(metadata.pop("semantic_mode")))
        verdict.update(proof_method=logical.method.code, observation_kind=logical.observation)
    return verdict


def check_input_condition(arguments, load_endpoint, command: Condition, load_logical):
    options = _parser(command).parse_args(arguments)
    metadata = _request(command, options)
    try:
        verdict = _verify(command, options, load_endpoint, load_logical, metadata)
    except (ValueError, OSError, RecursionError, ConstructionTimeout, DeadlineUnavailable) as error:
        verdict = {"status": "UNKNOWN", "reason": str(error) or type(error).__name__}
    if verdict["status"] == "VERIFIED_BOUNDED_CONDITIONAL" and command is not Condition.SCHEDULE:
        verdict["assumptions"] = command.assumptions(pair=options.capture is None, group_limit=options.max_group_rows)
    print(json.dumps({**metadata, **verdict}, sort_keys=True))
    return 0 if verdict["status"] in {
        "VERIFIED_BOUNDED", "VERIFIED_BOUNDED_CONDITIONAL",
        "VERIFIED_BOUNDED_FOR_SOURCE_CSV", "VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS",
    } else 2
