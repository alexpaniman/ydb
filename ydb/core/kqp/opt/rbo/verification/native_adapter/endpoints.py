"""Pair all result slots of a completed Final capture on one shared database."""

from dataclasses import replace
from pathlib import Path
import argparse
import json
import re

from rbo_verifier.ir import SnapshotError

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


def check_input_condition(arguments, load_endpoint, command):
    from rbo_verifier.bounds import bound_json, resolve_table_bounds
    from rbo_verifier.integral_average import AVG_INPUT_CONDITION
    from rbo_verifier.integral_variance import DEVIATION_INPUT_CONDITION
    from rbo_verifier.bundle import _union_catalog, verify_average_inputs, verify_concat_inputs, verify_group_bound, verify_scalar_lookup_bound
    from rbo_verifier.cli import _ConstructionDeadlineUnavailable, _ConstructionTimeout, _construction_deadline, add_input_restrictions
    from rbo_verifier.stages import TASKS

    parser = argparse.ArgumentParser(description="Check all result slots subject to the reported Initial input condition")
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--rows", type=int, default=2)
    group_rows = command == "verify-group-bound"
    moments = command in {"verify-avg-inputs", "verify-moment-inputs"}
    if group_rows:
        parser.add_argument("--max-group-rows", type=int, required=True)
    if moments:
        parser.add_argument("--source-text-null-marker", default="\\N", help="exact spelling of a NULL text field in a source export")
    if group_rows or moments:
        parser.add_argument("--source-query-timeout-ms", type=int, default=30000, help="deadline for source join indexes and group counts")
    source_check = group_rows or moments or command in {"verify-concat-inputs", "verify-scalar-lookups"}
    if source_check:
        parser.add_argument("--source-utf8-csv", nargs=2, action="append", default=[], metavar=("TABLE", "FILE"),
                            help="check the required source fields in a complete plain UTF-8 table export (repeatable for shards)")
        parser.add_argument("--csv-delimiter", default=",", help="source file field delimiter (default: comma)")
    if command == "verify-concat-inputs":
        parser.add_argument("--csv-size-only", action="store_true",
                            help="prove for any valid source shard with the given header and file size, without scanning records")
    parser.add_argument("--construction-timeout-ms", type=int, default=10000)
    add_input_restrictions(parser)
    options = parser.parse_args(arguments)
    if command == "verify-scalar-lookups":
        report = {"scope": "buffered_results_with_initial_scalar_lookup_limit", "max_initial_scalar_rows": 1}
    elif command == "verify-avg-inputs":
        report = {"scope": "buffered_results_with_initial_avg_inputs", "input_condition": AVG_INPUT_CONDITION}
    elif command == "verify-moment-inputs":
        report = {"scope": "buffered_results_with_initial_moment_inputs", "input_conditions": {
            "avg": AVG_INPUT_CONDITION, "stddev_samp": DEVIATION_INPUT_CONDITION}}
    elif command == "verify-concat-inputs":
        report = {"scope": "buffered_results_with_initial_concat_inputs", "input_condition": "concat_row_bytes_v1"}
    else:
        report = {"scope": "buffered_results_with_initial_group_limit", "max_initial_group_rows": options.max_group_rows}
    report.update(row_bound=options.rows, task_bound=TASKS)
    try:
        if command == "verify-concat-inputs" and options.csv_size_only and not options.source_utf8_csv:
            raise ValueError("--csv-size-only requires --source-utf8-csv")
        if (options.rows < 0 or (group_rows and options.max_group_rows < 0) or options.construction_timeout_ms <= 0
                or (group_rows or moments) and options.source_query_timeout_ms <= 0):
            raise ValueError("row bounds must be nonnegative and timeouts positive")
        with _construction_deadline(options.construction_timeout_ms):
            pairs, metadata = load_capture(options.capture, load_endpoint)
            report.update(metadata)
            catalog = _union_catalog(pairs)
            bound = resolve_table_bounds(options.rows, options.table_rows, catalog, options.integer_range,
                                         options.determines, options.max_text_bytes, options.max_key_rows, options.max_decimal_abs_sum)
            if command == "verify-scalar-lookups" and options.source_utf8_csv:
                from .source_csv import source_paths
                shards = source_paths(options.source_utf8_csv, catalog, set(), "--source-utf8-csv")
                # A valid raw shard has at least one separator byte per data
                # record. Check the actual counts against these caps after the
                # proof, including when a file changes after this stat.
                caps = dict(bound.caps)
                for table, paths in shards.items():
                    caps[table] = min(caps.get(table, bound.default), sum(p.stat().st_size for p in paths))
                bound = replace(bound, caps=caps)
            report.update(bound_json(bound))
            if command == "verify-avg-inputs":
                slots = verify_average_inputs(pairs, bound)
                premise = "initial_average_inputs"
            elif command == "verify-moment-inputs":
                slots = verify_average_inputs(pairs, bound, include_deviation=True)
                premise = "initial_moment_inputs"
            elif command == "verify-scalar-lookups":
                slots = verify_scalar_lookup_bound(pairs, bound)
                premise = "initial_scalar_lookups"
            elif command == "verify-concat-inputs":
                slots = verify_concat_inputs(pairs, bound)
                premise = "initial_concat_inputs"
            else:
                slots = verify_group_bound(pairs, bound, options.max_group_rows)
                premise = None
            report["results"] = slots
            report["status"] = "VERIFIED_BOUNDED_CONDITIONAL" if all(s["proved"] for s in slots) else "UNKNOWN"
            if premise is not None and all(s["proved"] and s[premise] == [] for s in slots):
                report["status"] = "VERIFIED_BOUNDED"
        if (source_check and options.source_utf8_csv
                and report["status"] in {"VERIFIED_BOUNDED", "VERIFIED_BOUNDED_CONDITIONAL"}):
            if group_rows:
                from .group_csv import check_group_files
                checked = check_group_files(options.source_utf8_csv, slots, pairs, catalog, bound, options.max_group_rows,
                                            options.csv_delimiter, options.source_query_timeout_ms)
            elif moments:
                from .moment_csv import check_moment_files
                checked = check_moment_files(options.source_utf8_csv, slots, pairs, catalog, bound, options.csv_delimiter,
                                             options.source_query_timeout_ms, premise, options.source_text_null_marker)
            elif command == "verify-scalar-lookups":
                from .scalar_csv import check_scalar_files
                checked = check_scalar_files(options.source_utf8_csv, slots, pairs, catalog, bound, options.csv_delimiter)
            else:
                from .concat_csv import check_source_files
                checked = check_source_files(options.source_utf8_csv, slots, catalog, bound,
                                             options.csv_delimiter, size_only=options.csv_size_only)
            report["source_csv_check"] = checked
            if not checked["satisfied"]:
                report["status"] = "UNKNOWN"
            elif any((options.integer_range, options.determines, options.max_text_bytes,
                      options.max_key_rows, options.max_decimal_abs_sum)):
                report["status"] = "VERIFIED_BOUNDED_CONDITIONAL"
            elif command == "verify-concat-inputs" and options.csv_size_only:
                report.update(status="VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS", scope="buffered_results_with_csv_size_limits")
            else:
                report.update(status="VERIFIED_BOUNDED_FOR_SOURCE_CSV", scope="buffered_results_with_csv_source_tables")
    except (ValueError, OSError, RecursionError, _ConstructionTimeout, _ConstructionDeadlineUnavailable) as error:
        report.update(status="UNKNOWN", reason=str(error))
    print(json.dumps(report, sort_keys=True))
    return 0 if report["status"] in {"VERIFIED_BOUNDED", "VERIFIED_BOUNDED_CONDITIONAL", "VERIFIED_BOUNDED_FOR_SOURCE_CSV",
                                     "VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS"} else 2
