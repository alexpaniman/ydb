"""Check buffered Final captures and conditional logical transformation pairs."""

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


def _source_failure(checked, command, size_only):
    """Identify the first unmet premise for either a pair or a buffered endpoint."""
    count = "row_upper_bound" if size_only else "rows"
    if any(t[count] > t["row_bound"] for t in checked["tables"]):
        return ("source CSV size cannot establish the declared table bound" if size_only else
                "source CSV row count exceeds the declared table bound")
    if command == "verify-concat-inputs":
        return "source CSV cannot establish the concat byte limit"
    if command == "verify-group-bound":
        return "source CSV group size estimate exceeds --max-group-rows"
    if command == "verify-scalar-lookups":
        return "source CSV cannot establish at most one row per scalar lookup"
    failed = next(c for c in checked["checks"] if not c["satisfied"])
    return f"source CSV cannot establish reduction stability for {failed.get('function', 'avg')} at {failed['node']}"


def check_input_condition(arguments, load_endpoint, command, load_logical):
    from functools import partial
    from rbo_verifier.bounds import bound_json, resolve_table_bounds
    from rbo_verifier.integral_average import AVG_INPUT_CONDITION
    from rbo_verifier.integral_variance import DEVIATION_INPUT_CONDITION
    from rbo_verifier.bundle import _union_catalog, verify_average_inputs, verify_concat_inputs, verify_group_bound, verify_scalar_lookup_bound
    from rbo_verifier.cli import _ConstructionDeadlineUnavailable, _ConstructionTimeout, _construction_deadline, add_input_restrictions
    from rbo_verifier.stages import TASKS

    group_rows = command == "verify-group-bound"
    moments = command in {"verify-avg-inputs", "verify-moment-inputs"}
    concat = command == "verify-concat-inputs"
    pair_or_capture = group_rows or moments or concat
    schedules = command == "verify-reduction-schedules"
    parser = argparse.ArgumentParser(description=(
        "Compare possible logical results assuming the same joint reduction schedules on matched input tuples."
        if schedules else "Check a rewrite subject to the reported input conditions"))
    if schedules:
        parser.set_defaults(capture=None)
    else:
        parser.add_argument("--capture", type=Path, required=not pair_or_capture, help="complete Final capture manifest")
    parser.add_argument("--rows", type=int, default=2)
    if pair_or_capture or schedules:
        parser.add_argument("before", nargs="?", type=Path, help="logical before archive defining the inputs")
        parser.add_argument("after", nargs="?", type=Path, help="logical after archive")
        parser.add_argument("--observation", type=Path, help="original logical Initial archive required for a pair")
    if group_rows:
        parser.add_argument("--max-group-rows", type=int, required=True)
    if moments:
        parser.add_argument("--source-text-null-marker", default="\\N", help="exact spelling of a NULL text field in a source export")
    if group_rows or moments:
        parser.add_argument("--source-query-timeout-ms", type=int, default=30000, help="deadline for source join indexes and group counts")
    source_check = pair_or_capture or command == "verify-scalar-lookups"
    if source_check:
        parser.add_argument("--source-utf8-csv", nargs=2, action="append", default=[], metavar=("TABLE", "FILE"),
                            help="check the required source fields in a complete plain UTF-8 table export (repeatable for shards)")
        parser.add_argument("--csv-delimiter", default=",", help="source file field delimiter (default: comma)")
    if concat:
        parser.add_argument("--csv-size-only", action="store_true",
                            help="prove for any valid source shard with the given header and file size, without scanning records")
    parser.add_argument("--construction-timeout-ms", type=int, default=10000)
    add_input_restrictions(parser)
    options = parser.parse_args(arguments)
    logical = options.capture is None
    scope = "logical_pair_with_before_" if logical else "buffered_results_with_initial_"
    if command == "verify-scalar-lookups":
        report = {"scope": "buffered_results_with_initial_scalar_lookup_limit", "max_initial_scalar_rows": 1}
    elif command == "verify-avg-inputs":
        report = {"scope": scope + "avg_inputs", "input_condition": AVG_INPUT_CONDITION}
    elif command == "verify-moment-inputs":
        report = {"scope": scope + "moment_inputs", "input_conditions": {
            "avg": AVG_INPUT_CONDITION, "stddev_samp": DEVIATION_INPUT_CONDITION}}
    elif schedules:
        report = {"scope": "logical_pair_with_matching_reduction_schedules",
                  "schedule_condition": "joint_reduction_schedules_v1",
                  "assumption": "Both plans allow the same joint visits, flushes and merges on matched input tuples. "
                                "All traits share each visit and use deterministic state transitions. "
                                "All consumers share a site's result.",
                  "claim": "Equality of possible results. Independent runs can round or overflow differently."}
    elif concat:
        report = {"scope": scope + "concat_inputs", "input_condition": "concat_row_bytes_v1"}
    else:
        report = {"scope": scope + "group_limit"}
        report["max_before_group_rows" if logical else "max_initial_group_rows"] = options.max_group_rows
    report.update(row_bound=options.rows, task_bound=TASKS)
    try:
        if logical:
            report["comparison_scope"] = "OPTIMIZER_TRANSFORMATION_PAIR"
            if not (options.before and options.after and options.observation):
                raise ValueError("supply both logical archives and --observation INITIAL" if schedules else
                                 "supply --capture or both logical archives and --observation INITIAL")
        elif pair_or_capture and (options.before or options.after or options.observation):
            raise ValueError("--capture cannot be combined with logical archives or --observation")
        if concat and options.csv_size_only and not options.source_utf8_csv:
            raise ValueError("--csv-size-only requires --source-utf8-csv")
        if (options.rows < 0 or (group_rows and options.max_group_rows < 0) or options.construction_timeout_ms <= 0
                or (group_rows or moments) and options.source_query_timeout_ms <= 0):
            raise ValueError("row bounds must be nonnegative and timeouts positive")
        with _construction_deadline(options.construction_timeout_ms):
            if logical:
                from rbo_verifier.cli import load_native_pair
                before, after, observation, digests = load_native_pair(
                    options.before, options.after, options.observation, load_logical, partial(load_logical, observation=True))
                pairs = ((before, after),)
                report["native_structure_sha256"] = digests
            else:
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
            if schedules:
                from rbo_verifier.bundle import verify_logical_reduction_schedules
                sites, kind, mode, projection = verify_logical_reduction_schedules(before, after, observation, bound)
                if projection is not None:
                    report["schedule_independent_projection"] = projection
                if mode is not None:
                    report["input_semantic_mode"] = mode
                if sites:
                    report["matched_reductions"] = sites
                    if "double_group_traits" in sites[0]:
                        report.update(
                            schedule_condition="joint_double_reduction_schedules_v1",
                            assumption="For each input the plans admit the same nonempty set of joint choices "
                                       "across all groups and traits. Match DISTINCT representatives, ordered "
                                       "reduction trees over contributing values after expanding partial states, "
                                       "operand order, Welford updates and merges, and winners of tied extrema. "
                                       "Preserve correlations between choices and all uses of each result.",
                            claim="Equality of possible results under this assumption. Independent runs can differ.",
                        )
                else:
                    report["reason"] = f"could not match joint reduction inputs, sharing and {kind} observations"
                slots = [{"proved": bool(sites)}]
                premise = None
            elif logical:
                if concat:
                    from rbo_verifier.bundle import verify_logical_concat_inputs
                    proved, inputs, kind, mode = verify_logical_concat_inputs(before, after, observation, bound)
                    key = "concat_inputs"
                else:
                    from rbo_verifier.bundle import verify_logical_aggregate_inputs
                    deviation = command == "verify-moment-inputs"
                    proved, inputs, kind, mode = verify_logical_aggregate_inputs(
                        before, after, observation, bound, group_limit=options.max_group_rows if group_rows else None,
                        include_deviation=deviation)
                    key = "aggregates" if group_rows else ("moment_inputs" if deviation else "average_inputs")
                if mode is not None:
                    report["semantic_mode"] = mode
                report["before_" + key] = inputs
                if not proved:
                    condition = "concat byte limit" if concat else "aggregate condition"
                    report["reason"] = f"logical congruence could not establish {kind} equality under the reported {condition}"
                # Source checks consume the left plan of each pair. The
                # observation anchor supplies no group or histogram facts.
                premise = None if group_rows else "initial_" + key
                slots = [{"result_ordinal": 0, "proved": proved, "initial_" + key: inputs}]
            elif command == "verify-avg-inputs":
                slots = verify_average_inputs(pairs, bound)
                premise = "initial_average_inputs"
            elif command == "verify-moment-inputs":
                slots = verify_average_inputs(pairs, bound, include_deviation=True)
                premise = "initial_moment_inputs"
            elif command == "verify-scalar-lookups":
                slots = verify_scalar_lookup_bound(pairs, bound)
                premise = "initial_scalar_lookups"
            elif concat:
                slots = verify_concat_inputs(pairs, bound)
                premise = "initial_concat_inputs"
            else:
                slots = verify_group_bound(pairs, bound, options.max_group_rows)
                premise = None
            if not logical:
                report["results"] = slots
                failed = [str(s["result_ordinal"]) for s in slots if not s["proved"]]
                if failed:
                    report["reason"] = ("physical congruence could not establish equality under the "
                                        "reported condition for result ordinals " + ", ".join(failed))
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
                report["reason"] = _source_failure(checked, command, concat and options.csv_size_only)
            elif any((options.integer_range, options.determines, options.max_text_bytes,
                      options.max_key_rows, options.max_decimal_abs_sum)):
                report["status"] = "VERIFIED_BOUNDED_CONDITIONAL"
            elif concat and options.csv_size_only:
                report.update(status="VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS",
                              scope="logical_pair_with_csv_size_limits" if logical else "buffered_results_with_csv_size_limits")
            else:
                report.update(status="VERIFIED_BOUNDED_FOR_SOURCE_CSV",
                              scope="logical_pair_with_csv_source_tables" if logical else "buffered_results_with_csv_source_tables")
    except (ValueError, OSError, RecursionError, _ConstructionTimeout, _ConstructionDeadlineUnavailable) as error:
        report.update(status="UNKNOWN", reason=str(error))
    if logical and report["status"] != "UNKNOWN":
        if "semantic_mode" in report:
            from rbo_verifier.verify import outcome_equality_metadata
            report.update(outcome_equality_metadata(report.pop("semantic_mode")))
        method = "joint_reduction_congruence" if schedules else "logical_bag_congruence"
        if concat and report["before_concat_inputs"]:
            method = "logical_checked_concat_congruence"
        report.update(proof_method=method, observation_kind=kind)
    print(json.dumps(report, sort_keys=True))
    return 0 if report["status"] in {"VERIFIED_BOUNDED", "VERIFIED_BOUNDED_CONDITIONAL", "VERIFIED_BOUNDED_FOR_SOURCE_CSV",
                                     "VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS"} else 2
