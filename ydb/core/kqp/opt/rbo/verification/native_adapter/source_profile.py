"""Measure table bounds once and use them for complete Initial-to-Final proofs."""

import argparse
import json
from dataclasses import dataclass, field
from operator import itemgetter
from pathlib import Path

from rbo_verifier.bounds import TableRowBounds, base_table_resolver, bound_json, resolve_table_bounds
from rbo_verifier.admission import union_catalog
from rbo_verifier.bundle import verify_endpoint_congruence, verify_inputs
from rbo_verifier.conditions import Condition, slot_status
from rbo_verifier.deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from rbo_verifier.stages import TASKS
from rbo_verifier.types import STRING_TYPES, integer_bounds

from .endpoints import load_capture
from .source_csv import source_integer, source_records


@dataclass
class Source:
    paths: list = field(default_factory=list)
    integers: set = field(default_factory=set)
    text: set = field(default_factory=set)
    dependencies: list = field(default_factory=list)


def _sources(options):
    sources = {}
    for name, path in options.source_utf8_csv:
        sources.setdefault(name, Source()).paths.append(Path(path))
    for specs, attr in ((options.measure_integer, "integers"), (options.measure_text_bytes, "text")):
        for spec in specs:
            table, _, column = spec.rpartition(".")
            if table not in sources or not column:
                raise ValueError(f"{spec!r}: expected a column of a supplied source table")
            getattr(sources[table], attr).add(column)
    for spec in options.check_determines:
        table, _, body = spec.rpartition(":")
        if table not in sources or not body:
            raise ValueError(f"{spec!r}: expected a dependency on a supplied source table")
        sources[table].dependencies.append(spec)
    return sources


def _layout(table, source):
    dependencies = resolve_table_bounds(1, [], [table], dependencies=source.dependencies).dependencies
    numeric = sorted(source.integers | {n for dep in dependencies for n in (*dep.columns, dep.dependent)})
    columns = table.column_map()
    for name in numeric:
        if name not in columns or integer_bounds(columns[name].type) is None:
            raise ValueError(f"{table.name}.{name}: expected a declared integer column")
    for name in source.text:
        if name not in columns or columns[name].type not in STRING_TYPES:
            raise ValueError(f"{table.name}.{name}: expected a declared String or Utf8 column")
    return tuple(columns[n] for n in numeric), tuple(columns[n] for n in sorted(source.text)), dependencies


def _measure_integer_range(rows, position, column, limits, interval):
    # Quantities often repeat across millions of rows. A validated spelling
    # cannot change the range again. Bound retained spellings for large keys.
    seen = set()
    count = 0
    for raw in map(itemgetter(position), rows):
        count += 1
        if raw in seen:
            continue
        value = source_integer(raw, column, limits)
        if len(seen) == 4096:
            seen.clear()
        if len(raw) <= 64:
            seen.add(raw)
        if value is not None:
            if interval[0] is None or value < interval[0]:
                interval[0] = value
            if interval[1] is None or value > interval[1]:
                interval[1] = value
    return count


def _measure_sizes(source, layout, delimiter):
    files = []
    widths = {}
    for path in source.paths:
        with source_records(path, delimiter) as (header, _, _, size):
            for column in layout[1]:
                if column.name not in header:
                    raise ValueError(f"{path}: missing a requested source column")
                widths[column.name] = max(widths.get(column.name, 0), size)
            # k fields require k-1 delimiters and at least one preceding
            # record separator per data row, including the header's.
            files.append({"path": str(path), "bytes": size, "header_fields": len(header),
                          "row_upper_bound": size // len(header)})
    return {"row_upper_bound": sum(f["row_upper_bound"] for f in files), "files": files, "integer_ranges": {},
            "max_text_bytes": {k: v for k, v in widths.items() if v < 2**32}, "dependencies": []}


def _row_cap(source):
    return source["rows"] if "rows" in source else source["row_upper_bound"]


def _measure(source, layout, delimiter):
    numeric, text, deps = layout
    names = {column.name: i for i, column in enumerate(numeric)}
    types = [integer_bounds(column.type) for column in numeric]
    ranges = [[None, None] for column in numeric]
    widths = [0] * len(text)
    # Store one dependent value per distinct non-NULL determinant tuple.
    # A conflict in any shard invalidates that dependency for the whole table.
    images = [{} for dep in deps]
    positions = [([names[k] for k in dep.columns], names[dep.dependent]) for dep in deps]
    files = []
    for path in source.paths:
        with source_records(path, delimiter) as (header, rows, digest, size):
            if any(col.name not in header for col in (*numeric, *text)):
                raise ValueError(f"{path}: missing a requested source column")
            fields = [(header[c.name], c, limit) for c, limit in zip(numeric, types)]
            text_fields = [header[c.name] for c in text]
            if not fields and not text_fields:
                count = sum(1 for _ in rows)
            elif len(fields) == 1 and not (deps or text_fields):
                count = _measure_integer_range(rows, *fields[0], ranges[0])
            else:
                count = 0
                for row in rows:
                    count += 1
                    values = [source_integer(row[i], c, limit) for i, c, limit in fields]
                    for interval, value in zip(ranges, values):
                        if value is not None:
                            if interval[0] is None or value < interval[0]:
                                interval[0] = value
                            if interval[1] is None or value > interval[1]:
                                interval[1] = value
                    for j, i in enumerate(text_fields):
                        widths[j] = max(widths[j], len(row[i].encode("utf-8")))
                    for j, (keys, dependent) in enumerate(positions):
                        image = images[j]
                        if image is not None:
                            key = tuple(values[k] for k in keys)
                            value = values[dependent]
                            if None not in key and image.setdefault(key, value) != value:
                                images[j] = None
            files.append({"path": str(path), "sha256": digest.hexdigest(), "rows": count, "bytes": size})
    return {"rows": sum(f["rows"] for f in files), "files": files,
            "integer_ranges": {c.name: interval for c, interval in zip(numeric, ranges) if c.name in source.integers},
            "max_text_bytes": {c.name: width for c, width in zip(text, widths)},
            "dependencies": [{"columns": dep.columns, "determines": dep.dependent, "holds": image is not None}
                             for dep, image in zip(deps, images)]}


def _bound(rows, tables):
    caps, intervals, widths, dependencies = {}, {}, {}, []
    for name, (layout, measured) in tables.items():
        caps[name] = _row_cap(measured)
        intervals.update({(name, col): tuple(value) for col, value in measured["integer_ranges"].items() if value[0] is not None})
        widths.update({(name, col): value for col, value in measured["max_text_bytes"].items()})
        dependencies.extend(dep for dep, check in zip(layout[2], measured["dependencies"], strict=True) if check["holds"])
    return TableRowBounds(rows, caps, integer_ranges=intervals, dependencies=tuple(dependencies), text_byte_limits=widths)


def _measure_groups(pairs, slots, tables, catalog, options, *, moments=False):
    from .group_csv import check_group_files

    exports = [(table, f["path"]) for table, (_, source) in tables.items() for f in source["files"]]
    full_rows = max((source["rows"] for _, source in tables.values()), default=0)
    bound = TableRowBounds(full_rows, {})
    if moments:
        from .moment_csv import check_moment_files
        measured = check_moment_files(exports, slots, pairs, catalog, bound, options.csv_delimiter,
                                      options.source_query_timeout_ms, Condition.MOMENT.initial_field,
                                      options.source_text_null_marker,
                                      only_group_tables=True)
    else:
        # The upper join retains only positive predicates. Deletion can only
        # reduce its group sizes, so this measurement also bounds subbags.
        measured = check_group_files(exports, slots, pairs, catalog, bound, options.check_group_rows,
                                     options.csv_delimiter, options.source_query_timeout_ms, only_group_tables=True)
    for table in measured["tables"]:
        files = tables[table["table"]][1]["files"]
        if [(f["sha256"], f["rows"]) for f in files] != [(f["sha256"], f["rows"]) for f in table["files"]]:
            raise ValueError("table export changed between the profile and group measurements")
    return measured


def _check_bound(pairs, tables, catalog, options, record, bound, full, result, moment_cache):
    """Return a proof method only after checking every slot and every extra premise."""
    with construction_deadline(options.construction_timeout_ms):
        slots = verify_endpoint_congruence(pairs, bound)
    if slot_status(slots, len(pairs)) == "VERIFIED_BOUNDED":
        return slots, "endpoint_congruence"
    if options.check_group_rows is not None:
        with construction_deadline(options.construction_timeout_ms):
            conditional = verify_inputs(pairs, bound, Condition.GROUP, group_limit=options.check_group_rows)
        if slot_status(conditional, len(pairs), Condition.GROUP) != "UNKNOWN":
            if "source_group_check" not in record:
                try:
                    record["source_group_check"] = _measure_groups(pairs, conditional, tables, catalog, options)
                except (OSError, ValueError) as error:
                    record["source_group_check"] = {"satisfied": False, "reason": str(error)}
            if record["source_group_check"]["satisfied"]:
                return conditional, "source_group_rows"
    if options.check_moments:
        with construction_deadline(options.construction_timeout_ms):
            conditional = verify_inputs(pairs, bound, Condition.MOMENT)
        if slot_status(conditional, len(pairs), Condition.MOMENT) != "UNKNOWN":
            signature = json.dumps(conditional, sort_keys=True)
            if signature not in moment_cache:
                try:
                    measurement = _measure_groups(pairs, conditional, tables, catalog, options, moments=True)
                except (OSError, ValueError) as error:
                    measurement = {"satisfied": False, "reason": str(error)}
                # The first check is shared at capture level. If a smaller
                # domain changes which slots need a premise, bind its new
                # measurement to that specific result.
                destination = result if moment_cache else record
                destination["source_moment_check"] = measurement
                moment_cache[signature] = bound.default, measurement
            origin, measurement = moment_cache[signature]
            result["source_moment_check_row_bound"] = origin
            if measurement["satisfied"]:
                if measurement["subbags_stable"]:
                    return conditional, "source_moment_subbags"
                if full:
                    return conditional, "exact_source_moments"
    return slots, None


def _prove(pairs, tables, catalog, options, record):
    checks = {}
    moment_cache = {}
    proof = None
    for rows in sorted(set(options.rows), reverse=True):
        bound = _bound(rows, tables)
        result = {"task_bound": TASKS, **bound_json(bound)}
        full = all(_row_cap(info) <= rows for _, info in tables.values())
        # A stable mean or deviation of a complete bag can change under
        # reassociation after deletion. Never carry it to a subbag domain.
        if proof is not None and (proof["method"] != "exact_source_moments" or full):
            result.update(results=proof["results"], implied_by_row_bound=proof["row_bound"])
            method = proof["method"]
        else:
            method = None
            try:
                result["results"], method = _check_bound(
                    pairs, tables, catalog, options, record, bound, full, result, moment_cache,
                )
            except (ValueError, RecursionError, ConstructionTimeout, DeadlineUnavailable) as error:
                result["reason"] = str(error)
        if method is not None:
            result["method"] = method
            if options.csv_size_only:
                result["status"] = "VERIFIED_BOUNDED_FOR_CSV_SIZE_LIMITS" if full else "VERIFIED_BOUNDED_FOR_CSV_SIZE_AND_ROW_LIMITS"
            else:
                result["status"] = "VERIFIED_BOUNDED_FOR_SOURCE_CSV" if full else "VERIFIED_BOUNDED_FOR_SOURCE_SUBSETS"
            if not tables:
                result["status"] = "VERIFIED_BOUNDED"
            if proof is None or proof["method"] == "exact_source_moments":
                proof = result
        else:
            result["status"] = "UNKNOWN"
            result.setdefault("reason", "could not establish every result under the measured source constraints")
        checks[rows] = result
    return [checks[rows] for rows in dict.fromkeys(options.rows)]


def main(arguments, load_endpoint):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--capture", type=Path, action="append", required=True, help="complete Final capture (repeatable)")
    p.add_argument("--source-utf8-csv", nargs=2, action="append", required=True, metavar=("TABLE", "FILE"))
    p.add_argument("--csv-delimiter", default=",")
    p.add_argument("--csv-size-only", action="store_true", help="bound rows and text bytes from valid export sizes and headers")
    p.add_argument("--measure-integer", action="append", default=[], metavar="TABLE.COLUMN")
    p.add_argument("--measure-text-bytes", action="append", default=[], metavar="TABLE.COLUMN")
    p.add_argument("--check-determines", action="append", default=[], metavar="TABLE:KEY[,KEY...]=COLUMN")
    p.add_argument("--check-group-rows", type=int, help="try a checked upper bound on the rows reaching each Initial group")
    p.add_argument("--check-moments", action="store_true", help="try exact joined AVG and sample-deviation histograms on complete exports")
    p.add_argument("--source-text-null-marker", default="\\N", help="exact spelling of a NULL text field for --check-moments")
    p.add_argument("--source-query-timeout-ms", type=int, default=30000, help="deadline for source join indexes and group counts")
    p.add_argument("--rows", "--row-bounds", type=int, nargs="+", default=[2])
    p.add_argument("--construction-timeout-ms", type=int, default=10000)
    options = p.parse_args(arguments)
    report = {"scope": "buffered_results_with_measured_table_bounds", "csv_delimiter": options.csv_delimiter,
              "integer_null_markers": ["", "\\N"], "sources": {}, "captures": []}
    try:
        if min(options.rows) < 0 or options.construction_timeout_ms <= 0:
            raise ValueError("row bounds must be nonnegative and construction timeout positive")
        if options.source_query_timeout_ms <= 0 or (options.check_group_rows is not None and options.check_group_rows < 0):
            raise ValueError("group bound must be nonnegative and source query timeout positive")
        if options.csv_size_only:
            if options.measure_integer or options.check_determines or options.check_group_rows is not None or options.check_moments:
                raise ValueError("integer ranges, dependencies and joined aggregate inputs require reading records")
            report["scope"] = "buffered_results_with_csv_size_limits"
            del report["integer_null_markers"]
        if options.check_group_rows is not None:
            report["max_initial_group_rows"] = options.check_group_rows
        sources = _sources(options)
        layouts = {}
        for path in options.capture:
            record = {"capture": str(path)}
            report["captures"].append(record)
            try:
                with construction_deadline(options.construction_timeout_ms):
                    pairs, meta = load_capture(path, load_endpoint)
                    record.update(meta)
                    catalog = union_catalog(pairs)
                    resolve = base_table_resolver(catalog)
                tables = {}
                for name, source in sources.items():
                    table = resolve(name, "--source-utf8-csv", allow_missing=True)
                    if table is None:
                        continue
                    if table.name in tables:
                        raise ValueError(f"source for {table.name!r} was named twice")
                    layout = _layout(table, source)
                    if name in layouts and layouts[name] != (table.name, layout):
                        raise ValueError(f"{name}: source table identity or column declaration differs between captures")
                    if name not in layouts:
                        measure = _measure_sizes if options.csv_size_only else _measure
                        measured = measure(source, layout, options.csv_delimiter)
                        report["sources"][name] = {"table": table.name, **measured}
                        layouts[name] = table.name, layout
                    tables[table.name] = layout, report["sources"][name]
                record["checks"] = _prove(pairs, tables, catalog, options, record)
            except (ValueError, OSError, RecursionError, ConstructionTimeout, DeadlineUnavailable) as error:
                record.update(status="UNKNOWN", reason=str(error))
        unused = sorted(sources.keys() - layouts.keys())
        if unused:
            raise ValueError(f"no measurements for source tables: {', '.join(unused)}")
        success = all(r.get("checks") and all(c["status"] != "UNKNOWN" for c in r["checks"]) for r in report["captures"])
        report["status"] = "VERIFIED" if success else "INCOMPLETE"
    except (ValueError, OSError) as error:
        report.update(status="UNKNOWN", reason=str(error))
    print(json.dumps(report, sort_keys=True))
    return 0 if report["status"] == "VERIFIED" else 2
