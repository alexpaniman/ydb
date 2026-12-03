"""Check Initial concat byte requirements on complete UTF-8 source table exports."""

import csv
import hashlib
import os
from collections import Counter
from contextlib import contextmanager
from pathlib import Path
from threading import Lock

from rbo_verifier.bounds import base_table_resolver


_FIELD_LIMIT_LOCK = Lock()


@contextmanager
def _csv_stream(path):
    with path.open(encoding="utf-8", newline="") as stream, _FIELD_LIMIT_LOCK:
        # csv's parser limit is process-wide. A field in this file cannot
        # contain more characters than the file contains bytes.
        original = csv.field_size_limit()
        try:
            csv.field_size_limit(max(original, os.fstat(stream.fileno()).st_size))
            yield stream
        finally:
            csv.field_size_limit(original)


def _measure(path, requirements, delimiter, size_only):
    digest = hashlib.sha256()
    maxima = [0] * len(requirements)
    rows = 0
    with _csv_stream(path) as stream:
        def lines():
            for line in stream:
                digest.update(line.encode("utf-8"))
                yield line

        reader = csv.reader(lines(), delimiter=delimiter, strict=True)
        try:
            header = next(reader, [])
            if not header or len(set(header)) != len(header):
                raise ValueError(f"{path}: expected a CSV header with unique column names")
            indexes = {name: i for i, name in enumerate(header)}
            names = list(dict.fromkeys(name for req in requirements for name in req["source_utf8_row"]["columns"]))
            if any(name not in indexes for name in names):
                raise ValueError(f"{path}: missing required UTF-8 source column")
            if size_only:
                # In a valid raw UTF-8 export, distinct field payloads in
                # one record occupy disjoint bytes. CSV quoting only adds
                # bytes. Count each repeated field and allow all NULL defaults.
                size = os.fstat(stream.fileno()).st_size
                widths = []
                for req in requirements:
                    repeats = Counter(req["source_utf8_row"]["columns"])
                    defaults = sum(t["if_null_bytes"] for t in req["columns"])
                    widths.append(req["literal_bytes"] + max(repeats.values()) * size + defaults)
                # Each data record needs one preceding record delimiter
                # (including the header's) and at least k-1 field delimiters.
                return {"path": str(path), "bytes": size, "row_upper_bound": size // len(header),
                        "max_utf8_bytes": dict.fromkeys(names, size)}, widths
            positions = [indexes[name] for name in names]
            widest = [0] * len(names)
            terms = []
            for req in requirements:
                columns = req["source_utf8_row"]["columns"]
                terms.append([(names.index(c), t["if_null_bytes"]) for c, t in zip(columns, req["columns"], strict=True)])
            for row in reader:
                if len(row) != len(header):
                    raise ValueError(f"{path}:{reader.line_num}: unexpected number of CSV fields")
                rows += 1
                widths = [len(row[index].encode("utf-8")) for index in positions]
                widest = list(map(max, widest, widths))
                for i, (req, fields) in enumerate(zip(requirements, terms)):
                    # The UTF-8 field and its NULL fallback are both covered,
                    # independent of the importer's choice of NULL marker.
                    width = req["literal_bytes"] + sum(max(widths[j], fallback) for j, fallback in fields)
                    maxima[i] = max(maxima[i], width)
        except csv.Error as error:
            raise ValueError(f"{path}:{reader.line_num}: {error}") from error
    return {"path": str(path), "sha256": digest.hexdigest(), "rows": rows, "max_utf8_bytes": dict(zip(names, widest))}, maxima


def check_source_files(files, slots, catalog, bound, delimiter=",", *, size_only=False):
    if len(delimiter) != 1 or delimiter in {'"', '\r', '\n', '\0'}:
        raise ValueError("the CSV delimiter must be one character distinct from the quote and record delimiters")
    resolve = base_table_resolver(catalog)
    by_table = {}
    for slot in slots:
        for req in slot["initial_concat_inputs"]:
            source = req.get("source_utf8_row")
            if source is None:
                raise ValueError("the joined concat arguments do not trace to one stored UTF-8 row")
            by_table.setdefault(source["table"], []).append(req)
    paths = {}
    for name, file_name in files:
        table = resolve(name, "--source-utf8-csv").name
        paths.setdefault(table, []).append(Path(file_name))
    if not by_table.keys() <= paths.keys():
        raise ValueError("provide complete source files for every table with a concat requirement")

    tables = []
    for table, source_paths in paths.items():
        requirements = by_table.get(table, [])
        pieces = []
        maxima = [0] * len(requirements)
        for path in source_paths:
            piece, widths = _measure(path, requirements, delimiter, size_only)
            pieces.append(piece)
            maxima = list(map(max, maxima, widths))
        count_field = "row_upper_bound" if size_only else "rows"
        rows = sum(piece[count_field] for piece in pieces)
        cap = min(bound.default, bound.caps.get(table, bound.default))
        widths = {name: max(piece["max_utf8_bytes"][name] for piece in pieces) for name in pieces[0]["max_utf8_bytes"]}
        checks = [{"input": req["input"], "output": req["output"], "upper_bytes": width, "max_bytes": req["max_bytes"]}
                  for req, width in zip(requirements, maxima)]
        tables.append({"table": table, "files": pieces, count_field: rows, "row_bound": cap, "max_utf8_bytes": widths, "checks": checks,
                       "satisfied": rows <= cap and all(c["upper_bytes"] <= c["max_bytes"] for c in checks)})
    return {"satisfied": all(t["satisfied"] for t in tables), "method": "file_size" if size_only else "records",
            "delimiter": delimiter, "tables": tables}
