"""Check Initial concat byte requirements on complete UTF-8 source table exports."""

from collections import Counter

from .source_csv import source_paths, source_records


def _measure(path, requirements, delimiter, size_only):
    maxima = [0] * len(requirements)
    rows = 0
    with source_records(path, delimiter) as (indexes, records, digest, size):
        names = list(dict.fromkeys(name for req in requirements for name in req["source_utf8_row"]["columns"]))
        if any(name not in indexes for name in names):
            raise ValueError(f"{path}: missing required UTF-8 source column")
        if size_only:
            # In a valid raw UTF-8 export, distinct field payloads in
            # one record occupy disjoint bytes. CSV quoting only adds
            # bytes. Count each repeated field and allow all NULL defaults.
            widths = []
            for req in requirements:
                repeats = Counter(req["source_utf8_row"]["columns"])
                defaults = sum(t["if_null_bytes"] for t in req["columns"])
                widths.append(req["literal_bytes"] + max(repeats.values()) * size + defaults)
            # Each data record needs one preceding record delimiter
            # (including the header's) and at least k-1 field delimiters.
            return {"path": str(path), "bytes": size, "row_upper_bound": size // len(indexes),
                    "max_utf8_bytes": dict.fromkeys(names, size)}, widths
        positions = [indexes[name] for name in names]
        widest = [0] * len(names)
        terms = []
        for req in requirements:
            columns = req["source_utf8_row"]["columns"]
            terms.append([(names.index(c), t["if_null_bytes"]) for c, t in zip(columns, req["columns"], strict=True)])
        for row in records:
            rows += 1
            widths = [len(row[index].encode("utf-8")) for index in positions]
            widest = list(map(max, widest, widths))
            for i, (req, fields) in enumerate(zip(requirements, terms)):
                # The UTF-8 field and its NULL fallback are both covered,
                # independent of the importer's choice of NULL marker.
                width = req["literal_bytes"] + sum(max(widths[j], fallback) for j, fallback in fields)
                maxima[i] = max(maxima[i], width)
    return {"path": str(path), "sha256": digest.hexdigest(), "rows": rows, "max_utf8_bytes": dict(zip(names, widest))}, maxima


def check_source_files(files, slots, catalog, bound, delimiter=",", *, size_only=False):
    by_table = {}
    for slot in slots:
        for req in slot["initial_concat_inputs"]:
            source = req.get("source_utf8_row")
            if source is None:
                raise ValueError("the joined concat arguments do not trace to one stored UTF-8 row")
            by_table.setdefault(source["table"], []).append(req)
    paths = source_paths(files, catalog, by_table.keys(), "--source-utf8-csv")

    tables = []
    for table, shards in paths.items():
        requirements = by_table.get(table, [])
        pieces = []
        maxima = [0] * len(requirements)
        for path in shards:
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
