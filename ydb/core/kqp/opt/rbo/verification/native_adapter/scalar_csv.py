"""Bound the cardinality of closed Initial scalar lookups on complete source exports."""

from rbo_verifier.scalar_lookup import source_lookup
from rbo_verifier.types import integer_bounds

from .source_csv import source_integer, source_paths, source_records


def _measure(table, shards, lookups, cap, delimiter):
    fields = sorted({name for lookup in lookups for name, _ in lookup.filters}
                    | {name for lookup in lookups for name in (lookup.group_columns or ())})
    declarations = table.column_map()
    types = [(declarations[name], integer_bounds(declarations[name].type)) for name in fields]
    indexes = {name: i for i, name in enumerate(fields)}
    # Share a measurement across result slots or bindings with the same lookup.
    # Remember at most two different keys across all shards, including NULL.
    groups = {lookup: {} for lookup in lookups}
    matches = dict.fromkeys(lookups, 0)
    rules = [(lookup, [(indexes[n], frozenset(v)) for n, v in lookup.filters], [indexes[n] for n in (lookup.group_columns or ())])
             for lookup in lookups]
    pieces = []
    for path in shards:
        with source_records(path, delimiter) as (header, records, digest, _):
            if any(name not in header for name in fields):
                raise ValueError(f"{path}: missing required integer lookup column")
            positions = [header[name] for name in fields]
            rows = 0
            for row in records:
                rows += 1
                values = [source_integer(row[i], col, limits) for i, (col, limits) in zip(positions, types)]
                for lookup, conditions, keys in rules:
                    if all(values[i] in allowed for i, allowed in conditions):
                        matches[lookup] += 1
                        if lookup.group_columns is not None and len(groups[lookup]) < 2:
                            groups[lookup][tuple(values[i] for i in keys)] = None
            pieces.append({"path": str(path), "rows": rows, "sha256": digest.hexdigest()})
    checks = []
    for lookup, bindings in lookups.items():
        count = len(groups[lookup]) if lookup.group_columns is not None else min(2, matches[lookup])
        checks.append({"bindings": bindings, "integer_filters": dict(lookup.filters),
                       "sample_source_groups": list(groups[lookup]),
                       "source_group_columns": lookup.group_columns, "matching_source_rows": matches[lookup],
                       "upper_bound_capped_at_two": count, "at_most_one_proved": count <= 1})
    total = sum(piece["rows"] for piece in pieces)
    return {"table": table.name, "files": pieces, "rows": total, "row_bound": cap, "checks": checks,
            "satisfied": total <= cap and all(c["at_most_one_proved"] for c in checks)}


def check_scalar_files(files, slots, pairs, catalog, bound, delimiter):
    by_table = {}
    for slot, (initial, _) in zip(slots, pairs, strict=True):
        for req in slot["initial_scalar_lookups"]:
            lookup = source_lookup(initial, req["root"])
            bindings = by_table.setdefault(lookup.table, {}).setdefault(lookup, [])
            bindings.append({"result_ordinal": slot["result_ordinal"], **req})
    paths = source_paths(files, catalog, by_table.keys(), "--source-utf8-csv")
    tables = {t.name: t for t in catalog}
    checks = [_measure(tables[name], shards, by_table.get(name, {}), bound.caps.get(name, bound.default), delimiter)
              for name, shards in paths.items()]
    return {"satisfied": all(t["satisfied"] for t in checks), "method": "scalar_lookup_records",
            "delimiter": delimiter, "integer_null_markers": ["", "\\N"], "tables": checks}
