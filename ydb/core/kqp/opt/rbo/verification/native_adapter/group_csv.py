"""Upper-bound Initial aggregate group sizes on row-preserving table exports."""

import sqlite3
import tempfile
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from rbo_verifier.group_cardinality import _integer_constant
from rbo_verifier.ir import Column, Filter, Join, Limit, Project, Scan, Sort, _conjuncts
from rbo_verifier.types import INTEGER_TYPES, STRING_TYPES, integer_bounds

from .source_csv import source_integer, source_paths, source_records


def _text(value):
    # Coarsen possible NULL markers, both in source values and constants.
    # This can add equality matches or merge groups, never split a group.
    return b"" if value in ("", "\\N") else value.encode("utf-8")


def _number(value):
    # Columns have no SQLite affinity. Preserve all Uint64 equality classes.
    return str(value) if value is not None and value >= 1 << 63 else value


@dataclass(frozen=True)
class Field:
    scan: int
    table: str
    index: int
    column: Column

    @property
    def sql(self):
        return f"r{self.scan}.c{self.index}"

    @property
    def family(self):
        if self.column.type in INTEGER_TYPES:
            return "integer"
        if self.column.type in STRING_TYPES:
            return "text"
        return None


class GroupInput:
    def __init__(self, snapshot, group, catalog):
        nodes = snapshot.plan.node_map()
        self.tables = []
        self.used = set()
        self.conditions = []
        self.params = []
        self.indexes = defaultdict(list)
        self.dropped = 0
        self.catalog = catalog
        self.consumers = {node for sub in snapshot.plan.subplans for node in sub.consumers}
        names = self._inputs(nodes, group["input"])
        # Forget unknown key expressions. Groups sharing the remaining keys
        # can merge, so the resulting maximum is still an upper bound.
        self.keys = [names[key] for key in group["keys"] if key in names and names[key].family]
        self.used.update(self.keys)

    def _inputs(self, nodes, key):
        node = nodes[key]
        if key in self.consumers:
            raise ValueError(f"{key}: subplan-dependent group input")
        if isinstance(node, Scan):
            table = self.catalog[node.table]
            if table.derived_from is not None or len(self.tables) >= 64:
                raise ValueError(f"{key}: group input requires a base scan within the SQLite join limit")
            pos = len(self.tables)
            self.tables.append(table.name)
            fields = {c.name: Field(pos, table.name, i, c) for i, c in enumerate(table.columns)}
            names = {c.output: fields[c.source] for c in node.columns}
            if node.predicate is not None:
                self._filter(node.predicate, names | {c.output: fields[c.source] for c in node.predicate_columns})
            return names
        if isinstance(node, Join) and node.kind in {"cross", "inner"}:
            left, right = self._inputs(nodes, node.left), self._inputs(nodes, node.right)
            if left.keys() & right.keys():
                raise ValueError(f"{key}: overlapping join column identities")
            for pair in node.keys:
                self._equality(left.get(pair.left), right.get(pair.right), pair.equal_nulls)
            names = left | right
            self._filter(node.predicate, names)
            return names
        if isinstance(node, (Project, Filter, Limit, Sort)):
            names = self._inputs(nodes, node.input)
            if isinstance(node, Filter):
                self._filter(node.predicate, names)
            if isinstance(node, Project):
                return {c.output: names[c.expression.column] for c in node.columns
                        if c.expression.kind == "column" and c.expression.column in names}
            return names
        raise ValueError(f"{key}: unsupported aggregate-input operator {type(node).__name__}")

    def _equality(self, left, right, null_safe):
        if left is None or right is None or not left.family or left.family != right.family:
            self.dropped += 1
            return
        self.used.update((left, right))
        self.conditions.append(f"{left.sql} {'IS' if null_safe else '='} {right.sql}")
        if left.scan != right.scan:
            self.indexes[left.scan, right.scan].append(left.index)
            self.indexes[right.scan, left.scan].append(right.index)

    def _filter(self, predicate, names):
        for term in _conjuncts(predicate):
            if term.kind == "literal" and term.value is True:
                continue
            if term.kind not in {"eq", "in"}:
                self.dropped += 1
                continue
            first, *items = term.args
            if term.kind == "eq" and first.kind != "column" and items[0].kind == "column":
                first, items = items[0], [first]
            field = names.get(first.column) if first.kind == "column" else None
            if term.kind == "eq" and items[0].kind == "column":
                self._equality(field, names.get(items[0].column), term.null_safe)
                continue
            if field is None or not field.family:
                self.dropped += 1
                continue
            values = []
            for item in items:
                if field.family == "integer" and (value := _integer_constant(item)) is not None:
                    values.append(_number(value))
                elif field.family == "text" and item.kind == "literal" and item.result_type in STRING_TYPES:
                    values.append(_text(item.value))
                else:
                    break
            else:
                self.conditions.append(f"{field.sql} IN ({','.join('?' for _ in values)})")
                self.params.extend(values)
                self.used.add(field)
                self.indexes[field.scan, field.scan].append(field.index)
                continue
            self.dropped += 1

    def count(self, db, ids, counts):
        joins = ", ".join(f"t{ids[t]} AS r{i}" for i, t in enumerate(self.tables))
        where = " WHERE " + " AND ".join(self.conditions) if self.conditions else ""
        keys = " GROUP BY " + ",".join(k.sql for k in self.keys) if self.keys else ""
        sql = "SELECT coalesce(max(n),0), coalesce(sum(n),0) FROM (SELECT count(*) AS n FROM " + joins + where + keys + ")"
        # Two buffered outputs can use exactly the same aggregate input.
        # Count its bag once on this immutable database, including bindings.
        key = sql, tuple(self.params)
        if key not in counts:
            counts[key] = db.execute(sql, self.params).fetchone()
        maximum, rows = counts[key]
        return {"upper_group_rows": maximum, "joined_rows_upper": rows, "retained_keys": [k.sql for k in self.keys],
                "omitted_conjuncts": self.dropped, "sql": sql,
                "parameters": [v.hex() if isinstance(v, bytes) else v for v in self.params]}


def _load_table(db, index, table, shards, fields, delimiter):
    # A scan may contribute multiplicity even if no value is read from it.
    # An additional export outside the group needs only a row count.
    scanned = fields is not None
    selected = sorted(fields or ())
    cols = [table.columns[i] for i in selected]
    db.execute(f"CREATE TABLE t{index} (" + (",".join(f"c{i}" for i in selected) or "unused") + ")")
    placeholders = ",".join("?" for _ in selected) or "NULL"
    files = []
    for path in shards:
        with source_records(path, delimiter) as (header, rows, digest, _):
            if any(col.name not in header for col in cols):
                raise ValueError(f"{path}: missing required aggregate-input column")
            positions = [(header[c.name], c, integer_bounds(c.type)) for c in cols]
            if scanned:
                start = db.total_changes
                db.executemany(f"INSERT INTO t{index} VALUES ({placeholders})", (
                    tuple(_number(source_integer(row[i], c, limits)) if limits else _text(row[i]) for i, c, limits in positions)
                    for row in rows))
                count = db.total_changes - start
            else:
                count = sum(1 for _ in rows)
            files.append({"path": str(path), "sha256": digest.hexdigest(), "rows": count})
    return {"table": table.name, "relation": f"t{index}", "columns": {f"c{i}": table.columns[i].name for i in selected},
            "files": files, "rows": sum(f["rows"] for f in files)}


def check_group_files(files, slots, pairs, catalog, bound, limit, delimiter, timeout_ms, *, only_group_tables=False):
    tables = {t.name: t for t in catalog}
    groups = []
    required = defaultdict(set)
    for slot, (initial, _) in zip(slots, pairs, strict=True):
        for group in slot["initial_aggregates"]:
            plan = GroupInput(initial, group, tables)
            for name in plan.tables:
                required[name].update(f.index for f in plan.used if f.table == name)
            groups.append((slot["result_ordinal"], group, plan))
    paths = source_paths(files, catalog, required.keys(), "--source-utf8-csv")
    if only_group_tables:
        paths = {table: shards for table, shards in paths.items() if table in required}
    ids = {t: i for i, t in enumerate(paths)}
    checks = []
    sources = []
    with tempfile.TemporaryDirectory() as work:
        db = sqlite3.connect(Path(work) / "groups.sqlite")
        try:
            db.execute("PRAGMA journal_mode=OFF")
            db.execute("PRAGMA temp_store=FILE")
            for name, shards in paths.items():
                source = _load_table(db, ids[name], tables[name], shards, required.get(name), delimiter)
                source["row_bound"] = bound.caps.get(name, bound.default)
                sources.append(source)
            until = time.monotonic() + timeout_ms / 1000
            db.set_progress_handler(lambda: int(time.monotonic() >= until), 20000)
            indexes = {(ids[plan.tables[scan]], tuple(dict.fromkeys(cols)))
                       for _, _, plan in groups for (scan, _), cols in plan.indexes.items()}
            for i, (table, cols) in enumerate(sorted(indexes)):
                db.execute(f"CREATE INDEX x{i} ON t{table} (" + ",".join(f"c{k}" for k in cols) + ")")
            db.execute("ANALYZE")
            counts = {}
            for ordinal, group, plan in groups:
                measurement = plan.count(db, ids, counts)
                checks.append({"result_ordinal": ordinal, **group, **measurement,
                               "satisfied": measurement["upper_group_rows"] <= limit})
        except sqlite3.Error as error:
            raise ValueError(f"source group count: {error}") from error
        finally:
            db.close()
    return {"method": "source_group_rows", "delimiter": delimiter, "tables": sources, "checks": checks,
            "satisfied": all(t["rows"] <= t["row_bound"] for t in sources) and all(c["satisfied"] for c in checks)}
