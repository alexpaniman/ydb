"""Upper-bound Initial aggregate group sizes on row-preserving table exports."""

import sqlite3
import tempfile
import time
from collections import defaultdict
from contextlib import contextmanager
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
    def __init__(self, snapshot, group, catalog, *, exact=False):
        nodes = snapshot.plan.node_map()
        self.tables = []
        self.used = set()
        self.conditions = []
        self.params = []
        self.indexes = defaultdict(list)
        self.join_columns = []
        self.literal_filters = defaultdict(list)
        self.dropped = 0
        self.catalog = catalog
        self.exact = exact
        self.consumers = {node for sub in snapshot.plan.subplans for node in sub.consumers}
        names = self._inputs(nodes, group["input"])
        # Forget unknown key expressions. Groups sharing the remaining keys
        # can merge, so the resulting maximum is still an upper bound.
        self.keys = [names[key] for key in group["keys"] if key in names and names[key].family]
        self.used.update(self.keys)
        if exact:
            if self.dropped or len(self.keys) != len(group["keys"]):
                raise ValueError(f"{group['input']}: exact group histograms require every predicate and grouping key")
            self.argument = names.get(group["argument"])
            if self.argument is None or self.argument.column.type != group["type"] or self.argument.family != "integer":
                raise ValueError(f"{group['argument']}: aggregate argument must trace to a stored integer of the declared type")
            self.used.add(self.argument)

    def _inputs(self, nodes, key):
        node = nodes[key]
        if key in self.consumers:
            raise ValueError(f"{key}: subplan-dependent group input")
        if isinstance(node, Scan):
            if self.exact and node.pushed_limit is not None:
                raise ValueError(f"{key}: exact group histograms cannot discard a pushed limit")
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
            if self.exact and (isinstance(node, Limit) or isinstance(node, Sort) and node.limit is not None):
                raise ValueError(f"{key}: exact group histograms cannot discard an input limit")
            names = self._inputs(nodes, node.input)
            if isinstance(node, Filter):
                self._filter(node.predicate, names)
            if isinstance(node, Project):
                # A Void marker for COUNT(*) cannot change an AVG histogram.
                # Leave it unmapped so any use as a key, filter or argument
                # still fails the exact input checks.
                if self.exact and (node.logical_window or any(
                        c.expression.kind not in {"column", "void"} or c.error_on_null
                        or c.require_total or c.require_at_most_one is not None
                        for c in node.columns)):
                    raise ValueError(f"{key}: exact group histograms require a direct column projection")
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
            self.join_columns.extend(((left, right), (right, left)))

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
                    values.append(item.value.encode("utf-8") if self.exact else _text(item.value))
                else:
                    break
            else:
                self.conditions.append(f"{field.sql} IN ({','.join('?' for _ in values)})")
                self.params.extend(values)
                self.used.add(field)
                self.indexes[field.scan, field.scan].append(field.index)
                self.literal_filters[field.scan].append((field.index, tuple(values)))
                continue
            self.dropped += 1

    def from_sql(self, ids):
        joins = ", ".join(f"t{ids[t]} AS r{i}" for i, t in enumerate(self.tables))
        where = " WHERE " + " AND ".join(self.conditions) if self.conditions else ""
        return " FROM " + joins + where

    def count(self, db, ids, counts):
        keys = " GROUP BY " + ",".join(k.sql for k in self.keys) if self.keys else ""
        sql = "SELECT coalesce(max(n),0), coalesce(sum(n),0) FROM (SELECT count(*) AS n" + self.from_sql(ids) + keys + ")"
        # Two buffered outputs can use exactly the same aggregate input.
        # Count its bag once on this immutable database, including bindings.
        key = sql, tuple(self.params)
        if key not in counts:
            counts[key] = db.execute(sql, self.params).fetchone()
        maximum, rows = counts[key]
        return {"upper_group_rows": maximum, "joined_rows_upper": rows, "retained_keys": [k.sql for k in self.keys],
                "omitted_conjuncts": self.dropped, "sql": sql,
                "parameters": [v.hex() if isinstance(v, bytes) else v for v in self.params]}


def _column_parser(column, text_null_marker):
    limits = integer_bounds(column.type)
    if limits:
        # Dates, warehouse keys and quantities often repeat across millions
        # of rows. Stop retaining spellings for high-cardinality columns.
        cache = {}

        def integer(raw):
            nonlocal cache
            if cache is not None and raw in cache:
                return cache[raw]
            value = _number(source_integer(raw, column, limits))
            if cache is not None:
                if len(cache) == 4096:
                    cache = None
                elif len(raw) <= 64:
                    cache[raw] = value
            return value

        return integer
    if text_null_marker is None:
        return _text

    def text(raw):
        if raw == text_null_marker:
            if not column.nullable:
                raise ValueError(f"{column.name}: NULL marker for a non-nullable text field")
            return None
        return raw.encode("utf-8")

    return text


def _common_join_filters(plans):
    """Keep only restrictions necessary for every occurrence of the base table."""
    common = {}
    for plan in plans:
        per_scan = [set() for _ in plan.tables]
        for field, joined in plan.join_columns:
            filters = plan.literal_filters.get(joined.scan)
            if filters and field.table != joined.table:
                per_scan[field.scan].add((field.index, joined.table, joined.index, tuple(filters)))
        for table, restrictions in zip(plan.tables, per_scan):
            if table in common:
                common[table].intersection_update(restrictions)
            else:
                common[table] = restrictions
    return common


def _allowed_join_keys(db, ids, complete_tables, restrictions):
    allowed = []
    for column, table, key, filters in restrictions:
        if table not in complete_tables:
            continue
        conditions = [f"c{i} IN (" + ",".join("?" for _ in values) + ")" for i, values in filters]
        params = [v for _, values in filters for v in values]
        sql = f"SELECT DISTINCT c{key} FROM t{ids[table]} WHERE " + " AND ".join(conditions) + " LIMIT 4097"
        keys = {value for value, in db.execute(sql, params)}
        if len(keys) <= 4096:
            allowed.append((column, keys))
    return allowed


def _load_table(db, index, table, shards, fields, delimiter, text_null_marker, allowed):
    # A scan may contribute multiplicity even if no value is read from it.
    # An additional export outside the group needs only a row count.
    scanned = fields is not None
    selected = sorted(fields or ())
    cols = [table.columns[i] for i in selected]
    db.execute(f"CREATE TABLE t{index} (" + (",".join(f"c{i}" for i in selected) or "unused") + ")")
    placeholders = ",".join("?" for _ in selected) or "NULL"
    key_filters = [(selected.index(col), values) for col, values in allowed]
    files = []
    inserted = 0
    for path in shards:
        with source_records(path, delimiter) as (header, rows, digest, _):
            if any(col.name not in header for col in cols):
                raise ValueError(f"{path}: missing required aggregate-input column")
            positions = [(header[c.name], _column_parser(c, text_null_marker)) for c in cols]
            if scanned:
                start = db.total_changes
                values = (tuple(parse(row[i]) for i, parse in positions) for row in rows)
                insert = f"INSERT INTO t{index} VALUES ({placeholders})"
                if key_filters:
                    count = 0

                    def matching_rows():
                        nonlocal count
                        for item in values:
                            count += 1
                            if all(item[i] in keys for i, keys in key_filters):
                                yield item

                    db.executemany(insert, matching_rows())
                else:
                    db.executemany(insert, values)
                    count = db.total_changes - start
                inserted += db.total_changes - start
            else:
                count = sum(1 for _ in rows)
            files.append({"path": str(path), "sha256": digest.hexdigest(), "rows": count})
    source = {"table": table.name, "relation": f"t{index}", "columns": {f"c{i}": table.columns[i].name for i in selected},
              "files": files, "rows": sum(f["rows"] for f in files)}
    if key_filters:
        source["rows_after_join_filters"] = inserted
    return source


@contextmanager
def group_database(files, plans, catalog, bound, delimiter, timeout_ms, *, only_group_tables=False, text_null_marker=None):
    tables = {t.name: t for t in catalog}
    required = defaultdict(set)
    for plan in plans:
        for name in plan.tables:
            required[name].update(f.index for f in plan.used if f.table == name)
    paths = source_paths(files, catalog, required.keys(), "--source-utf8-csv")
    if only_group_tables:
        paths = {table: shards for table, shards in paths.items() if table in required}
    ids = {t: i for i, t in enumerate(paths)}
    sources = []
    with tempfile.TemporaryDirectory() as work:
        db = sqlite3.connect(Path(work) / "groups.sqlite")
        try:
            db.execute("PRAGMA journal_mode=OFF")
            db.execute("PRAGMA temp_store=FILE")
            common = _common_join_filters(plans)
            dimensions = {ref for restrictions in common.values() for _, ref, _, _ in restrictions}
            complete_tables = set()
            for name in sorted(paths, key=lambda t: t not in dimensions):
                allowed = _allowed_join_keys(db, ids, complete_tables, common.get(name, ()))
                source = _load_table(db, ids[name], tables[name], paths[name], required.get(name), delimiter, text_null_marker, allowed)
                source["row_bound"] = bound.caps.get(name, bound.default)
                sources.append(source)
                # Bound optional lookup work. The original SQL still checks
                # every predicate if either side is too large to prefilter.
                if name in dimensions and not allowed and source["rows"] <= 1000000:
                    complete_tables.add(name)
            sources.sort(key=lambda t: ids[t["table"]])
            until = time.monotonic() + timeout_ms / 1000
            db.set_progress_handler(lambda: int(time.monotonic() >= until), 20000)
            indexes = {(ids[plan.tables[scan]], tuple(dict.fromkeys(cols)))
                       for plan in plans for (scan, _), cols in plan.indexes.items()}
            for i, (table, cols) in enumerate(sorted(indexes)):
                db.execute(f"CREATE INDEX x{i} ON t{table} (" + ",".join(f"c{k}" for k in cols) + ")")
            db.execute("ANALYZE")
            yield db, ids, sources, until
        except sqlite3.Error as error:
            raise ValueError(f"source group count: {error}") from error
        finally:
            db.close()


def check_group_files(files, slots, pairs, catalog, bound, limit, delimiter, timeout_ms, *, only_group_tables=False):
    tables = {t.name: t for t in catalog}
    groups = [(slot["result_ordinal"], group, GroupInput(initial, group, tables))
              for slot, (initial, _) in zip(slots, pairs, strict=True) for group in slot["initial_aggregates"]]
    checks = []
    with group_database(files, [plan for _, _, plan in groups], catalog, bound, delimiter, timeout_ms,
                        only_group_tables=only_group_tables) as (db, ids, sources, _):
        counts = {}
        for ordinal, group, plan in groups:
            measurement = plan.count(db, ids, counts)
            checks.append({"result_ordinal": ordinal, **group, **measurement, "satisfied": measurement["upper_group_rows"] <= limit})
    return {"method": "source_group_rows", "delimiter": delimiter, "tables": sources, "checks": checks,
            "satisfied": all(t["rows"] <= t["row_bound"] for t in sources) and all(c["satisfied"] for c in checks)}
