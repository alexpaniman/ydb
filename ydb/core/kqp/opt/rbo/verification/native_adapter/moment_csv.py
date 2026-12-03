"""Check integral aggregate input conditions on exact groups traced to raw exports."""

from collections import defaultdict
from contextlib import closing
from itertools import groupby
import time

from rbo_verifier.integral_average import group_profile, rounded_integer
from rbo_verifier.integral_variance import DeviationGroup

from .group_csv import GroupInput, group_database


def _display(value):
    return value.decode("utf-8") if isinstance(value, bytes) else value


class _AverageReductions:
    """Two legal additions of the whole histogram, using logarithmic space."""

    def __init__(self):
        self.left_sum = 0
        self.levels = []

    def add(self, value, copies):
        if not value:
            return
        converted = rounded_integer(value)
        # A balanced block of 2**k identical leaves doubles exactly k times.
        for bit in range(copies.bit_length()):
            if not copies & (1 << bit):
                continue
            term = converted << bit
            self.left_sum = rounded_integer(self.left_sum + term)
            level = 0
            while level < len(self.levels) and self.levels[level] is not None:
                term = rounded_integer(self.levels[level] + term)
                self.levels[level] = None
                level += 1
            if level == len(self.levels):
                self.levels.append(term)
            else:
                self.levels[level] = term

    def report(self, count):
        balanced = 0
        for term in reversed(self.levels):
            if term is not None:
                balanced = rounded_integer(balanced + term)
        examples = []
        for order, total in (("left_fold_blocks", self.left_sum), ("balanced_blocks", balanced)):
            mean = float(total) / float(count)
            examples.append({"order": order, "rounded_sum": total, "mean_hex": mean.hex(), "mean": mean})
        return {"different_means": examples[0]["mean_hex"] != examples[1]["mean_hex"], "examples": examples}


def _profiles(records, source_type, active):
    deviation = DeviationGroup(source_type) if "stddev_samp" in active else None
    sample = []
    rows = 0
    reductions = None

    def runs():
        nonlocal rows, reductions
        for record in records:
            raw, count = record[-2:]
            value = int(raw) if raw is not None else None
            rows += count
            if len(sample) < 9:
                sample.append((value, count))
            if "avg" in active and len(sample) == 9:
                if reductions is None:
                    reductions = _AverageReductions()
                    for v, n in sample[:-1]:
                        reductions.add(v, n)
                reductions.add(value, count)
            if deviation is not None:
                deviation.add(value, count)
            yield value, count

    profiles = {}
    if "avg" in active:
        profile = group_profile(source_type, runs())
        if not profile["admitted"] and len(sample) <= 8:
            profile = group_profile(source_type, sample, compare_reductions=True)
        elif not profile["admitted"] and reductions is not None and 0 < profile["nonnull_count"] < 1 << 64:
            profile["reductions"] = reductions.report(profile["nonnull_count"])
        profiles["avg"] = profile
    else:
        for _ in runs():
            pass
    if deviation is not None:
        profiles["stddev_samp"] = deviation.profile()
    return profiles, rows, sample


def _check_groups(cursor, source_type, functions, keyed, until):
    results = {fn: {"groups_checked": 0, "joined_rows_checked": 0, "satisfied": True, "subbags_stable": True} for fn in functions}
    active = set(functions)
    for key, records in groupby(cursor, key=lambda row: row[:-2]):
        profiles, rows, sample = _profiles(records, source_type, active)
        if time.monotonic() >= until:
            raise ValueError("source group histograms exceeded the source query deadline")
        for fn, profile in profiles.items():
            result = results[fn]
            result["groups_checked"] += 1
            result["joined_rows_checked"] += rows
            # Deletion preserves the subtotal magnitude bound and any
            # constant-input certificate. A proper subbag of three non-NULL
            # deviation inputs has at most two non-NULL members.
            if not (profile["admitted"] and (profile["method"] in {
                    "at_most_two_nonzero", "proper_subtotal_bound", "stable_subbag_sums",
                    "at_most_two_inputs", "constant_partial_means"}
                    or fn == "stddev_samp" and profile["nonnull_count"] <= 3)):
                result["subbags_stable"] = False
            if not profile["admitted"]:
                result.update(satisfied=False, first_unproved_group={
                    "key": [_display(v) for v in key], "rows": rows, "sample_runs": sample[:8],
                    "sample_complete": len(sample) <= 8, "profile": profile})
                active.remove(fn)
        if not active:
            break
    if not keyed:
        for result in results.values():
            # A global aggregate over empty input has one empty group.
            result["groups_checked"] = max(1, result["groups_checked"])
    return results


def check_moment_files(files, slots, pairs, catalog, bound, delimiter, timeout_ms, premise, text_null_marker,
                       *, only_group_tables=False):
    tables = {t.name: t for t in catalog}
    groups = [(slot["result_ordinal"], requirement, GroupInput(initial, requirement, tables, exact=True))
              for slot, (initial, _) in zip(slots, pairs, strict=True) for requirement in slot[premise]]
    checks = []
    with group_database(files, [plan for _, _, plan in groups], catalog, bound, delimiter, timeout_ms,
                        text_null_marker=text_null_marker, only_group_tables=only_group_tables) as (db, ids, sources, until):
        # Both Q39 results share a histogram stream. Every function on the
        # same argument consumes that stream in one pass over the joined rows.
        streams = defaultdict(list)
        for ordinal, requirement, plan in groups:
            columns = ", ".join(field.sql for field in [*plan.keys, plan.argument])
            sql = f"SELECT {columns}, count(*)" + plan.from_sql(ids) + f" GROUP BY {columns} ORDER BY {columns}"
            function = requirement.get("function", "avg")
            record = {"result_ordinal": ordinal, **requirement, "function": function, "sql": sql,
                      "parameters": [_display(v) for v in plan.params]}
            checks.append(record)
            streams[sql, tuple(plan.params), requirement["type"], bool(plan.keys)].append(record)
        for (sql, params, source_type, keyed), consumers in streams.items():
            with closing(db.execute(sql, params)) as cursor:
                reports = _check_groups(cursor, source_type, {c["function"] for c in consumers}, keyed, until)
            for record in consumers:
                record.update(reports[record["function"]])
    return {"method": "exact_source_moment_groups", "delimiter": delimiter, "text_null_marker": text_null_marker,
            "integer_null_markers": ["", "\\N"],
            "tables": sources, "checks": checks,
            "satisfied": all(t["rows"] <= t["row_bound"] for t in sources) and all(c["satisfied"] for c in checks),
            "subbags_stable": all(c["subbags_stable"] for c in checks)}
