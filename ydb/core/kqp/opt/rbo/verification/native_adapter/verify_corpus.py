"""Replay imported native rewrites with a small, process-local plan cache."""

import argparse
from collections import Counter, OrderedDict, defaultdict, deque
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import json
import multiprocessing
from pathlib import Path
import sys

from offline.corpus import OfflineError, load_corpus, relative_file, via_roles
from .archive import MemberChecks, archive_digest
from .cli import check_pair, load_for_verification


class PlanCache:
    """Keep only decoded inputs, never a proof, solver state or verdict."""

    def __init__(self):
        self.plans = OrderedDict()
        self.checks = MemberChecks()

    def load(self, path, *, expected, allow_native_context=False, observation=False,
             window_program=False, explicit_rows=False):
        # A terminal observation, explicit rows and a contextual boundary
        # may interpret identical bytes differently. Pin every mode.
        key = (expected[path], allow_native_context, observation, window_program, explicit_rows)
        if key in self.plans:
            if archive_digest(path) != expected[path]:
                raise OfflineError(f"archive changed before reuse: {path}")
            self.plans.move_to_end(key)
            return self.plans[key]
        plan, digest = load_for_verification(
            path, allow_native_context=allow_native_context, observation=observation,
            window_program=window_program, explicit_rows=explicit_rows, checks=self.checks)
        if digest != expected[path]:
            raise OfflineError(f"archive changed during decoding: {path}")
        # Allow room for the original result, adjacent plans and one
        # alternate window decoding even when checking a long chain.
        self.plans[key] = plan, digest
        if len(self.plans) > 4:
            self.plans.popitem(last=False)
        return plan, digest


def _chain_order(cases):
    """Keep the previous output hot when the next rewrite reads the same bytes."""
    starts = defaultdict(deque)
    ends = set()
    for case in cases:
        inputs = case["inputs"]
        starts[inputs["before"]["sha256"]].append(case)
        ends.add(inputs["after"]["sha256"])

    # Start with open chains, including fragments left by selection. A
    # second pass picks up branches, duplicate edges, self-loops and cycles.
    # Each pop schedules exactly one case, regardless of repeated digests.
    roots = [key for key in starts if key not in ends]
    for start in [*roots, *starts]:
        while starts[start]:
            key = start
            while starts.get(key):
                case = starts[key].popleft()
                yield case
                key = case["inputs"]["after"]["sha256"]


def _check_group(job):
    """Cases with the same original observation usually share adjacent plans."""
    root, cases, flags = job
    cache = PlanCache()
    results = []
    for case in _chain_order(cases):
        inputs = case["inputs"]
        paths = {role: relative_file(root, item["path"]) for role, item in inputs.items()}
        expected = {paths[role]: item["sha256"] for role, item in inputs.items()}
        observation = paths["observation"]
        if expected[observation] == expected[paths["before"]]:
            # load_native_pair uses the complete before plan for this
            # exact digest. Check the separate file even though its
            # observation-only decoding would be discarded.
            if archive_digest(observation) != expected[observation]:
                raise OfflineError(f"archive changed before reuse: {observation}")
            observation = paths["before"]
        args = [str(paths["before"]), str(paths["after"]), "--observation", str(observation), *flags]
        if "--explicit-rows" not in flags:
            for role in via_roles(inputs):
                args.extend(["--via", str(paths[role])])

        code, verdict = check_pair(args, partial(cache.load, expected=expected))
        results.append((code, {"case_id": case["id"], "case_sha256": case["sha256"], "verdict": verdict}))
    return results


def _selected(options):
    cases = load_corpus(options.corpus, workers=options.workers)["cases"]
    ids = set(options.case)
    if missing := ids.difference(c["id"] for c in cases):
        raise OfflineError(f"unknown case IDs: {sorted(missing)}")
    selected = []
    for case in cases:
        if ids and case["id"] not in ids:
            continue
        provenance = case["provenance"]
        event = provenance.get("event") or {}
        if not isinstance(event, dict):
            raise OfflineError(f"invalid optimizer event in {case['id']}")
        if options.rule and options.rule != event.get("name"):
            continue
        if options.stage and options.stage != event.get("stage", provenance.get("stage")):
            continue
        if case["scope"] != "native-pair":
            raise OfflineError(f"{case['id']} requires a native-pair corpus")
        inputs = case["inputs"]
        if options.changed_only and inputs["before"]["sha256"] == inputs["after"]["sha256"]:
            continue
        selected.append(case)
    if not selected:
        raise OfflineError("no matching native pairs")
    return selected


def run(options):
    cases = _selected(options)
    bounds = list(dict.fromkeys(options.row_bounds or [options.rows]))
    flags = ["--row-bounds" if options.row_bounds else "--rows", *map(str, bounds),
             "--solver", str(options.solver), "--timeout-ms", str(options.timeout_ms),
             "--construction-timeout-ms", str(options.construction_timeout_ms)]
    if options.explicit_rows:
        flags.append("--explicit-rows")
    if options.search_scalar_witness:
        flags.append("--search-scalar-witness")
    if options.explain_proof:
        flags.append("--explain-proof")
    groups = defaultdict(list)
    for case in cases:
        groups[case["inputs"]["observation"]["sha256"]].append(case)
    jobs = [(options.corpus, group, flags) for group in groups.values()]
    workers = min(options.workers, len(jobs))
    if workers == 1:
        results = [item for job in jobs for item in _check_group(job)]
    else:
        # Wide plans cost more to decode. Start the largest groups first
        # so they can overlap smaller jobs at the end of the queue.
        jobs.sort(key=lambda job: sum(item["bytes"] for case in job[1]
                                      for item in case["inputs"].values()), reverse=True)
        # Fork once per worker before any checks. POSIX construction timers
        # and solver requests stay private to the worker's main thread.
        with ProcessPoolExecutor(workers, mp_context=multiprocessing.get_context("fork")) as pool:
            results = [item for group in pool.map(_check_group, jobs) for item in group]
    by_id = {row["case_id"]: row for _, row in results}
    ordered = [by_id[case["id"]] for case in cases]
    code = max(rc for rc, _ in results)
    if options.row_bounds:
        # The single-pair command owns all cross-bound reasoning. Summarize
        # only complete sweeps, including any per-bound admission failures.
        counts = {str(n): Counter() for n in bounds}
        for row in ordered:
            sweep = row["verdict"].get("results", ())
            if [v["row_bound"] for v in sweep] != bounds:
                reason = row["verdict"].get("reason", "incomplete bound sweep")
                raise OfflineError(f"{row['case_id']}: {reason}")
            for verdict in sweep:
                counts[str(verdict["row_bound"])][verdict["status"]] += 1
        return code, {"row_bounds": bounds, "counts_by_bound": counts, "results": ordered}
    return code, {
        "row_bound": options.rows, "counts": Counter(row["verdict"]["status"] for row in ordered),
        "results": ordered,
    }


def main(arguments):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path, help="directory with an imported native-pair corpus.json")
    parser.add_argument("--case", action="append", default=[], help="select an exact case ID, repeatable")
    parser.add_argument("--rule", help="exact rule name in the captured event")
    parser.add_argument("--stage", help="exact stage name")
    parser.add_argument("--changed-only", action="store_true", help="skip byte-identical pairs")
    bounds = parser.add_mutually_exclusive_group()
    bounds.add_argument("--rows", type=int, default=2)
    bounds.add_argument("--row-bounds", type=int, nargs="+", help="check several upper bounds per pair")
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=1, help="parallel groups of cases, default 1")
    parser.add_argument("--timeout-ms", type=int, default=10000, help="solver budget per case")
    parser.add_argument("--construction-timeout-ms", type=int, default=120000)
    parser.add_argument("--explain-proof", action="store_true",
                        help="include input identities, successful reductions and remaining solver obligations")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--explicit-rows", action="store_true")
    mode.add_argument("--search-scalar-witness", action="store_true")
    options = parser.parse_args(arguments)
    if (min(options.row_bounds or [options.rows]) < 0
            or min(options.workers, options.timeout_ms, options.construction_timeout_ms) < 1):
        parser.error("rows must be nonnegative and workers and timeouts must be positive")
    try:
        code, result = run(options)
    except (OfflineError, OSError, ValueError, TypeError, KeyError) as error:
        print(json.dumps({"status": "INVALID_ARGUMENT", "reason": str(error)}), file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True))
    return code
