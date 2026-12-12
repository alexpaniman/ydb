"""Replay disjoint rule corpora and measure logical coverage across all of them."""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path

from .cached_native import sweep_cache
from .corpus import OfflineError, atomic_json, load_corpus, read_json
from .rules import report
from .runner import run_corpus


def _run(job):
    root, output, solver, limits, cpu, shard, cache = job
    os.sched_setaffinity(0, {cpu})
    run_corpus(root, output, solver, limits=limits, verifier_root=Path(__file__).resolve().parents[1],
               search_scalar_witness=True, shard=shard, _sweep_cache=cache)


def _coverage(counts):
    n = sum(counts.values())
    return {"total": n, "counts": counts,
            "proof_percent": round(100 * counts["VERIFIED_BOUNDED"] / n, 3) if n else None}


def sweep(corpora, output, solver, limits, workers, minimum):
    """Keep the per-case guard and receipts of offline run, even with multiple CPUs."""
    cpus = sorted(os.sched_getaffinity(0))
    if not 1 <= workers <= len(cpus) or not 0 <= minimum <= 100:
        raise OfflineError("expected an available worker count and a proof percentage from 0 to 100")
    limits.validate()
    corpora = [p.resolve() for p in corpora]
    if not corpora or len({p.name for p in corpora}) != len(corpora):
        raise OfflineError("provide corpora with distinct directory names")
    plans, seen = {}, set()
    for root in corpora:
        cases = load_corpus(root)["cases"]
        info = read_json(root / "import.json")
        if info["imported"] != len(cases) or not cases:
            raise OfflineError("rule import and corpus sizes differ")
        for case in cases:
            if case["id"] in seen or case["scope"] != "native-pair" or not case["provenance"].get("event"):
                raise OfflineError("expected disjoint native rule cases")
            seen.add(case["id"])
        plans[root] = (min(workers, len(cases)), info)

    output.mkdir(parents=True)
    all_events, logical, changed = Counter(), Counter(), Counter()
    summaries = {}
    settings = None
    with sweep_cache(len(seen)) as cache, ProcessPoolExecutor(max_workers=workers) as pool:
        for root, (n, info) in plans.items():
            folder = output / root.name
            runs = [folder / f"part-{i:03d}" for i in range(n)]
            jobs = [(root, path, solver, limits, cpus[i], f"{i}/{n}", cache) for i, path in enumerate(runs)]
            list(pool.map(_run, jobs))
            summary = report(root, runs)
            if summary["not_run"] or (settings is not None and settings != summary["settings"]):
                raise OfflineError("missing cases or inconsistent run settings")
            settings = summary["settings"]
            atomic_json(folder / "report.json", summary)
            by_phase = summary["by_phase"].get("logical", {})
            changed_phase = summary["changed_by_phase"].get("logical", {})
            all_events.update(summary["counts"])
            logical.update(by_phase)
            changed.update(changed_phase)
            summaries[root.name] = {"queries": info["queries"], "capture_gaps": info["capture_gaps"],
                                    "counts": summary["counts"], "logical": _coverage(Counter(by_phase)),
                                    "changed_logical": _coverage(Counter(changed_phase))}

    def meets(counts):
        return bool(counts) and 100 * counts["VERIFIED_BOUNDED"] >= minimum * counts.total()

    result = {"settings": settings, "suites": summaries, "counts": all_events,
              "logical": _coverage(logical), "changed_logical": _coverage(changed),
              "minimum_proof_percent": minimum, "meets_coverage": meets(logical) and meets(changed),
              "capture_gaps": sum(len(s["capture_gaps"]) for s in summaries.values())}
    result["passed"] = (result["meets_coverage"] and not result["capture_gaps"]
                        and set(all_events) <= {"VERIFIED_BOUNDED", "UNSUPPORTED", "UNKNOWN"})
    atomic_json(output / "sweep.json", result)
    return result
