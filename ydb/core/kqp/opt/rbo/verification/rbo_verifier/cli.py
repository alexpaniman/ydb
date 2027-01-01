"""Command-line entry point kept separate from the verification kernel."""

from __future__ import annotations

import argparse
import json
import sys
from functools import partial
from pathlib import Path
from typing import Sequence

from . import driver
from .analysis import source_table_sets
from .bound_reports import implied_proof, sweep_witness
from .deadline import ConstructionTimeout, DeadlineUnavailable, construction_deadline
from .input_options import RESTRICTION_FIELDS, add_input_restrictions, requested_fields, resolve_input_bounds
from .ir import (
    NativeContextBoundary, NativeWindowProgram, ResultObservation, ScalarSubplan, Snapshot, SnapshotError, query_parameters,
)
from .methods import ReportMethod
from .native_pair import load_native_pair
from .reporting import reported_verdict
from .evidence import Origin
from .verify import SolverError, outcome_equality_metadata


def parser(*, native=False, native_endpoints=False, contracts=False, rewrites=False) -> argparse.ArgumentParser:
    help_text = None if native or native_endpoints else (
        "Use --explain [NAME] by itself to look up verdicts, methods, types, expressions or nodes offline."
    )
    result = argparse.ArgumentParser(description="Check bounded equivalence of two new-RBO snapshots", epilog=help_text)
    result.add_argument("before", type=Path, nargs="?")
    result.add_argument("after", type=Path, nargs="?")
    if rewrites:
        result.add_argument("--prefix", type=Path, help="check the last event in a native ordinal capture (attempt.json or directory)")
        result.add_argument("--previous", type=Path, help="capture at the immediately preceding ordinal, required after event one")
    if contracts:
        result.add_argument("--assume-total-udfs", type=Path, metavar="FILE",
                            help="accept conditional results assuming the listed UDFs are total deterministic functions")
    result.add_argument("--bundle", type=Path, help="strict v1 buffered result-bundle manifest (instead of two snapshots)")
    if native_endpoints:
        result.add_argument("--capture", type=Path, help="verify all buffered results from a native Final capture report")
    else:
        result.set_defaults(capture=None)
    bounds = result.add_mutually_exclusive_group()
    bounds.add_argument("--rows", type=int, default=2, help="symbolic row slots per table")
    add_input_restrictions(result)
    if native or native_endpoints:
        bounds.add_argument("--row-bounds", type=int, nargs="+", help="check several upper bounds on one capture or pair of native archives")
    else:
        result.set_defaults(row_bounds=None)
    if native and not native_endpoints:
        result.add_argument("--search-scalar-witness", action="store_true",
                            help="try a small scalar error witness and explain unresolved producer/consumer timing")
        result.add_argument("--via", action="append", type=Path, default=[], metavar="PLAN",
                            help="try a proof through these logical plans before general endpoint SMT (repeatable)")
    else:
        result.set_defaults(search_scalar_witness=False, via=[])
    result.add_argument("--timeout-ms", type=int, default=10_000)
    result.add_argument("--explain-proof", action="store_true",
                        help="include input identities, successful reductions and remaining solver obligations")
    result.add_argument("--explicit-rows", action="store_true",
                        help="cross-check a transformation pair or physical endpoints with the full row model at a small bound")
    result.add_argument(
        "--construction-timeout-ms", type=int,
        help="POSIX deadline for loading, model construction and --emit-smt rendering; expiry is UNKNOWN",
    )
    result.add_argument("--solver", type=Path, help="explicit Z3 executable")
    result.add_argument(
        "--diagnose-nonempty-output", action="store_true",
        help="separately check modeled successful nonempty output reachability; never changes the verdict",
    )
    result.add_argument(
        "--diagnostic-timeout-ms", type=int, default=10_000,
        help="separate total solver budget for optional reachability checks (default: 10000)",
    )
    result.add_argument(
        "--emit-smt",
        type=Path,
        help="write the exact canonical SMT-LIB obligation, not the solver portfolio transcript",
    )
    diagnostic = result.add_mutually_exclusive_group()
    diagnostic.add_argument(
        "--diagnostic-transformation-prefix",
        action="store_true",
        help="compare the logical initial snapshot with one transformation prefix",
    )
    diagnostic.add_argument(
        "--diagnostic-transformation-pair", action="store_true",
        help="diagnostically compare two captured logical or staged transformation boundaries",
    )
    result.add_argument(
        "--diagnostic-observation-snapshot", *(["--observation"] if native else []), type=Path,
        help="original logical initial snapshot defining pair bag/sequence observation (required with pair)",
    )
    return result


def main(arguments: Sequence[str] | None = None, **loaders) -> int:
    args = sys.argv[1:] if arguments is None else arguments
    if not loaders and args and args[0] == "--explain":
        from .reference import explain
        return explain(args[1:])
    return report(*run(args, **loaders))


def report(code, verdict):
    error = verdict.get("status") in {"INVALID_ARGUMENT", "UNSUPPORTED", "SOLVER_ERROR"}
    print(json.dumps(verdict, sort_keys=True), file=sys.stderr if error else sys.stdout)
    return code


def run(arguments: Sequence[str] | None = None, *, native_loader=None, native_capture_loader=None,
        native_observation_loader=None, native_context_prover=None, native_contract_loader=None,
        native_explicit_loader=None, native_rewrite_loader=None, native_function_example=None,
        native_scalar_timing=None) -> tuple[int, dict]:
    """Run one CLI request. Batch callers consume the same verdict before JSON rendering."""
    native_endpoints = native_capture_loader is not None
    options = parser(native=native_loader is not None, native_endpoints=native_endpoints,
                     contracts=native_contract_loader is not None, rewrites=native_rewrite_loader is not None).parse_args(arguments)
    verdict_metadata = {}
    if options.explicit_rows and native_explicit_loader is not None:
        native_loader = native_explicit_loader
    if native_rewrite_loader is not None:
        if options.previous is not None and options.prefix is None:
            return _error("INVALID_ARGUMENT", "--previous requires --prefix")
        if options.prefix is not None:
            if any((options.before, options.after, options.diagnostic_observation_snapshot, options.bundle)):
                return _error("INVALID_ARGUMENT", "--prefix supplies both snapshots and the observation")
            try:
                paths, expected, rewrite = native_rewrite_loader(options.prefix, options.previous)
            except (OSError, ValueError, TypeError, KeyError, IndexError, RecursionError) as error:
                return _error("INVALID_ARGUMENT", f"invalid rewrite capture: {error}")
            options.before, options.after = paths["before"], paths["after"]
            options.diagnostic_observation_snapshot = paths["observation"]
            native_loader = partial(native_loader, expected_hashes=expected)
            native_observation_loader = partial(native_observation_loader, expected_hashes=expected)
            verdict_metadata["rewrite"] = rewrite
    if native_contract_loader is not None and options.assume_total_udfs is not None:
        try:
            contracts, report = native_contract_loader(options.assume_total_udfs)
        except (OSError, ValueError) as error:
            return _error("INVALID_ARGUMENT", f"invalid UDF assumptions: {error}")
        native_loader = partial(native_loader, assumed_udfs=contracts)
        native_observation_loader = partial(native_observation_loader, assumed_udfs=contracts)
        verdict_metadata["assumed_total_udfs"] = report
    bundled = options.bundle is not None or options.capture is not None
    comparison_scope = (
        "OPTIMIZER_TRANSFORMATION_PAIR" if options.diagnostic_transformation_pair else
        "OPTIMIZER_TRANSFORMATION_PREFIX"
        if options.diagnostic_transformation_prefix
        else "BUFFERED_RESULT_BUNDLE" if bundled else None
    )
    if native_endpoints and (options.bundle is not None or options.diagnostic_transformation_pair
                             or options.diagnostic_transformation_prefix or options.diagnostic_observation_snapshot is not None):
        return _error("INVALID_ARGUMENT", "verify-endpoint requires two native endpoint archives or --capture")
    if options.diagnostic_transformation_pair != (options.diagnostic_observation_snapshot is not None):
        return _error("INVALID_ARGUMENT", "--diagnostic-transformation-pair requires --diagnostic-observation-snapshot, which is only valid with pair", comparison_scope)
    if options.explicit_rows:
        if options.diagnostic_transformation_prefix or options.via or options.search_scalar_witness:
            return _error("INVALID_ARGUMENT", "--explicit-rows requires a direct pair or endpoints without --via or --search-scalar-witness",
                          comparison_scope)
        verdict_metadata["explicit_rows"] = True
    if bundled:
        if options.before is not None or options.after is not None or options.diagnostic_transformation_prefix or options.diagnostic_transformation_pair:
            return _error("INVALID_ARGUMENT", "bundle input excludes positional snapshots and transformation diagnostic modes", comparison_scope)
    elif options.before is None or options.after is None:
        return _error("INVALID_ARGUMENT", "provide before and after snapshots, or --bundle", comparison_scope)
    if options.rows < 0:
        return _error(
            "INVALID_ARGUMENT", "--rows must not be negative", comparison_scope
        )
    if options.timeout_ms <= 0:
        return _error(
            "INVALID_ARGUMENT", "--timeout-ms must be positive", comparison_scope
        )
    if options.construction_timeout_ms is not None and options.construction_timeout_ms <= 0:
        return _error("INVALID_ARGUMENT", "--construction-timeout-ms must be positive", comparison_scope)
    if options.solver is None and options.emit_smt is None:
        return _error(
            "INVALID_ARGUMENT",
            "provide --solver, --emit-smt, or both",
            comparison_scope,
        )
    if options.diagnose_nonempty_output and (options.solver is None or options.diagnostic_timeout_ms <= 0):
        return _error(
            "INVALID_ARGUMENT", "--diagnose-nonempty-output requires --solver and a positive diagnostic timeout",
            comparison_scope,
        )

    if options.search_scalar_witness and not options.diagnostic_transformation_pair:
        return _error("INVALID_ARGUMENT", "--search-scalar-witness requires a native transformation pair", comparison_scope)
    if options.row_bounds is not None or options.search_scalar_witness or options.via:
        requested = options.row_bounds or [options.rows]
        if ((not native_endpoints and not options.diagnostic_transformation_pair)
                or min(requested) < 0 or options.solver is None
                or options.emit_smt is not None or options.diagnose_nonempty_output):
            return _error("INVALID_ARGUMENT", "a bound sweep, witness search or proof chain requires a native pair or capture, a solver, nonnegative bounds and verdict-only output", comparison_scope)
        # Pin the admitted snapshots for the whole sweep. A construction
        # timeout may interrupt a load; functools.cache only retains returns.
        from functools import cache, lru_cache
        capture_once = cache(native_capture_loader) if options.capture is not None else None
        # A long chain needs only the two neighboring plans in memory. Its
        # byte digests establish continuity even if an older entry is evicted.
        pair_cache = lru_cache(maxsize=3) if options.via else cache
        pair_once = pair_cache(native_loader) if options.capture is None else None
        observation_once = cache(native_observation_loader) if native_observation_loader is not None else None

        @cache
        def context_proof(before, after, hashes):
            return native_context_prover(before, after, dict(hashes))

        def context_once(before, after, digests):
            return context_proof(before, after, tuple(sorted(digests.items())))

        def direct(settings, check_link=None):
            chain = partial(_chain_proof, settings, load=pair_once, direct=check_link) if check_link else None
            return driver.check(settings, pair_once, capture_once, comparison_scope, observation_once,
                                context_once if native_context_prover is not None else None, chain, native_function_example)

        def check(settings):
            code, result = direct(settings, direct if settings.via else None)
            if (settings.via and result["status"] in {"UNKNOWN", "UNSUPPORTED"}
                    and "native_structure_sha256" in result and "chain_stopped" not in result):
                return _chain_proof(settings, result, pair_once, direct)
            return code, result

        results = {}
        proof = None
        codes = {}
        for bound in sorted(set(requested), reverse=True):
            # An audit must build the actual obligation at each requested bound.
            if proof is not None and not options.explicit_rows:
                results[bound] = implied_proof(proof, bound)
                continue
            settings = argparse.Namespace(**{**vars(options), "rows": bound})
            rc, verdict = check(settings)
            results[bound] = {**verdict, "row_bound": bound}
            codes[bound] = rc
            if verdict["status"] == "VERIFIED_BOUNDED":
                proof = verdict
        # A concrete mismatch on this capture is also a mismatch at any
        # larger maximum. Preserve the domain requested for the larger check.
        witness = _scalar_witness(options, results, pair_once, check) if options.search_scalar_witness else None
        for bound, verdict in sorted(results.items()):
            if not options.explicit_rows and verdict["status"] == "COUNTEREXAMPLE" and "witness" in verdict:
                # Preserve the actual witness size across a bound sweep.
                # Single checks already carry solver_row_bound. Their
                # witness_row_bound is reserved for a separate search.
                if options.row_bounds is not None and verdict.get("solver_row_bound") == 1:
                    verdict["witness_row_bound"] = 1
                witness = verdict
            elif witness is not None and (hit := sweep_witness(witness, verdict, requested_fields(options))) is not None:
                results[bound] = hit
                codes[bound] = 1
        if options.search_scalar_witness and native_scalar_timing is not None:
            _explain_scalar_timing(options, results, pair_once, native_scalar_timing, observation_once)
        if options.row_bounds is not None:
            return max(codes.values()), {
                "comparison_scope": comparison_scope,
                "results": [reported_verdict(results[n], verdict_metadata) for n in dict.fromkeys(requested)],
            }
        code, verdict = codes[options.rows], results[options.rows]
    else:
        code, verdict = driver.check(
            options, native_loader, native_capture_loader, comparison_scope,
            native_observation_loader, native_context_prover, native_function_example=native_function_example)
        if (native_loader is not None or options.capture is not None) and verdict["status"] in {"UNSUPPORTED", "SOLVER_ERROR"}:
            # As in a sweep, retain the requested bound even if loading or
            # solving failed before a bounded result could be constructed.
            verdict["row_bound"] = options.rows
    return code, reported_verdict(verdict, verdict_metadata)


def _chain_proof(options, original, load, direct):
    """Compose independent native pair proofs with the same input domain and observation."""
    hashes = original["native_structure_sha256"]
    paths = (options.before, *options.via, options.after)
    pinned = {options.before: hashes["before"], options.after: hashes["after"]}
    parameters, steps = {}, []
    domain = None
    matched_choices = False
    observation = "bag_and_sequence"
    local_fields = {"status", "proof_method", "proof_origin", "proof_evidence", "observation_kind", "observation_source",
                    "native_structure_sha256", "solver_row_bound", "runtime_warnings"}

    def stopped(index, status, reason):
        return 2, {**original, "chain_stopped": {"link": index, "status": status, "reason": reason}}

    for index, (first, last) in enumerate(zip(paths, paths[1:]), 1):
        try:
            with construction_deadline(options.construction_timeout_ms):
                # A parameter may disappear from an intermediate plan and
                # reappear with a conflicting declaration several links later.
                for path in ((first, last) if index == 1 else (last,)):
                    snapshot, digest = load(path)
                    if pinned.setdefault(path, digest) != digest:
                        return stopped(index, "UNKNOWN", "native plan bytes changed along the chain")
                    if isinstance(snapshot, (NativeContextBoundary, NativeWindowProgram)) or snapshot.stage_graph is not None:
                        return stopped(index, "UNSUPPORTED", "proof chains require decoded logical boundaries")
                    for name, declaration in query_parameters(snapshot).items():
                        if parameters.setdefault(name, declaration) != declaration:
                            return stopped(index, "UNSUPPORTED", f"inconsistent declaration for parameter {name!r}")
        except SnapshotError as error:
            return stopped(index, "UNSUPPORTED", str(error))
        except (ConstructionTimeout, DeadlineUnavailable) as error:
            return stopped(index, "UNKNOWN", str(error))
        settings = argparse.Namespace(**{**vars(options), "before": first, "after": last})
        _, link = direct(settings)
        if link["status"] != "VERIFIED_BOUNDED":
            # A counterexample on one edge can be cancelled by a later
            # rewrite. Only the direct comparison supplies endpoint witnesses.
            return stopped(index, link["status"], link.get("reason", "intermediate comparison did not prove"))
        digest = link["native_structure_sha256"]
        if digest != {"before": pinned[first], "after": pinned[last], "observation": hashes["observation"]}:
            return stopped(index, "UNKNOWN", "native plan bytes changed along the chain")
        common = {k: v for k, v in link.items() if k not in local_fields}
        # Independent-schedule agreement implies equal outcome languages.
        # If any link needs matching choices, only the latter composes.
        if "input_semantic_mode" in common:
            mode = common.pop("input_semantic_mode")
            if "semantic_mode" in common or common.pop("proof_obligation", None) != "outcome_language_equality":
                return stopped(index, "UNKNOWN", "inconsistent link proof obligation")
            common["semantic_mode"] = mode
            matched_choices = True
        if domain is None:
            domain = common
        if (common != domain or any(k in original and v != original[k] for k, v in common.items())
                or "semantic_mode" in original and original["semantic_mode"] != common.get("semantic_mode")
                or any(original.get(k) != common.get(k) for k in RESTRICTION_FIELDS)):
            return stopped(index, "UNKNOWN", "links use different proof domains")
        kind = link.get("observation_kind")
        if kind not in {"bag", "sequence", "bag_and_sequence"} or (
                kind != "bag_and_sequence" and observation not in {kind, "bag_and_sequence"}):
            return stopped(index, "UNKNOWN", "links use different result observations")
        if kind != "bag_and_sequence":
            observation = kind
        steps.append({"before": digest["before"], "after": digest["after"], "observation_kind": kind,
                      **{k: link[k] for k in ("proof_origin", "proof_evidence") if k in link},
                      "proof_method": link.get("proof_method", ReportMethod.SMT.code)})
    expected = original.get("observation_kind")
    if expected is not None and observation not in {expected, "bag_and_sequence"}:
        return stopped(len(steps), "UNKNOWN", "chain does not cover the original observation")
    if matched_choices:
        domain.update(outcome_equality_metadata(domain.pop("semantic_mode")))
    # A runtime warning describes the compared plans, never a proof premise.
    if "runtime_warnings" in original:
        domain["runtime_warnings"] = original["runtime_warnings"]
    return 0, {**domain, "status": "VERIFIED_BOUNDED", "proof_method": ReportMethod.CHAIN.code,
               "proof_origin": Origin.CHAIN.code,
               "observation_kind": observation, "native_structure_sha256": hashes, "proof_chain": steps}


def _explain_scalar_timing(options, results, load, explain, observation_loader=None):
    """Search once per direct pair, after all unconditional witness propagation."""
    pending = {n: r for n, r in results.items() if n >= 2 and r["status"] in {"UNKNOWN", "UNSUPPORTED"}
               and r.get("native_structure_sha256")}
    if not pending:
        return
    try:
        with construction_deadline(options.construction_timeout_ms):
            from .guard_probe import applicable
            if not applicable(load(options.before)[0], load(options.after)[0]):
                return
            # Use the same observation decoder and require all three
            # original hashes. A chain may have evicted the pair.
            before, after, anchor, digests = load_native_pair(
                options.before, options.after, options.diagnostic_observation_snapshot, load, observation_loader)
            eligible = {n: r for n, r in pending.items() if r["native_structure_sha256"] == digests}
            if not eligible or not isinstance(anchor, (Snapshot, ResultObservation)):
                return
            domain = resolve_input_bounds(options, before.tables, rows=max(eligible))
        # A guard input can need two distinct derivations of a self-join.
        # Use only its width as a search hint. A timing witness must pass
        # the separate comparison of both plans under both hypotheses.
        width = max((len(rows) for result in eligible.values()
                     for rows in result.get("guard_example", {}).get("witness", {}).values()), default=2)
        example, proof = explain(before, after, anchor, domain, tuple(eligible), options.solver,
                                 options.timeout_ms, options.construction_timeout_ms, candidate_rows=width)
    except (ValueError, SolverError, ConstructionTimeout, DeadlineUnavailable):
        return  # An optional diagnostic cannot erase the original reason.
    for size, verdict in eligible.items():
        if example is not None and size >= example["row_bound"]:
            verdict["scalar_timing_example"] = example
        if proof is not None and size <= proof["row_bound"]:
            # Only a larger proof implies another result in this sweep.
            verdict["scalar_timing_proof"] = implied_proof(proof, size)


def _scalar_witness(options, results, load, check):
    # Keep room for two rows in scalar producers and one row in the other
    # inputs, which can be needed to make the scalar result observable.
    # Only a decoded mismatch from the ordinary pair verifier can escape.
    direct = min((n for n, r in results.items() if r["status"] == "COUNTEREXAMPLE" and "witness" in r),
                 default=None)
    unresolved = [n for n, r in results.items() if r["status"] in {"UNKNOWN", "UNSUPPORTED"}
                  and not r.get("in_domain_proof_method")
                  and r.get("native_structure_sha256") and (direct is None or n < direct)
                  and (not options.table_rows or "table_row_bounds" in r)]
    if not unresolved:
        return None
    bound = max(unresolved)
    try:
        with construction_deadline(options.construction_timeout_ms):
            before, after = load(options.before)[0], load(options.after)[0]
            if any(isinstance(p, (NativeContextBoundary, NativeWindowProgram)) for p in (before, after)):
                return None
            sources = set()
            for snapshot in (before, after):
                roots = {s.root for s in snapshot.plan.subplans if isinstance(s, ScalarSubplan)}
                for group in source_table_sets(snapshot, roots):
                    sources.update(group)
            if not sources:
                return None
            declared = results[bound].get("table_row_bounds", {})
            base = {t.name: declared.get(t.name, bound) for t in before.tables if not t.derived_from}
            caps = {name: min(n, 2 if name in sources else 1) for name, n in base.items()}
    except (ConstructionTimeout, DeadlineUnavailable):
        return None
    if caps == base:
        return None
    settings = argparse.Namespace(**{**vars(options), "rows": max(caps.values()),
                                     "table_rows": [f"{name}={n}" for name, n in sorted(caps.items())]})
    _, hit = check(settings)
    if (hit["status"] == "COUNTEREXAMPLE" and "witness" in hit
            and hit.get("native_structure_sha256") == results[bound]["native_structure_sha256"]):
        hit["witness_table_row_bounds"] = hit.pop("table_row_bounds")
        return hit
    return None


def _error(status: str, reason: str, comparison_scope: str | None = None) -> tuple[int, dict]:
    return 2, driver.scoped({"status": status, "reason": reason}, comparison_scope)
