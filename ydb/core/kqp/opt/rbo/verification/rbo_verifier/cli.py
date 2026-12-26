"""Command-line entry point kept separate from the verification kernel."""

from __future__ import annotations

import argparse
import hashlib
import json
import signal
import sys
import threading
import time
from contextlib import contextmanager
from functools import partial
from pathlib import Path
from typing import Sequence

from .analysis import source_table_sets
from .ir import (
    Aggregate, Join, Limit, NativeContextBoundary, NativeWindowProgram, Project, ResultObservation, ScalarSubplan,
    Scan, Snapshot, SnapshotError, Sort, load_snapshot, parse_snapshot, query_parameters,
)
from .bounds import at_most_rows, bound_json, resolve_table_bounds, table_rows
from .admission import union_catalog
from .bundle import build_bundle_problem, load_bundle
from .diagnostics import NonemptyOutputObserver, diagnose_nonempty_outputs
from .errors import DecimalAccumulatorLimit, RowConstructionLimit
from .methods import Method, ReportMethod
from .stages import TASKS
from .verify import (
    ObservationSchemaMismatch,
    SchemaMismatch,
    SolverError,
    VerificationError,
    WindowBoundError,
    build_problem,
    build_transformation_pair_problem,
    build_transformation_prefix_problem,
    native_context_requirement,
    outcome_equality_metadata,
    solve,
)


class _ConstructionTimeout(Exception):
    pass


class _ConstructionDeadlineUnavailable(Exception):
    pass


@contextmanager
def _construction_deadline(timeout_ms: int | None):
    """Interrupt only construction, before any solver subprocess can exist."""
    if timeout_ms is None:
        yield
        return
    if not all(hasattr(signal, name) for name in ("SIGALRM", "ITIMER_REAL", "setitimer", "getitimer")):
        raise _ConstructionDeadlineUnavailable("construction deadline requires POSIX interval timers")
    if threading.current_thread() is not threading.main_thread():
        raise _ConstructionDeadlineUnavailable("construction deadline requires the main thread")
    if any(signal.getitimer(signal.ITIMER_REAL)):
        raise _ConstructionDeadlineUnavailable("construction deadline cannot replace an active interval timer")
    previous = signal.getsignal(signal.SIGALRM)

    def expired(signum, frame):
        raise _ConstructionTimeout(f"construction deadline exceeded ({timeout_ms} ms); no proof was attempted")

    signal.signal(signal.SIGALRM, expired)
    try:
        signal.setitimer(signal.ITIMER_REAL, timeout_ms / 1000)
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


def add_input_restrictions(result):
    result.add_argument("--table-rows", action="append", default=[], metavar="TABLE=N",
                        help="cap one base table by catalog identity or absolute path (repeatable)")
    result.add_argument("--integer-range", action="append", default=[], metavar="TABLE.COLUMN=MIN..MAX",
                        help="assume each present non-NULL integer in this column is in the inclusive range (repeatable)")
    result.add_argument("--max-key-rows", action="append", default=[], metavar="TABLE:COLUMN[,COLUMN...]=N",
                        help="cap rows per tuple of key values in a base table, grouping NULLs together (repeatable)")
    result.add_argument("--max-text-bytes", action="append", default=[], metavar="TABLE.COLUMN=BYTES",
                        help="assume each present non-NULL String or Utf8 value fits in this many bytes (repeatable)")
    result.add_argument("--max-decimal-abs-sum", action="append", default=[], metavar="TABLE.COLUMN=N",
                        help="require finite non-NULL Decimal inputs whose absolute scaled integers sum to at most N (repeatable)")
    result.add_argument("--determines", action="append", default=[], metavar="TABLE:KEY[,KEY...]=COLUMN",
                        help="assume matching non-NULL integer keys determine one nullable integer value (repeatable)")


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
                            help="assume listed UDF signatures are total deterministic functions of their arguments")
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
            return _check(settings, pair_once, capture_once, bundled, comparison_scope, observation_once,
                          context_once if native_context_prover is not None else None, check_link, native_function_example)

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
                implied = {**proof, "row_bound": bound, "implied_by_row_bound": proof["row_bound"]}
                if "table_row_bounds" in proof:
                    implied["table_row_bounds"] = {name: min(bound, cap) for name, cap in proof["table_row_bounds"].items()}
                results[bound] = implied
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
            elif (witness is not None and bound >= witness["row_bound"] and verdict["status"] in {"UNKNOWN", "UNSUPPORTED"}
                  and verdict.get("native_structure_sha256")
                  and verdict["native_structure_sha256"] == witness.get("native_structure_sha256")
                  and verdict.get("native_capture_sha256") == witness.get("native_capture_sha256")
                  and (not options.table_rows or "table_row_bounds" in verdict)
                  and all(not requested or (field in witness and verdict.get(field) == witness[field])
                          for requested, field in ((options.integer_range, "integer_ranges"),
                                                   (options.max_text_bytes, "max_text_bytes"),
                                                   (options.max_key_rows, "key_row_bounds"),
                                                   (options.max_decimal_abs_sum, "max_decimal_abs_sum"),
                                                   (options.determines, "functional_dependencies")))):
                results[bound] = {**witness, "row_bound": bound,
                                  "witness_row_bound": witness.get("witness_row_bound", witness["row_bound"])}
                if options.table_rows:
                    results[bound]["table_row_bounds"] = verdict["table_row_bounds"]
                codes[bound] = 1
        if options.search_scalar_witness and native_scalar_timing is not None:
            _explain_scalar_timing(options, results, pair_once, native_scalar_timing)
        if options.row_bounds is not None:
            return max(codes.values()), {
                "comparison_scope": comparison_scope,
                "results": [{**results[n], **verdict_metadata} for n in dict.fromkeys(requested)],
            }
        code, verdict = codes[options.rows], results[options.rows]
    else:
        code, verdict = _check(options, native_loader, native_capture_loader, bundled, comparison_scope,
                               native_observation_loader, native_context_prover, native_function_example=native_function_example)
        if native_loader is not None and verdict["status"] in {"UNSUPPORTED", "SOLVER_ERROR"}:
            # As in a sweep, retain the requested bound even if loading or
            # solving failed before a bounded result could be constructed.
            verdict["row_bound"] = options.rows
    return code, {**verdict, **verdict_metadata}


def _chain_proof(options, original, load, direct):
    """Compose independent native pair proofs with the same input domain and observation."""
    hashes = original["native_structure_sha256"]
    paths = (options.before, *options.via, options.after)
    pinned = {options.before: hashes["before"], options.after: hashes["after"]}
    parameters, steps = {}, []
    domain = None
    matched_choices = False
    observation = "bag_and_sequence"
    local_fields = {"status", "proof_method", "observation_kind", "observation_source",
                    "native_structure_sha256", "solver_row_bound", "runtime_warnings"}
    restrictions = {"table_row_bounds", "integer_ranges", "max_text_bytes", "key_row_bounds",
                    "max_decimal_abs_sum", "functional_dependencies"}

    def stopped(index, status, reason):
        return 2, {**original, "chain_stopped": {"link": index, "status": status, "reason": reason}}

    for index, (first, last) in enumerate(zip(paths, paths[1:]), 1):
        try:
            with _construction_deadline(options.construction_timeout_ms):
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
        except (_ConstructionTimeout, _ConstructionDeadlineUnavailable) as error:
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
                or any(original.get(k) != common.get(k) for k in restrictions)):
            return stopped(index, "UNKNOWN", "links use different proof domains")
        kind = link.get("observation_kind")
        if kind not in {"bag", "sequence", "bag_and_sequence"} or (
                kind != "bag_and_sequence" and observation not in {kind, "bag_and_sequence"}):
            return stopped(index, "UNKNOWN", "links use different result observations")
        if kind != "bag_and_sequence":
            observation = kind
        steps.append({"before": digest["before"], "after": digest["after"], "observation_kind": kind,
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
               "observation_kind": observation, "native_structure_sha256": hashes, "proof_chain": steps}


def _explain_scalar_timing(options, results, load, explain):
    """Search once per direct pair, after all unconditional witness propagation."""
    pending = {n: r for n, r in results.items() if n >= 2 and r["status"] in {"UNKNOWN", "UNSUPPORTED"}
               and r.get("native_structure_sha256")}
    if not pending:
        return
    try:
        with _construction_deadline(options.construction_timeout_ms):
            from .guard_probe import applicable
            if not applicable(load(options.before)[0], load(options.after)[0]):
                return
            # Reopen the full observation even if the primary proof used
            # only its sorted interface. A chain may have evicted the pair.
            before, after, anchor, digests = load_native_pair(
                options.before, options.after, options.diagnostic_observation_snapshot, load)
            eligible = {n: r for n, r in pending.items() if r["native_structure_sha256"] == digests}
            if not eligible or not isinstance(anchor, Snapshot):
                return
            domain = resolve_table_bounds(max(eligible), options.table_rows, before.tables, options.integer_range,
                                          options.determines, options.max_text_bytes, options.max_key_rows,
                                          options.max_decimal_abs_sum)
        example, proof = explain(before, after, anchor, domain, tuple(eligible), options.solver,
                                 options.timeout_ms, options.construction_timeout_ms)
    except (ValueError, SolverError, _ConstructionTimeout, _ConstructionDeadlineUnavailable):
        return  # An optional diagnostic cannot erase the original reason.
    if example is not None:
        for size, verdict in eligible.items():
            verdict["scalar_timing_example"] = example
            if proof is not None and size <= proof["row_bound"]:
                # Only a larger proof implies another result in this sweep.
                verdict["scalar_timing_proof"] = proof if size == proof["row_bound"] else {
                    **proof, **bound_json(at_most_rows(domain, size)), "implied_by_row_bound": proof["row_bound"]}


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
        with _construction_deadline(options.construction_timeout_ms):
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
    except (_ConstructionTimeout, _ConstructionDeadlineUnavailable):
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


def _pinned_window(path, native_loader, expected_digest):
    program, digest = native_loader(path, window_program=True)
    if digest != expected_digest:
        raise SnapshotError("native plan bytes changed while reading window pipeline")
    return program


def load_native_pair(before, after, observation, native_loader, observation_loader=None):
    """Keep the original byte identity even if a proof needs a second decoding."""
    snapshots = {}
    digests = {}
    for role, path in (("before", before), ("after", after), ("observation", observation)):
        if path is None:
            continue
        if path not in snapshots:
            loader = observation_loader if role == "observation" and observation_loader else native_loader
            snapshots[path] = loader(path)
        digests[role] = snapshots[path][1]
    # A whole-partition window can become a join that the ordinary decoder
    # already understands. Obtain the same proof representation on both sides
    # and pin any second reading to the bytes from the first.
    if isinstance(snapshots[before][0], NativeWindowProgram) != isinstance(snapshots[after][0], NativeWindowProgram):
        other = after if isinstance(snapshots[before][0], NativeWindowProgram) else before
        if not isinstance(snapshots[other][0], NativeContextBoundary):
            digest = snapshots[other][1]
            program = _pinned_window(other, native_loader, digest)
            if program is not None:
                snapshots[other] = program, digest
    definition = None
    if observation is not None:
        definition = snapshots[before if digests["before"] == digests["observation"] else observation][0]
    return snapshots[before][0], snapshots[after][0], definition, digests


def _partition_expansion(inputs):
    """A cheap dispatch check. The native reader validates both complete pipelines."""
    def window(plan):
        return any(isinstance(n, Project) and n.logical_window for n in plan.nodes)

    def lookup(plan):
        return any(isinstance(n, Aggregate) for n in plan.nodes) and any(isinstance(n, Join) for n in plan.nodes)

    a, b = inputs
    if not isinstance(a, Snapshot) or not isinstance(b, Snapshot):
        return False
    return (window(a.plan) and lookup(b.plan)) or (window(b.plan) and lookup(a.plan))


def _replay_windows(options, native_loader, digests, observation, bound, solver_ms):
    """Require a checked terminal observation and two digest-pinned native programs."""
    if getattr(options, "assume_total_udfs", None) is not None:
        return None
    # load_native_pair reuses an ordinary Snapshot for an identical anchor.
    # Its ordered interface can come from the same bytes in the window reader.
    anchor = next((role for role in ("before", "after") if digests[role] == digests.get("observation")), None)
    if not isinstance(observation, ResultObservation) and not (isinstance(observation, Snapshot) and anchor):
        return None
    left = _pinned_window(options.before, native_loader, digests["before"])
    if left is None:
        return None
    right = _pinned_window(options.after, native_loader, digests["after"])
    if right is None:
        return None
    if isinstance(observation, Snapshot):
        observation = (left if anchor == "before" else right).observation
    return build_transformation_pair_problem(left, right, bound, solver_ms, observation_snapshot=observation)


def _explicit_pair(inputs, options, native_loader, digests, observation, bound, solver_ms, failure):
    """Keep the original comparison. Only a witness can escape a reduced domain."""
    snapshots = []
    for role, snapshot in zip(("before", "after"), inputs, strict=True):
        if isinstance(snapshot, NativeWindowProgram):
            # A replay token has no row semantics. Reopen the exact bytes
            # used for this side, never a reconstructed window expression.
            try:
                snapshot, digest = native_loader(getattr(options, role), explicit_rows=True)
            except SnapshotError:
                raise failure from None
            if digest != digests[role]:
                raise SnapshotError("native plan bytes changed while reading window rows")
        if not isinstance(snapshot, Snapshot) or snapshot.stage_graph is not None:
            raise failure
        snapshots.append(snapshot)
    sample = bound
    if options.rows > 2 and any(table_rows(bound, t) > 2 for s in snapshots for t in s.tables):
        # A sweep checks this pair at two rows separately and lifts witnesses
        # after comparing the input digests and limits. A chain may check
        # different intermediate pairs at each bound.
        if not options.via and 2 in (options.row_bounds or ()):
            raise failure
        # Keep all value and per-table restrictions. TableRowBounds clips
        # explicit table caps when the default is reduced.
        sample = at_most_rows(bound, 2)
    try:
        problem = build_transformation_pair_problem(
            *snapshots, sample, solver_ms, observation_snapshot=observation, explicit_rows=True)
    except VerificationError:
        raise failure from None
    return problem, (sample, str(failure), None) if sample != bound else None


def _replay_scalar_products(options, native_loader, digests, inputs, observation, bound, solver_ms):
    """Retry a row allocation failure after global windows have become joins."""
    for snapshot in inputs:
        if not (any(isinstance(n, Join) and n.kind == "cross" for n in snapshot.plan.nodes)
                and any(isinstance(n, Aggregate) and not n.keys for n in snapshot.plan.nodes)):
            return None
    try:
        return _replay_windows(options, native_loader, digests, observation, bound, solver_ms)
    except WindowBoundError:
        raise
    except VerificationError:
        return None  # Keep the original row diagnostic when the proof does not apply.


def _optional_output_comparison(options, pair, observation, bound, started):
    """A secondary row verdict cannot replace the original schema failure."""
    from .output_contract import lift_optional_outputs

    remaining = options.construction_timeout_ms
    if remaining is not None:
        remaining -= int(1000 * (time.monotonic() - started))
        if remaining <= 0:
            return None
    columns = None
    try:
        with _construction_deadline(remaining):
            adapted = lift_optional_outputs(*pair, observation)
            if adapted is None:
                return None
            inputs, columns = adapted
            # The native archive hashes identify the original pair. Native
            # identity and context shortcuts cannot justify these new roots.
            problem = build_transformation_pair_problem(
                *inputs, bound, options.timeout_ms, observation_snapshot=observation)
        result = solve(problem, options.solver, bound, options.timeout_ms)
    except (ValueError, SolverError, _ConstructionTimeout, _ConstructionDeadlineUnavailable, MemoryError) as error:
        if columns is None:
            return None
        return {**bound_json(bound), "task_bound": TASKS, "status": "UNKNOWN",
                "lifted_columns": columns, "reason": str(error) or type(error).__name__}

    details = {**result.to_json(), "lifted_columns": columns}
    if problem.observation_kind is not None:
        details["observation_kind"] = problem.observation_kind
    if result.status == "VERIFIED_BOUNDED":
        details["proof_method"] = problem.proof_method or ReportMethod.SMT.code
    if problem.solver_row_bound is not None:
        details["solver_row_bound"] = problem.solver_row_bound
    return details


def _explain_reductions(report, inputs, observation, bound):
    """Keep projections, one-way proofs and schedule assumptions separate from the verdict."""
    from .bundle import explain_logical_reductions

    if report.get("status") != "UNKNOWN":
        return
    try:
        explain_logical_reductions(report, *inputs, observation, bound)
    except (ValueError, RecursionError, _ConstructionTimeout, MemoryError):
        return


def _pair_limit_diagnostic(error, inputs, observation, bound, timeout_ms, solver, boundaries):
    """Use the same fallback whether or not a small example was attempted."""
    from . import average_limits, decimal_probe
    from .bundle import concat_limit_diagnostic, concat_limits
    from .ir import BINARY64_SEMANTIC_MODE
    from .restricted_proof import prove_restricted_pair, restricted_report

    if not isinstance(error.__cause__, (RowConstructionLimit, DecimalAccumulatorLimit)):
        return None
    report = concat_limit_diagnostic(*inputs, observation, bound)
    if report is not None:
        try:
            candidate = concat_limits(report["conditional_proof"]["before_concat_inputs"], bound)
            if candidate is not None:
                proof = prove_restricted_pair(*inputs, observation, candidate, timeout_ms, solver, boundaries=boundaries)
                if proof is not None:
                    report["restricted_proofs"] = {"max_text_bytes": proof}
        except (ValueError, SolverError, _ConstructionTimeout, MemoryError):
            pass  # The conditional proof is independent of this optional restriction.
    else:
        try:
            report = decimal_probe.explain(*inputs, observation, bound, timeout_ms, solver, boundaries=boundaries)
            # A mixed Decimal and integral AVG can have an easy two-row
            # proof. Keep it, but also try caps at the requested bound.
            smaller_only = report is not None and report["restricted_proofs"].keys() == {"uniform_rows"}
            if (report is None or smaller_only) and all(
                    s.stage_graph is None and s.semantic_mode == BINARY64_SEMANTIC_MODE for s in inputs):
                proofs = average_limits.restricted_proof(*inputs, observation, bound, timeout_ms, solver, boundaries)
                if not proofs and report is None and not boundaries:
                    proofs = average_limits.double_group_proof(*inputs, observation, bound, timeout_ms, solver)
                if proofs:
                    if smaller_only:
                        proofs.update(report["restricted_proofs"])
                    reason = "comparison with rounded aggregates proved only under additional input restrictions"
                    report = restricted_report(bound, reason, proofs)
        except ValueError:
            pass  # Keep any successful Decimal proof or the construction failure.
    if report is not None:
        report["construction_limit"] = str(error)
        if not boundaries and "restricted_proofs" in report and "conditional_proof" not in report:
            _explain_reductions(report, inputs, observation, bound)
    return report


def _lookup_witness(problem, solver, sample, bound, timeout_ms):
    """Lift only a concrete difference on all original result slots."""
    try:
        result = solve(problem, solver, sample, timeout_ms)
    except VerificationError:
        return None
    if result.status != "COUNTEREXAMPLE" or result.witness is None:
        return None
    verdict = result.to_json()
    verdict.pop("table_row_bounds", None)
    verdict.update(bound_json(bound), witness_row_bound=sample.default)
    verdict["witness_table_row_bounds"] = {name: sample.caps.get(name, sample.default) for name in result.witness}
    return verdict


def _runtime_warnings(pairs):
    """Report execution hazards beyond the captured plans without changing the theorem."""
    def zero_limit(snapshot):
        if not isinstance(snapshot, Snapshot):
            return False
        for node in snapshot.plan.nodes:
            if isinstance(node, Limit):
                count = node.count
            elif isinstance(node, Sort):
                count = node.limit
            elif isinstance(node, Scan):
                count = node.pushed_limit
            else:
                continue
            if count is not None and count.kind == "literal" and count.value == 0:
                return True
        return False

    for ordinal, pair in enumerate(pairs):
        sides = [side for side, plan in zip(("before", "after"), pair) if zero_limit(plan)]
        if sides:
            yield {
                "code": "LIMIT_ZERO_ITERATOR", "result_ordinal": ordinal, "sides": sides,
                "reason": "LIMIT 0 can trigger a MiniKQL WideFetch or NarrowMap failure after plan capture. "
                          "The verdict covers only the captured plan semantics.",
            }


def _capture_identity(pairs, hashes):
    """Only the loader identifies the archives. It cannot supply any part of the verdict."""
    if not isinstance(hashes, dict) or hashes.keys() != {"native_capture_sha256", "native_structure_sha256"}:
        raise SnapshotError("a native capture must provide only the capture and result archive hashes")
    capture = hashes["native_capture_sha256"]
    slots = hashes["native_structure_sha256"]
    if not isinstance(capture, str) or not capture or not isinstance(slots, list) or not (
        isinstance(pairs, (tuple, list)) and pairs and len(pairs) == len(slots)
    ):
        raise SnapshotError("a native capture needs hashes for every result pair")
    for pair, slot in zip(pairs, slots, strict=True):
        if (not isinstance(pair, (tuple, list)) or len(pair) != 2 or not isinstance(slot, dict)
                or slot.keys() != {"before", "after"} or not all(isinstance(d, str) and d for d in slot.values())):
            raise SnapshotError("a native capture needs two archive hashes per result pair")
    return {"native_capture_sha256": capture, "native_structure_sha256": [dict(slot) for slot in slots]}


def _check(options, native_loader, native_capture_loader, bundled, comparison_scope, native_observation_loader=None,
           native_context_prover=None, check_link=None, native_function_example=None):
    observer = NonemptyOutputObserver() if options.diagnose_nonempty_output else None
    observation_options = {} if observer is None else {"boundary_observer": observer}
    bound = options.rows
    restricted = (options.table_rows or options.integer_range or options.determines or options.max_text_bytes
                  or options.max_key_rows or options.max_decimal_abs_sum)
    observation_metadata: dict[str, object] = {}
    native = native_loader is not None or native_capture_loader is not None
    pair_diagnostics = False
    solver_ms = options.timeout_ms
    started = time.monotonic()
    try:
        with _construction_deadline(options.construction_timeout_ms):
            if options.capture is not None:
                pairs, hashes = native_capture_loader(options.capture)
                observation_metadata.update(_capture_identity(pairs, hashes))
            elif native_loader is not None:
                before, after, definition, digests = load_native_pair(
                    options.before, options.after, options.diagnostic_observation_snapshot, native_loader, native_observation_loader)
                if definition is not None:
                    if isinstance(definition, NativeContextBoundary):
                        raise VerificationError("a context-only boundary cannot establish the original observation")
                    if isinstance(definition, NativeWindowProgram):
                        definition = definition.observation
                    if isinstance(definition, ResultObservation):
                        observation_metadata["observation_source"] = "native_terminal_sort"
                    observation_options["observation_snapshot"] = definition
                    if native_context_prover is not None:
                        observation_options["native_context_prover"] = lambda: native_context_prover(
                            options.before, options.after, digests)
                observation_metadata["native_structure_sha256"] = digests
            elif options.diagnostic_observation_snapshot is not None:
                try:
                    source = options.diagnostic_observation_snapshot.read_bytes()
                    observation_metadata["observation_snapshot_sha256"] = hashlib.sha256(source).hexdigest()
                    observation_options["observation_snapshot"] = parse_snapshot(json.loads(source.decode("utf-8")))
                except (OSError, UnicodeError, ValueError, RecursionError) as error:
                    raise SnapshotError(f"cannot load observation snapshot: {error}") from error
            boundaries = ()
            if bundled:
                if options.bundle is not None:
                    pairs = load_bundle(options.bundle)
            else:
                if native_loader is None:
                    before, after = load_snapshot(options.before), load_snapshot(options.after)
                boundaries = tuple(plan for plan in (before, after) if isinstance(plan, NativeContextBoundary))
                if boundaries:
                    if not options.diagnostic_transformation_pair:
                        raise VerificationError("a context-only boundary requires a native transformation pair")
                    before = before.snapshot if isinstance(before, NativeContextBoundary) else before
                    after = after.snapshot if isinstance(after, NativeContextBoundary) else after
                pairs = ((before, after),)
            if native and (warnings := list(_runtime_warnings(pairs))):
                observation_metadata["runtime_warnings"] = warnings
            if restricted:
                try:
                    bound = resolve_table_bounds(bound, options.table_rows, union_catalog(pairs),
                                                 options.integer_range, options.determines, options.max_text_bytes,
                                                 options.max_key_rows, options.max_decimal_abs_sum)
                except ValueError as error:
                    return 2, _scoped({"status": "INVALID_ARGUMENT", "reason": str(error)}, comparison_scope)
                observation_metadata.update(bound_json(bound))
            for boundary in boundaries:
                reason = native_context_requirement(boundary, bound)
                if reason is not None:
                    observation_options["required_native_context"] = reason
                    observation_options["native_boundaries"] = boundaries
                    break
            if bundled and (options.capture is None or len(pairs) != 1):
                builder, inputs = build_bundle_problem, (pairs,)
            else:
                builder = (build_transformation_pair_problem if options.diagnostic_transformation_pair
                           else build_transformation_prefix_problem if options.diagnostic_transformation_prefix else build_problem)
                inputs = pairs[0]
            if options.explicit_rows:
                # With no certificates a bundle already evaluates every
                # result on the full shared database.
                if builder is not build_bundle_problem:
                    observation_options["explicit_rows"] = True
            elif builder in (build_problem, build_bundle_problem) and observer is None and options.emit_smt is None:
                observation_options["use_physical_congruence"] = True
            lookup_probe = None
            if native and observation_options.get("use_physical_congruence") and solver_ms >= 1000:
                from .physical_scalar import lookup_source_bound
                sample = lookup_source_bound(pairs, bound)
                if sample is not None:
                    try:
                        # Evaluate even the other slots explicitly. Their errors
                        # could mask a mismatch at the checked join.
                        lookup_probe = builder(*inputs, sample, solver_ms // 3)
                    except VerificationError:
                        pass  # Try the original problem and its full diagnostics.
        construction_ms = options.construction_timeout_ms
        if construction_ms is not None:
            construction_ms = max(1, construction_ms - int(1000 * (time.monotonic() - started)))
        if lookup_probe is not None:
            probe_start = time.monotonic()
            hit = _lookup_witness(lookup_probe, options.solver, sample, bound, solver_ms // 3)
            if hit is not None:
                return 1, _scoped(hit, comparison_scope, observation_metadata)
            solver_ms = max(1, solver_ms - int(1000 * (time.monotonic() - probe_start)))
            del lookup_probe
        with _construction_deadline(construction_ms):
            explain_pair = (options.diagnostic_transformation_pair and not options.explicit_rows
                            and not any(isinstance(p, NativeWindowProgram) for p in inputs)
                            and "observation_snapshot" in observation_options and observer is None
                            and options.emit_smt is None and options.solver is not None)
            pair_diagnostics = explain_pair and "required_native_context" not in observation_options
            problem = probe = window_error = endpoint_report = None
            witness_sample = None
            if (options.diagnostic_transformation_pair and native_loader is not None
                    and not options.explicit_rows and not boundaries and observer is None
                    and options.emit_smt is None and options.solver is not None
                    and all(isinstance(s, NativeWindowProgram) and not s.assigned_count_join for s in inputs)):
                try:
                    problem = builder(*inputs, bound, solver_ms, **observation_options)
                except WindowBoundError:
                    raise  # A bound diagnostic can recheck the complete programs.
                except VerificationError as mismatch:
                    problem, witness_sample = _explicit_pair(
                        inputs, options, native_loader, digests, observation_options["observation_snapshot"],
                        bound, solver_ms, mismatch)
            if (explain_pair and not pair_diagnostics and options.rows >= 2 and solver_ms >= 1000
                    and boundaries and all(b.only_scalar_guards for b in boundaries)):
                # Preserve an exact native proof first. The fallback can
                # only explain an exclusion, never certify the join.
                from . import guard_probe
                problem = builder(*inputs, bound, solver_ms, structural_only=True, **observation_options)
                if problem is None:
                    search = guard_probe
                    try:
                        probe = search.prepare_assigned_join(
                            *inputs, observation_options["observation_snapshot"], bound, solver_ms, boundaries)
                    except ValueError:
                        pass  # Fall through to the original native requirement.
            if pair_diagnostics and native_loader is not None and not boundaries and _partition_expansion(inputs):
                # Both plans may have row semantics as well as a native proof.
                # Preserve the latter's per-partition bounds. A rejected proof
                # must still allow explicit comparison of a changed kernel.
                try:
                    problem = _replay_windows(options, native_loader, digests, observation_options["observation_snapshot"],
                                              bound, solver_ms)
                except VerificationError as error:
                    window_error = error
            if (native and builder is build_problem and observation_options.get("use_physical_congruence")
                    and options.rows >= 2 and solver_ms >= 1000 and options.solver is not None):
                from . import average_probe
                if average_probe.endpoint_candidate(*inputs, bound):
                    problem = builder(*inputs, bound, solver_ms, structural_only=True, **observation_options)
                    if problem is None:
                        search = average_probe
                        try:
                            probe, endpoint_report = search.prepare_endpoint(*inputs, bound, solver_ms)
                        except ValueError:
                            pass  # The complete endpoint evaluator can still run.
            try_example = problem is None and pair_diagnostics and options.rows >= 2 and solver_ms >= 1000
            if try_example:
                from . import average_probe, guard_probe
                search = (guard_probe if options.rows > 2 and guard_probe.applicable(*inputs)
                          else average_probe if average_probe.applicable(*inputs, bound) else None)
                if search is not None:
                    problem = builder(*inputs, bound, solver_ms, structural_only=True, **observation_options)
                    if problem is None:
                        # A small input can already defeat a premise of the
                        # full row model.
                        try:
                            probe = search.prepare(*inputs, observation_options["observation_snapshot"], bound, solver_ms)
                        except ValueError:
                            pass  # The general encoder handles unsupported prefixes.
            if problem is None and probe is None:
                try:
                    problem = builder(*inputs, bound, solver_ms, **observation_options)
                except VerificationError as error:
                    if not isinstance(error.__cause__, (RowConstructionLimit, DecimalAccumulatorLimit)):
                        raise
                    if native and observation_options.get("use_physical_congruence"):
                        from . import endpoint_probe
                        try:
                            report = endpoint_probe.explain(pairs, bound)
                        except ValueError:
                            report = None  # Retain the original construction failure.
                        if report is not None:
                            report["construction_limit"] = str(error)
                        # Even when a conditional proof exists, a smaller
                        # complete comparison can refute the original claim.
                        # Retain the diagnostic if the search is inconclusive.
                        from .physical_scalar import witness_bound
                        sample = witness_bound(pairs, bound)
                        if sample is not None and options.solver is not None:
                            try:
                                problem = builder(*inputs, sample, solver_ms, **observation_options)
                                witness_sample = sample, str(error), report
                            except ValueError:
                                pass  # Preserve the original construction limit.
                        if problem is None and report is not None:
                            return 2, _scoped(report, comparison_scope, observation_metadata)
                    if problem is None and not pair_diagnostics:
                        raise
                    if isinstance(window_error, WindowBoundError):
                        raise window_error
                    if problem is None and native_loader is not None and not boundaries:
                        problem = _replay_scalar_products(options, native_loader, digests, inputs,
                                                          observation_options["observation_snapshot"], bound, solver_ms)
                    if problem is None and window_error is None:
                        report = _pair_limit_diagnostic(error, inputs, observation_options["observation_snapshot"],
                                                        bound, solver_ms, options.solver, boundaries)
                        if report is not None:
                            return 2, _scoped(report, comparison_scope, observation_metadata)
                    if problem is None:
                        # The requested domain exceeded the explicit row budget.
                        # A concrete smaller input can still refute equivalence.
                        if (native_loader is None or boundaries or options.rows <= 2
                                or not isinstance(error.__cause__, RowConstructionLimit)
                                or any(s.stage_graph is not None for s in inputs)):
                            raise window_error or error
                        problem, witness_sample = _explicit_pair(
                            inputs, options, native_loader, digests, observation_options["observation_snapshot"],
                            bound, solver_ms, window_error or error)
            if try_example and options.rows == 2 and probe is None:
                # The small model is also the full model. Reuse it if the
                # diagnostic has no example and the normal solver must run.
                search = guard_probe
                probe = guard_probe.at_bound(problem, bound)
            formula = problem.formula() if options.emit_smt is not None else None
        if probe is not None:
            # Keep subprocesses outside the construction alarm. Charge a
            # failed probe to the existing budgets before resuming the pair.
            remaining = options.construction_timeout_ms
            if remaining is not None:
                remaining = max(1, remaining - int(1000 * (time.monotonic() - started)))
        # Try the supplied links before either solver query. A failed link
        # need not distinguish the endpoints, so keep the direct problem.
        chain_failure = None
        if check_link is not None and (probe is not None or problem.method is None):
            mode = before.semantic_mode if probe is not None else problem.semantic_mode
            kind = probe.observation if probe is not None else problem.observation_kind
            domain = _scoped({**bound_json(bound), "task_bound": TASKS, "semantic_mode": mode},
                             comparison_scope, observation_metadata)
            if kind is not None:
                domain["observation_kind"] = kind
            code, chain = _chain_proof(options, domain, native_loader, check_link)
            if code == 0:
                return code, chain
            chain_failure = chain["chain_stopped"]
        if probe is not None:
            probe_start = time.monotonic()
            try:
                # Reserve two thirds for the general solver if the sample
                # fails. A longer requested budget must also help this
                # search when the full bound exceeds the row model.
                example = search.check(probe, options.solver, bound, solver_ms // 3)
            except VerificationError:
                example = None  # An unrepresentable model cannot serve as evidence.
            if example is not None:
                if endpoint_report is not None:
                    # Different reductions of an Initial group refute a
                    # stability premise, never equivalence of the two plans.
                    endpoint_report["rounding_example"] = example["rounding_example"]
                    return 2, _scoped(endpoint_report, comparison_scope, observation_metadata)
                if {"guard_example", "rounding_example", "compact_rounding_example"}.intersection(example):
                    # Preserve the unconditional exclusion even when an optional
                    # structural recheck runs out of construction time.
                    try:
                        with _construction_deadline(remaining):
                            args = (*inputs, observation_options["observation_snapshot"], bound,
                                    solver_ms, options.solver, boundaries)
                            if "compact_rounding_example" in example:
                                # The compact probe already proved its row and group caps.
                                proofs = None
                            elif "guard_example" in example:
                                proof = guard_probe.restricted_proof(*args)
                                proofs = {"scalar_lookups": proof} if proof is not None else None
                            else:
                                from . import average_limits
                                proofs = average_limits.restricted_proof(*args)
                            if proofs:
                                example["restricted_proofs"] = proofs
                            if pair_diagnostics and not boundaries and "guard_example" not in example:
                                _explain_reductions(example, inputs, observation_options["observation_snapshot"], bound)
                    except (ValueError, SolverError, _ConstructionTimeout, MemoryError):
                        pass
                if chain_failure is not None:
                    example["chain_stopped"] = chain_failure
                return 2, _scoped(example, comparison_scope, observation_metadata)
            probe = None
            solver_ms = max(1, solver_ms - int(1000 * (time.monotonic() - probe_start)))
            if problem is None:
                with _construction_deadline(remaining):
                    try:
                        problem = builder(*inputs, bound, solver_ms, **observation_options)
                    except VerificationError as error:
                        if pair_diagnostics:
                            report = _pair_limit_diagnostic(error, inputs, observation_options["observation_snapshot"],
                                                            bound, solver_ms, options.solver, boundaries)
                            if report is not None:
                                return 2, _scoped(report, comparison_scope, observation_metadata)
                        raise
        if witness_sample is not None:
            # Never lift an UNSAT, exclusion or failed model extraction.
            # The witness must distinguish the complete original plans.
            sample, limit, report = witness_sample
            result = solve(problem, options.solver, sample, solver_ms)
            if result.status != "COUNTEREXAMPLE" or result.witness is None:
                if report is not None:
                    return 2, _scoped(report, comparison_scope, observation_metadata)
                raise VerificationError(limit)
            verdict = {**result.to_json(), **bound_json(bound), "witness_row_bound": bound_json(sample)["row_bound"]}
            if options.diagnostic_transformation_pair and problem.observation_kind is not None:
                verdict["observation_kind"] = problem.observation_kind
            return 1, _scoped(verdict, comparison_scope, observation_metadata)
        if problem.observation_kind is not None:
            observation_metadata["observation_kind"] = problem.observation_kind
        if problem.proof_method is not None:
            observation_metadata["proof_method"] = problem.proof_method
        if problem.solver_row_bound is not None:
            observation_metadata["solver_row_bound"] = problem.solver_row_bound
        if options.emit_smt is not None:
            options.emit_smt.write_text(formula, encoding="utf-8")
        if options.solver is None:
            verdict = _scoped(
                {
                    "status": "FORMULA_EMITTED",
                    "row_bound": options.rows,
                    "task_bound": TASKS,
                    **problem.formula_metadata(),
                },
                comparison_scope, observation_metadata,
            )
            return 0, verdict
        result = solve(problem, options.solver, bound, solver_ms)
        if (result.status == "UNKNOWN" and problem.model.abstract_udf and not problem.soundness_exclusions
                and (problem.method is Method.SINGLE_ROW_BAG
                     or (options.rows == 1 and pair_diagnostics and problem.method is None))):
            from .row_lifting import function_condition
            condition = problem.equivalence_condition or function_condition(*inputs)
            if condition is not None:
                observation_metadata["equivalence_condition"] = condition
                if native_function_example is not None:
                    example = native_function_example(inputs[0], condition, bound)
                    if example is not None:
                        observation_metadata["conditional_counterexample"] = example
        if result.status == "UNKNOWN" and problem.method is Method.GUARDED:
            observation_metadata.pop("proof_method", None)
        if result.status == "UNKNOWN" and chain_failure is not None:
            observation_metadata["chain_stopped"] = chain_failure
        if ((native_loader is not None or options.explicit_rows)
                and result.status == "VERIFIED_BOUNDED" and problem.method is None):
            # Structural certificates and reduced obligations name their method
            # at construction. The general path proves the bounded mismatch UNSAT.
            observation_metadata["proof_method"] = ReportMethod.SMT.code
    except (_ConstructionTimeout, MemoryError) as error:
        if isinstance(error, MemoryError):
            # Release the failed renderer's frames and the accumulated DAG
            # before allocating the verdict under the same process limit.
            error.__traceback__ = None
            problem = formula = None
            observation_metadata.pop("proof_method", None)
            observation_metadata.pop("solver_row_bound", None)
            failure = {"phase": "memory", "reason": "verifier ran out of memory"}
        else:
            failure = {"phase": "construction", "reason": str(error),
                       "construction_timeout_ms": options.construction_timeout_ms}
        verdict = _scoped({
            "status": "UNKNOWN", **failure,
            "row_bound": options.rows, "task_bound": TASKS,
            **({"requested_table_rows": options.table_rows} if options.table_rows and "table_row_bounds" not in observation_metadata else {}),
            **({"requested_integer_ranges": options.integer_range} if options.integer_range and "integer_ranges" not in observation_metadata else {}),
            **({"requested_key_row_bounds": options.max_key_rows}
               if options.max_key_rows and "key_row_bounds" not in observation_metadata else {}),
            **({"requested_max_decimal_abs_sum": options.max_decimal_abs_sum}
               if options.max_decimal_abs_sum and "max_decimal_abs_sum" not in observation_metadata else {}),
            **({"requested_max_text_bytes": options.max_text_bytes}
               if options.max_text_bytes and "max_text_bytes" not in observation_metadata else {}),
            **({"requested_functional_dependencies": options.determines}
               if options.determines and "functional_dependencies" not in observation_metadata else {}),
        }, comparison_scope, observation_metadata)
        return 2, verdict
    except _ConstructionDeadlineUnavailable as error:
        return 2, _scoped({"status": "INVALID_ARGUMENT", "reason": str(error)}, comparison_scope)
    except (SchemaMismatch, ObservationSchemaMismatch) as error:
        if isinstance(error, SchemaMismatch):
            code = 1
            verdict = {"status": "SCHEMA_MISMATCH", "row_bound": options.rows, "task_bound": TASKS}
        else:
            code, verdict = 2, {"status": "UNSUPPORTED"}
        verdict["reason"] = str(error)
        if pair_diagnostics:
            details = _optional_output_comparison(
                options, inputs, observation_options["observation_snapshot"], bound, started)
            if details is not None:
                verdict["after_optional_lift"] = details
        return code, _scoped(verdict, comparison_scope, observation_metadata)
    except (SnapshotError, VerificationError) as error:
        if (isinstance(error, WindowBoundError) and options.solver is not None
                and options.emit_smt is None and not options.explicit_rows):
            from .window_proof import explain_limit
            remaining = options.construction_timeout_ms
            if remaining is not None:
                remaining = max(1, remaining - int(1000 * (time.monotonic() - started)))
            try:
                with _construction_deadline(remaining):
                    report = explain_limit(error.before, error.after, bound, str(error), solver_ms, options.solver)
                if report is not None:
                    return 2, _scoped(report, comparison_scope, observation_metadata)
            except (ValueError, SolverError, _ConstructionTimeout, MemoryError):
                pass  # A second mismatch or an interrupted recheck cannot support a restriction.
        return 2, _scoped({"status": "UNSUPPORTED", "reason": str(error)}, comparison_scope,
                          observation_metadata if restricted or "native_structure_sha256" in observation_metadata else None)
    except SolverError as error:
        return 2, _scoped({"status": "SOLVER_ERROR", "reason": str(error)}, comparison_scope, observation_metadata if restricted else None)

    verdict = _scoped(result.to_json(), comparison_scope, observation_metadata)
    lookup_diagnostic = (native and observation_options.get("use_physical_congruence")
                         and any(g.side == "after" for b in problem.soundness_exclusions if (g := b.scalar_guard)))
    if result.status == "UNKNOWN" and (lookup_diagnostic or (pair_diagnostics and not boundaries)):
        # Structural reasoning can still prove a restricted input domain
        # or a joint subset of fields after an inconclusive row check.
        remaining = options.construction_timeout_ms
        if remaining is not None:
            remaining = max(1, remaining - int(1000 * (time.monotonic() - started)))
        try:
            with _construction_deadline(remaining):
                if lookup_diagnostic:
                    from . import endpoint_probe
                    if proof := endpoint_probe.restricted_lookup_proof(pairs, bound):
                        verdict["restricted_proofs"] = {"scalar_lookups": proof}
                else:
                    observation = observation_options["observation_snapshot"]
                    _explain_reductions(verdict, inputs, observation, bound)
                    from . import guard_probe, logical_scalar
                    if (guard_probe.applicable(*inputs) and any(logical_scalar.returned_page(s) for s in inputs)
                            and any(site.scalar_guard for site in problem.soundness_exclusions)):
                        proof = guard_probe.restricted_proof(*inputs, observation, bound, solver_ms,
                                                             options.solver, boundaries)
                        if proof is not None:
                            verdict.setdefault("restricted_proofs", {})["scalar_lookups"] = proof
                    if problem.can_check_disjointness:
                        from .average_limits import double_group_proof
                        proofs = double_group_proof(*inputs, observation, bound, solver_ms, options.solver)
                        if proofs:
                            verdict["restricted_proofs"] = proofs
        except (ValueError, SolverError, _ConstructionDeadlineUnavailable, _ConstructionTimeout, MemoryError):
            pass  # Optional restrictions cannot replace the original solver verdict.
    if observer is not None:
        try:
            verdict["nonempty_output_diagnostic"] = diagnose_nonempty_outputs(
                problem, observer, options.solver, bound, options.diagnostic_timeout_ms,
            )
        except Exception as error:
            # Diagnostics are optional: even an unexpected diagnostic failure
            # must leave the completed equivalence verdict and exit code intact.
            verdict["nonempty_output_diagnostic"] = {"status": "ERROR", "reason": str(error)}
    code = {
        "VERIFIED_BOUNDED": 0,
        "COUNTEREXAMPLE": 1,
        "UNKNOWN": 2,
    }[result.status]
    return code, verdict


def _error(status: str, reason: str, comparison_scope: str | None = None) -> tuple[int, dict]:
    return 2, _scoped({"status": status, "reason": reason}, comparison_scope)


def _scoped(
    verdict: dict[str, object], comparison_scope: str | None,
    observation_metadata: dict[str, object] | None = None,
) -> dict[str, object]:
    if observation_metadata:
        verdict = {**verdict, **observation_metadata}
    if comparison_scope is not None:
        return {**verdict, "comparison_scope": comparison_scope}
    return verdict
