"""Serial source-Python replay with resource limits and strict result receipts."""

from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass
import math
import os
from pathlib import Path
import platform
import resource
import signal
import subprocess
import sys
import time

from .cached_native import command, replay_cache
from .corpus import OfflineError, atomic_json, digest, fingerprint, load_corpus, read_json, relative_file, validate_case_artifacts, via_roles


MIB = 1 << 20
SCOPES = {
    "endpoint": None,
    "prefix": "OPTIMIZER_TRANSFORMATION_PREFIX",
    "pair": "OPTIMIZER_TRANSFORMATION_PAIR",
    "native-pair": "OPTIMIZER_TRANSFORMATION_PAIR",
    "bundle": "BUFFERED_RESULT_BUNDLE",
}
EXITS = {"VERIFIED_BOUNDED": 0, "COUNTEREXAMPLE": 1, "SCHEMA_MISMATCH": 1,
         "VERIFIED_BOUNDED_CONDITIONAL": 0, "COUNTEREXAMPLE_CONDITIONAL": 1,
         "UNKNOWN": 2, "UNSUPPORTED": 2, "SOLVER_ERROR": 2}


def _checked_claim(verdict: dict, expected_contract: dict | None) -> dict:
    """Validate opt-in before applying the ordinary proof and witness checks.

    Only the local view returned here may use the base status. Keep the
    conditional status on the stored receipt, summary and rule report.
    """
    status = verdict["status"]
    expected = [] if expected_contract is None else [{"kind": "total_deterministic_udfs", **expected_contract}]
    if (fingerprint(verdict.get("assumptions", [])) != fingerprint(expected)
            or fingerprint(verdict.get("assumed_total_udfs")) != fingerprint(expected_contract)):
        raise OfflineError("verdict UDF assumptions differ from the run configuration")
    base = status.removesuffix("_CONDITIONAL")
    if base in {"VERIFIED_BOUNDED", "COUNTEREXAMPLE"}:
        if (base != status) != bool(expected):
            raise OfflineError("conditional verdict and acknowledged UDF assumptions disagree")
        return {**verdict, "status": base}
    return verdict


@dataclass(frozen=True)
class Limits:
    rows: int = 2
    solver_ms: int = 10_000
    construction_ms: int = 120_000
    wall_seconds: int = 150
    data_mib: int = 1024
    address_mib: int = 2048
    tree_rss_mib: int = 2048
    output_mib: int = 64
    host_reserve_mib: int = 16384

    def validate(self):
        values = asdict(self)
        if any(type(value) is not int for value in values.values()):
            raise OfflineError("all limits must be integers")
        if self.rows < 0 or any(value <= 0 for key, value in values.items() if key != "rows"):
            raise OfflineError("row bound must be nonnegative; resource limits must be positive")
        if self.data_mib > self.address_mib:
            raise OfflineError("data memory limit must not exceed address-space limit")
        if max(self.data_mib, self.address_mib, self.tree_rss_mib) > 4096:
            raise OfflineError("offline resource limits may not exceed 4096 MiB")
        if self.wall_seconds < math.ceil((self.construction_ms + self.solver_ms) / 1000):
            raise OfflineError("wall deadline must cover the construction and solver budgets")


def source_identity(root: Path) -> dict:
    """Hash source bytes, including adapters even before the CLI imports them."""
    if not (root / "rbo_verifier" / "__main__.py").is_file():
        raise OfflineError(f"verifier source root has no rbo_verifier/__main__.py: {root}")
    files = {}
    for directory in ("rbo_verifier", "native_adapter", "offline"):
        for path in sorted((root / directory).rglob("*.py")):
            if "tests" in path.relative_to(root / directory).parts:
                continue
            if path.is_symlink():
                raise OfflineError(f"source identity cannot follow a symlink: {path}")
            files[path.relative_to(root).as_posix()] = digest(path)
    return {"sha256": fingerprint(files), "files": files}


def _inspect(pid: int):
    try:
        stat = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
        children = []
        for path in Path(f"/proc/{pid}/task").glob("*/children"):
            try:
                children.extend(int(value) for value in path.read_text().split())
            except (OSError, ValueError):
                pass
        return stat[19], int(stat[21]) * os.sysconf("SC_PAGE_SIZE"), children
    except (OSError, ValueError, IndexError):
        return None


def _near_data_limit(pid: int, limit: int) -> bool:
    # CPython can fail while allocating an exception or even its traceback.
    # Leave a little room before RLIMIT_DATA. VmData tracks this process's
    # writable private mappings, unlike RSS which also includes shared pages.
    reserve = min(4 * MIB, limit // 100)
    try:
        for line in Path(f"/proc/{pid}/status").read_bytes().splitlines():
            if line.startswith(b"VmData:"):
                return int(line.split()[1]) * 1024 >= limit - reserve
    except (OSError, ValueError, IndexError):
        pass
    return False


def _available_memory() -> int:
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    except (OSError, ValueError):
        pass
    raise OfflineError("cannot read host available memory from /proc/meminfo")


def guarded_process(arguments: list[str], directory: Path, limits: Limits, environment: dict) -> dict:
    if sys.platform != "linux" or not hasattr(os, "sched_getaffinity"):
        raise OfflineError("bounded offline replay currently requires Linux")
    if _available_memory() < (limits.host_reserve_mib + limits.tree_rss_mib) * MIB:
        raise OfflineError("insufficient available memory for the configured host reserve and run limit")
    cpu = min(os.sched_getaffinity(0))
    requested = {resource.RLIMIT_DATA: limits.data_mib * MIB,
                 resource.RLIMIT_AS: limits.address_mib * MIB,
                 resource.RLIMIT_CORE: 0,
                 resource.RLIMIT_FSIZE: limits.output_mib * MIB,
                 resource.RLIMIT_CPU: limits.wall_seconds + 1}
    effective = {}
    for kind, limit in requested.items():
        _, inherited = resource.getrlimit(kind)
        effective[kind] = limit if inherited == resource.RLIM_INFINITY else min(limit, inherited)

    def child_limits():
        os.sched_setaffinity(0, {cpu})
        for kind, limit in effective.items():
            resource.setrlimit(kind, (limit, limit))

    start = time.monotonic()
    known = {}
    peak = 0
    stopped = None
    process = None
    previous_signals = {}

    def interrupted(signum, frame):
        raise KeyboardInterrupt(f"offline run interrupted by signal {signum}")

    def stop():
        if process is None:
            return
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        for pid, identity in known.items():
            current = _inspect(pid)
            if current is not None and current[0] == identity:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

    with (directory / "stdout.txt").open("wb") as stdout, (directory / "stderr.txt").open("wb") as stderr:
        try:
            for signum in (signal.SIGINT, signal.SIGTERM):
                previous_signals[signum] = signal.signal(signum, interrupted)
            process = subprocess.Popen(arguments, stdout=stdout, stderr=stderr, env=environment,
                                       cwd=directory, start_new_session=True, preexec_fn=child_limits)
            while process.poll() is None:
                pending = [process.pid, *known]
                seen = set()
                total = 0
                while pending:
                    pid = pending.pop()
                    if pid in seen:
                        continue
                    seen.add(pid)
                    current = _inspect(pid)
                    if current is None:
                        known.pop(pid, None)
                        continue
                    identity, rss, children = current
                    if pid in known and known[pid] != identity:
                        known.pop(pid, None)
                        continue
                    known[pid] = identity
                    total += rss
                    pending.extend(children)
                peak = max(peak, total)
                if time.monotonic() - start >= limits.wall_seconds:
                    stopped = "wall_timeout"
                elif total > limits.tree_rss_mib * MIB:
                    stopped = "tree_memory_limit"
                elif _near_data_limit(process.pid, effective[resource.RLIMIT_DATA]):
                    stopped = "verifier_data_limit"
                elif _available_memory() < limits.host_reserve_mib * MIB:
                    stopped = "host_memory_reserve"
                if stopped:
                    stop()
                    break
                time.sleep(0.05)
            process.wait()
        finally:
            stop()
            if process is not None:
                process.wait()
            for signum, handler in previous_signals.items():
                signal.signal(signum, handler)
    return {"exit_code": process.returncode, "elapsed_seconds": round(time.monotonic() - start, 6),
            "peak_tree_rss_bytes": peak, "stop_reason": stopped, "cpu": cpu,
            "effective_rlimits": {str(kind): value for kind, value in effective.items()}}


def _check_row_mode(verdict: dict, explicit_rows: bool) -> None:
    if verdict.get("explicit_rows", False) is not explicit_rows:
        raise OfflineError("verifier row mode does not match this run")
    # Older verifier revisions omit the origin. A run here compares a
    # single bound directly, so it can never inherit a larger proof.
    if "proof_origin" in verdict:
        origin = verdict["proof_origin"]
        method = verdict.get("proof_method")
        if (verdict["status"] != "VERIFIED_BOUNDED"
                or origin not in ("structural", "symbolic_rows", "reduction_and_smt", "chain")
                or (origin == "chain") != (method == "native_pair_chain")
                or origin == "structural" and method in (None, "smt")
                or origin == "symbolic_rows" and method not in (None, "smt")
                or explicit_rows and origin != "symbolic_rows"):
            raise OfflineError("proof origin disagrees with the verified scope")
    if explicit_rows and verdict["status"] == "VERIFIED_BOUNDED" and verdict.get("proof_method") != "smt":
        raise OfflineError("explicit rows require an SMT proof of the direct comparison")


def _check_witness_rows(verdict, scope, rows, *, search_scalar_witness, explicit_rows):
    """Validate the database against both the requested and the sampled domain."""
    candidate = verdict.get("witness")
    mismatch = verdict["status"] == "COUNTEREXAMPLE"
    maximum, caps = rows, {}
    if "witness_row_bound" in verdict or "witness_table_row_bounds" in verdict:
        maximum = verdict.get("witness_row_bound")
        if (scope != "native-pair" or not mismatch or explicit_rows or not isinstance(candidate, dict)
                or type(maximum) is not int or not 0 <= maximum <= min(rows, 2)):
            raise OfflineError("invalid witness search bounds or decoded rows")
        if "witness_table_row_bounds" in verdict:
            # The optional scalar search gives each base table its own cap.
            caps = verdict["witness_table_row_bounds"]
            if (not search_scalar_witness or not isinstance(caps, dict) or not caps
                    or caps.keys() != candidate.keys()
                    or any(type(n) is not int or not 0 <= n <= maximum for n in caps.values())):
                raise OfflineError("invalid scalar witness search table bounds")
        elif maximum != 2 or rows <= maximum:
            # A direct pair that exceeds the row budget may instead compare
            # the complete plans on at most two rows per table.
            raise OfflineError("invalid uniform witness search bound")

    if "witness" not in verdict:
        if mismatch and (not isinstance(verdict.get("reason"), str) or not verdict["reason"].strip()):
            raise OfflineError("a counterexample without a witness needs a reason")
        if "parameters" in verdict or "parameter_types" in verdict:
            raise OfflineError("witness parameters require a decoded input")
        return
    if (not mismatch or not isinstance(candidate, dict)
            or any(not isinstance(table, list) or len(table) > caps.get(name, maximum)
                   or any(not isinstance(row, dict) for row in table)
                   for name, table in candidate.items())):
        raise OfflineError("inconsistent witness search result or decoded rows")
    if "parameters" in verdict or "parameter_types" in verdict:
        values = verdict.get("parameters")
        types = verdict.get("parameter_types", {})
        if (not isinstance(values, dict) or not isinstance(types, dict)
                or "parameter_types" in verdict and values.keys() != types.keys()):
            raise OfflineError("inconsistent witness parameters and declarations")


def _decode_verdict(directory: Path, process: dict, case: dict, limits: Limits, *,
                    search_scalar_witness=False, explicit_rows=False, expected_contract=None) -> dict:
    if process["stop_reason"]:
        return {"status": "UNKNOWN", "phase": "offline_guard", "reason": process["stop_reason"],
                "row_bound": limits.rows, "task_bound": 2}
    if any((directory / name).stat().st_size > 1 << 20 for name in ("stdout.txt", "stderr.txt")):
        raise OfflineError("verifier output exceeds the 1 MiB verdict protocol limit")
    stdout = (directory / "stdout.txt").read_text().strip()
    source = directory / ("stdout.txt" if stdout else "stderr.txt")
    verdict = read_json(source, 1 << 20)
    status = verdict.get("status")
    if not isinstance(status, str) or status not in EXITS or process["exit_code"] != EXITS[status]:
        raise OfflineError("verifier status and exit code disagree")
    reported = verdict
    verdict = _checked_claim(reported, expected_contract)
    status = verdict["status"]
    _check_row_mode(verdict, explicit_rows)
    bounded = status in {"VERIFIED_BOUNDED", "COUNTEREXAMPLE", "SCHEMA_MISMATCH", "UNKNOWN"}
    if "witness_error_side" in verdict and (
            status != "COUNTEREXAMPLE" or not isinstance(verdict.get("witness"), dict)
            or verdict["witness_error_side"] not in ("before", "after")):
        raise OfflineError("invalid error side for a counterexample")
    if "witness_routing" in verdict:
        routing = verdict["witness_routing"]
        if (status != "COUNTEREXAMPLE" or not isinstance(verdict.get("witness"), dict)
                or routing not in ("symbolic_tasks", "routing_independent", "dq_hash_v2_two_tasks", "column_shard_two_tasks")
                or routing == "symbolic_tasks" and "witness_method" in verdict):
            raise OfflineError("invalid routing evidence for a counterexample")
    if "witness_method" in verdict:
        method = verdict["witness_method"]
        disjoint = method in ("disjoint_outcomes", "binary64_ground_replay")
        if (status != "COUNTEREXAMPLE" or not isinstance(verdict.get("witness"), dict)
                or (method not in ("function_independent", "scalar_guard_separation") and not disjoint)):
            raise OfflineError("invalid function-independent witness")
        if method == "scalar_guard_separation" and any(
                k in verdict for k in ("witness_error_side", "witness_routing", "input_semantic_mode", "semantic_mode")):
            raise OfflineError("invalid logical scalar separation witness")
        if disjoint and (
                verdict.get("input_semantic_mode") != "binary64_uf_universal_v1"
                or verdict.get("proof_obligation") != "outcome_language_equality" or "semantic_mode" in verdict):
            raise OfflineError("invalid disjoint-outcome witness")
    if "in_domain_proof_method" in verdict and (
            status != "UNKNOWN" or verdict["in_domain_proof_method"] not in ("logical_guarded_congruence", "smt")
            or not verdict.get("reason")):
        raise OfflineError("invalid proof restricted to inputs outside model exclusions")
    if "table_row_bounds" in verdict:
        raise OfflineError("unexpected table_row_bounds in a uniform-bound run")
    for field in ("integer_ranges", "key_row_bounds", "max_text_bytes", "max_decimal_abs_sum",
                  "functional_dependencies", "not_null_columns"):
        if field in verdict:
            raise OfflineError(f"unexpected {field} in an unrestricted column domain")
    for name, expected in (("row_bound", limits.rows), ("task_bound", 2)):
        if (bounded or name in verdict) and (type(verdict.get(name)) is not int or verdict[name] != expected):
            raise OfflineError(f"verifier {name} does not match this run")
    if verdict.get("comparison_scope") != SCOPES[case["scope"]]:
        raise OfflineError("verifier comparison scope does not match this case")
    if verdict.get("phase") == "construction" and verdict.get("construction_timeout_ms") != limits.construction_ms:
        raise OfflineError("verifier construction budget does not match this run")
    if case["scope"] == "pair":
        expected = case["inputs"]["observation"]["sha256"]
        if (bounded or "observation_snapshot_sha256" in verdict) and verdict.get("observation_snapshot_sha256") != expected:
            raise OfflineError("pair proof does not identify its original observation snapshot")
    if case["scope"] == "native-pair":
        expected = {role: case["inputs"][role]["sha256"] for role in ("before", "after", "observation")}
        if (status in {"VERIFIED_BOUNDED", "COUNTEREXAMPLE", "SCHEMA_MISMATCH"}
                or "native_structure_sha256" in verdict) and verdict.get("native_structure_sha256") != expected:
            raise OfflineError("native pair verdict does not identify its input archives")
        if verdict.get("proof_method") == "native_archive_identity" and expected["before"] != expected["after"]:
            raise OfflineError("native archive identity requires identical input digests")
    if verdict.get("proof_method") == "native_pair_chain" or "proof_chain" in verdict:
        steps = verdict.get("proof_chain")
        inputs = case["inputs"]
        roles = via_roles(inputs)
        if (case["scope"] != "native-pair" or not roles or status != "VERIFIED_BOUNDED"
                or verdict.get("proof_method") != "native_pair_chain" or not isinstance(steps, list)
                or len(steps) != len(roles) + 1):
            raise OfflineError("invalid native proof chain for this case")
        ordered = [inputs[k]["sha256"] for k in ("before", *roles, "after")]
        for step, a, b in zip(steps, ordered, ordered[1:]):
            if (not isinstance(step, dict) or step.get("before") != a or step.get("after") != b
                    or step.get("observation_kind") not in {verdict.get("observation_kind"), "bag_and_sequence"}
                    or not isinstance(step.get("proof_method"), str) or not step["proof_method"]
                    or step["proof_method"] == "native_pair_chain"
                    or (step.get("observation_kind") == "bag_and_sequence"
                        and step["proof_method"] not in {"native_archive_identity", "native_expression_congruence"})
                    or step["proof_method"] == "native_archive_identity" and a != b):
                raise OfflineError("native proof chain does not match the saved archives and observation")
    if case["scope"] in {"pair", "native-pair"} and status in {"VERIFIED_BOUNDED", "COUNTEREXAMPLE"}:
        kinds = {"bag", "sequence"}
        if (case["scope"] == "native-pair" and status == "VERIFIED_BOUNDED"
                and verdict.get("proof_method") in {"native_expression_congruence", "native_archive_identity", "native_pair_chain"}):
            kinds.add("bag_and_sequence")
        if verdict.get("observation_kind") not in kinds:
            raise OfflineError("pair proof does not establish its observation kind")
    _check_witness_rows(verdict, case["scope"], limits.rows, search_scalar_witness=search_scalar_witness,
                        explicit_rows=explicit_rows)
    return reported


def _case_command(root: Path, case: dict, directory: Path, solver: Path, limits: Limits, *,
                  cache: Path | None, emit_smt: bool, search_scalar_witness: bool, explicit_rows: bool,
                  contract_file: Path | None) -> list[str]:
    """Build a standalone command that also works after the cache is gone."""
    scope = case["scope"]
    native = scope == "native-pair"
    if cache is None:
        # -B alone permits stale timestamp caches. Start with an empty prefix.
        arguments = [sys.executable, "-B", "-X", f"pycache_prefix={directory / 'pycache'}", "-m"]
        arguments.extend(("native_adapter", "verify") if native else ("rbo_verifier",))
    else:
        arguments = command(cache, native=native)
        if native:
            arguments.append("verify")

    def path(role):
        return str(relative_file(root, case["inputs"][role]["path"]))

    if scope == "bundle":
        arguments.extend(("--bundle", path("bundle")))
    else:
        arguments.extend((path("before"), path("after")))
        if scope in {"prefix", "pair"}:
            arguments.append(f"--diagnostic-transformation-{scope}")
        if scope in {"pair", "native-pair"}:
            arguments.extend(("--diagnostic-observation-snapshot", path("observation")))
        if native and not emit_smt and not explicit_rows:
            for role in via_roles(case["inputs"]):
                arguments.extend(("--via", path(role)))
    arguments.extend(("--solver", str(solver), "--rows", str(limits.rows),
                      "--timeout-ms", str(limits.solver_ms), "--construction-timeout-ms", str(limits.construction_ms)))
    if emit_smt:
        arguments.extend(("--emit-smt", str(directory / "obligation.smt2")))
    if explicit_rows:
        arguments.append("--explicit-rows")
    if search_scalar_witness and native:
        arguments.append("--search-scalar-witness")
    if contract_file is not None:
        arguments.extend(("--assume-total-udfs", str(contract_file)))
    return arguments


def run_corpus(root: Path, output: Path, solver: Path, *, verifier_root: Path, limits: Limits,
               selected: list[str] | None = None, emit_smt: bool = False, search_scalar_witness: bool = False,
               explicit_rows: bool = False, assume_total_udfs: Path | None = None, shard: str | None = None,
               _sweep_cache: Path | None = None) -> dict:
    limits.validate()
    if emit_smt and search_scalar_witness:
        raise OfflineError("scalar witness search requires verdict-only output")
    if explicit_rows and search_scalar_witness:
        raise OfflineError("--explicit-rows cannot be combined with --search-scalar-witness")
    root, output, verifier_root, solver = (path.resolve() for path in (root, output, verifier_root, solver))
    if output.exists():
        raise OfflineError("run output must be a new directory")
    if not solver.is_file() or not os.access(solver, os.X_OK):
        raise OfflineError("--solver must name an existing executable; offline runs never build or download it")
    manifest = load_corpus(root)
    manifest_hash = digest(root / "corpus.json")
    cases = manifest["cases"]
    if selected is not None:
        if len(set(selected)) != len(selected) or set(selected) - {case["id"] for case in cases}:
            raise OfflineError("case selection contains duplicates or unknown ids")
        chosen = set(selected)
        cases = [case for case in cases if case["id"] in chosen]
    if shard is not None:
        index, _, count = shard.partition("/")
        if not (index.isascii() and count.isascii() and index.isdecimal() and count.isdecimal()
                and 0 <= int(index) < int(count) <= len(cases)):
            raise OfflineError("--shard requires 0 <= I < N <= number of selected cases")
        cases = cases[int(index)::int(count)]
    if not cases:
        raise OfflineError("no cases selected")
    if explicit_rows and any(case["scope"] == "prefix" for case in cases):
        raise OfflineError("--explicit-rows cannot check transformation prefixes")
    source = source_identity(verifier_root)
    solver_hash = digest(solver)
    python_hash = digest(Path(sys.executable).resolve())
    identity = {"cases": {case["id"]: case["sha256"] for case in cases}, "limits": asdict(limits),
                "task_bound": 2, "emit_smt": emit_smt}
    if search_scalar_witness:
        identity["search_scalar_witness"] = True
    if explicit_rows:
        identity["explicit_rows"] = True
    if assume_total_udfs is not None:
        from native_adapter.contracts import load_assumptions
        if any(case["scope"] != "native-pair" for case in cases):
            raise OfflineError("UDF assumptions require native pairs")
        _, assumptions = load_assumptions(assume_total_udfs)
        identity["assumed_total_udfs"] = assumptions
    configuration = {"format": "ydb-rbo-offline-run", "version": 1, "comparison": identity,
                     "comparison_sha256": fingerprint(identity), "verifier": source,
                     "solver": {"path": str(solver), "sha256": solver_hash},
                     "python": {"version": sys.version, "sha256": python_hash},
                     "host": {"node": platform.node(), "platform": platform.platform()},
                     "capture_provenance_is_user_supplied": True}
    output.mkdir(parents=True)
    contract_file = None
    if assume_total_udfs is not None:
        contract_file = output / "udfs.json"
        contract_file.write_bytes(assume_total_udfs.read_bytes())
        if digest(contract_file) != assumptions["sha256"]:
            raise OfflineError("UDF contracts changed while reading")
    atomic_json(output / "configuration.json", configuration)
    # Snapshot the selected portable manifest, while cases remain in the corpus.
    atomic_json(output / "inputs.json", {**manifest, "cases": cases})
    environment = {**os.environ, "PYTHONPATH": str(verifier_root), "PYTHONDONTWRITEBYTECODE": "1",
                   "PYTHONHASHSEED": "0", "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1",
                   "MKL_NUM_THREADS": "1"}

    def recheck(case):
        # Check this case's artifacts and the pinned sources, solver and
        # manifest on both sides of each launch. Avoid a full corpus scan.
        validate_case_artifacts(root, case)
        if (digest(root / "corpus.json") != manifest_hash or source_identity(verifier_root) != source
                or digest(solver) != solver_hash):
            raise OfflineError("inputs, verifier sources or solver changed during the run")

    results = []
    with replay_cache(verifier_root, len(cases), _sweep_cache) as cache:
        for case in cases:
            directory = output / case["id"]
            directory.mkdir()
            arguments = _case_command(root, case, directory, solver, limits, cache=cache, emit_smt=emit_smt,
                                      search_scalar_witness=search_scalar_witness, explicit_rows=explicit_rows,
                                      contract_file=contract_file)
            atomic_json(directory / "command.json", arguments)
            process = None
            try:
                recheck(case)
                process = guarded_process(arguments, directory, limits, environment)
                recheck(case)
                verdict = _decode_verdict(directory, process, case, limits, search_scalar_witness=search_scalar_witness,
                                          explicit_rows=explicit_rows, expected_contract=identity.get("assumed_total_udfs"))
            except (OSError, UnicodeError, OfflineError) as error:
                verdict = {"status": "INFRA_ERROR", "reason": str(error)}
            receipt = {"case_id": case["id"], "case_sha256": case["sha256"], "scope": case["scope"],
                       "provenance": case["provenance"], "inputs": case["inputs"],
                       "verifier_sha256": source["sha256"], "solver_sha256": solver_hash,
                       "limits": asdict(limits), "task_bound": 2, "process": process, "verdict": verdict}
            atomic_json(directory / "receipt.json", receipt)
            results.append({"case_id": case["id"], "status": verdict["status"],
                            "receipt": f"{case['id']}/receipt.json", "receipt_sha256": digest(directory / "receipt.json")})

    # A final summary is a completion marker. Partial runs retain receipts
    # but cannot be compared as if every selected case completed.
    summary = {"format": "ydb-rbo-offline-summary", "version": 1,
               "configuration_sha256": digest(output / "configuration.json"),
               "counts": dict(sorted(Counter(result["status"] for result in results).items())), "results": results}
    atomic_json(output / "summary.json", summary)
    return summary


def _load_run(root: Path):
    configuration = read_json(root / "configuration.json")
    summary = read_json(root / "summary.json")
    if (configuration.get("format") != "ydb-rbo-offline-run" or configuration.get("version") != 1
            or summary.get("format") != "ydb-rbo-offline-summary" or summary.get("version") != 1
            or summary.get("configuration_sha256") != digest(root / "configuration.json")):
        raise OfflineError("invalid or changed run configuration")
    comparison = configuration.get("comparison")
    if type(comparison) is not dict or fingerprint(comparison) != configuration.get("comparison_sha256"):
        raise OfflineError("run comparison contract hash mismatch")
    receipts = {}
    results = summary.get("results")
    if type(results) is not list:
        raise OfflineError("run summary has no result list")
    for result in results:
        path = relative_file(root, result["receipt"])
        if digest(path) != result["receipt_sha256"]:
            raise OfflineError("run receipt hash mismatch")
        receipt = read_json(path)
        case_id = result["case_id"]
        if (case_id in receipts or receipt.get("case_id") != case_id
                or receipt.get("case_sha256") != comparison["cases"].get(case_id)
                or receipt.get("limits") != comparison["limits"]
                or receipt.get("task_bound") != comparison["task_bound"]
                or receipt.get("verdict", {}).get("status") != result["status"]
                or receipt.get("verifier_sha256") != configuration["verifier"]["sha256"]
                or receipt.get("solver_sha256") != configuration["solver"]["sha256"]):
            raise OfflineError("receipt does not match run identity")
        # A guard stop or infrastructure failure has no child verdict.
        stopped = result["status"] == "UNKNOWN" and receipt["verdict"].get("phase") == "offline_guard"
        if result["status"] != "INFRA_ERROR" and not stopped:
            claim = _checked_claim(receipt["verdict"], comparison.get("assumed_total_udfs"))
            _check_row_mode(claim, comparison.get("explicit_rows", False))
        receipts[case_id] = receipt
    if set(receipts) != set(comparison["cases"]):
        raise OfflineError("run is incomplete or contains unexpected cases")
    return configuration, receipts


def compare_runs(before: Path, after: Path) -> dict:
    left, old = _load_run(before)
    right, new = _load_run(after)
    if left["comparison"] != right["comparison"]:
        raise OfflineError("runs use different cases, capture hashes, scopes, bounds, modes or resource budgets")
    if left["solver"]["sha256"] != right["solver"]["sha256"] or left["python"] != right["python"]:
        raise OfflineError("runs use different solver or Python identities")
    rows = []
    for case_id in sorted(old):
        a, b = old[case_id], new[case_id]
        row = {"case_id": case_id, "before": a["verdict"]["status"], "after": b["verdict"]["status"],
               "before_seconds": a["process"]["elapsed_seconds"] if a["process"] else None,
               "after_seconds": b["process"]["elapsed_seconds"] if b["process"] else None}
        rows.append(row)
    return {"format": "ydb-rbo-offline-comparison", "version": 1,
            "before_verifier_sha256": left["verifier"]["sha256"], "after_verifier_sha256": right["verifier"]["sha256"],
            "same_recorded_host": left["host"] == right["host"],
            "same_effective_limits": all(
                old[key]["process"] is not None and new[key]["process"] is not None
                and old[key]["process"].get("effective_rlimits") == new[key]["process"].get("effective_rlimits")
                and old[key]["process"].get("cpu") == new[key]["process"].get("cpu") for key in old),
            "new_proofs": [r["case_id"] for r in rows if r["before"] != "VERIFIED_BOUNDED" and r["after"] == "VERIFIED_BOUNDED"],
            "lost_proofs": [r["case_id"] for r in rows if r["before"] == "VERIFIED_BOUNDED" and r["after"] != "VERIFIED_BOUNDED"],
            "results": rows}
