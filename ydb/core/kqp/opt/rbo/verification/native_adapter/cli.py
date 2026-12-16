"""Inspect or lower captured native structures without building native code."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

from .archive import AdapterError, MemberChecks, archive_digest, load_archive, require
from .lower import Lowerer, SCOPE, lower


INPUT_CHECKS = (
    "verify-group-bound", "verify-scalar-lookups", "verify-avg-inputs",
    "verify-moment-inputs", "verify-concat-inputs", "verify-reduction-schedules",
)


def load_for_verification(path, *, endpoint=False, observation=False, allow_native_context=False, assumed_udfs=None,
                          window_program=False, explicit_rows=False, expected_hashes=None, checks=None):
    from rbo_verifier.ir import SnapshotError
    try:
        archive, digest = load_archive(path, with_digest=True, share_types=True, checks=checks)
        if expected_hashes is not None and path in expected_hashes:
            require(digest == expected_hashes[path], "native archive changed after resolving the rewrite")
        if window_program:
            from .window_context import read_program
            require(allow_native_context and not endpoint and not assumed_udfs, "expected logical window context")
            return read_program(archive), digest
        lowerer = Lowerer(archive, endpoint=endpoint, assumed_udfs=assumed_udfs, explicit_rows=explicit_rows)
        if observation:
            try:
                return lowerer.sorted_observation(), digest
            except (ValueError, KeyError, TypeError):
                # Other output operators may need the full logical evaluation.
                lowerer = Lowerer(archive, endpoint=endpoint, assumed_udfs=assumed_udfs, explicit_rows=explicit_rows)
        try:
            return lowerer.run(parsed=True, allow_native_context=allow_native_context), digest
        except ValueError:
            if explicit_rows or not allow_native_context or endpoint or assumed_udfs:
                raise
            from .window_context import read_program
            program = read_program(archive)
            if program is None:
                raise
            return program, digest
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as error:
        raise SnapshotError(f"{path}: {error}") from error


def source_identity():
    root = Path(__file__).resolve().parent.parent
    sources = {}
    for package in ("native_adapter", "rbo_verifier"):
        for path in sorted((root / package).rglob("*.py")):
            if "tests" in path.relative_to(root / package).parts:
                continue
            require(not path.is_symlink(), "adapter sources must not be symlinks")
            sources[path.relative_to(root).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    encoded = json.dumps(sources, sort_keys=True, separators=(",", ":")).encode()
    return {"sha256": hashlib.sha256(encoded).hexdigest(), "files": sources}


def check_pair(arguments, loader):
    from functools import partial
    from rbo_verifier.cli import run
    from .constant_context import check_files
    from .contracts import load_assumptions
    from .inventory import resolve_rewrite
    from .json_example import subcolumn_example
    from .scalar_timing import explain_timing
    return run([*arguments, "--diagnostic-transformation-pair"],
               native_loader=partial(loader, allow_native_context=True),
               native_explicit_loader=partial(loader, allow_native_context=True, explicit_rows=True),
               native_observation_loader=partial(loader, observation=True),
               native_rewrite_loader=resolve_rewrite, native_function_example=subcolumn_example,
               native_context_prover=check_files, native_contract_loader=load_assumptions,
               native_scalar_timing=explain_timing)


def main(arguments=None):
    arguments = list(sys.argv[1:] if arguments is None else arguments)
    if arguments and arguments[0] in INPUT_CHECKS:
        from functools import partial
        from .endpoints import check_input_condition
        return check_input_condition(arguments[1:], partial(load_for_verification, endpoint=True), arguments[0], load_for_verification)
    if arguments[:1] == ["inventory"]:
        from .inventory import main as inventory
        return inventory(arguments[1:])
    if arguments[:1] == ["verify-source-tables"]:
        from functools import partial
        from .source_profile import main as verify_sources
        return verify_sources(arguments[1:], partial(load_for_verification, endpoint=True))
    if arguments and arguments[0] in {"find-scalar-input", "verify-scalar-timing"}:
        from functools import partial
        from .scalar_diagnostic import main as find
        compare = arguments[0] == "verify-scalar-timing"
        logical = partial(load_for_verification, allow_native_context=True) if compare else load_for_verification
        return find(arguments[1:], partial(load_for_verification, endpoint=True),
                    logical, compare=compare)
    if arguments[:1] == ["verify"]:
        from functools import partial
        from rbo_verifier.cli import report
        return report(*check_pair(arguments[1:], partial(load_for_verification, checks=MemberChecks())))
    if arguments[:1] == ["verify-corpus"]:
        from .verify_corpus import main as check
        return check(arguments[1:])
    if arguments[:1] == ["verify-endpoint"]:
        from functools import partial
        from rbo_verifier.cli import main as verify
        from .endpoints import load_capture
        from .json_example import subcolumn_example
        endpoint = partial(load_for_verification, endpoint=True, checks=MemberChecks())
        return verify(arguments[1:], native_loader=endpoint, native_capture_loader=partial(load_capture, load_endpoint=endpoint),
                      native_function_example=subcolumn_example)
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("verify-corpus", help="check imported native rewrites in a batch")
    commands.add_parser("inventory", help="compare typed expression shapes and operator sites across capture pairs")
    inspect = commands.add_parser("inspect", help="inventory captured structures, without claiming a proof")
    inspect.add_argument("input", type=Path)
    commands.add_parser("verify", help="compare two native archives under the original logical observation")
    commands.add_parser("verify-endpoint", help="compare a logical initial archive with a routed final archive")
    commands.add_parser("verify-source-tables", help="prove captured endpoints using measured source table bounds shared across queries")
    commands.add_parser("verify-group-bound", help="prove a logical pair or endpoints with a row limit per input group")
    commands.add_parser("verify-scalar-lookups", help="prove endpoints when each reported Initial scalar lookup returns at most one row")
    commands.add_parser("verify-avg-inputs", help="prove a logical pair or endpoints subject to integral AVG inputs")
    commands.add_parser("verify-reduction-schedules", help="compare possible logical results under matching reduction schedules")
    commands.add_parser("verify-scalar-timing", help="compare logical results under a specified scalar demand hypothesis")
    commands.add_parser("verify-concat-inputs", help="prove a logical pair or endpoints subject to the Concat input byte lengths")
    commands.add_parser("verify-moment-inputs", help="prove a logical pair or endpoints subject to integral AVG and STDDEV_SAMPLE inputs")
    avg = commands.add_parser("check-avg-group", help="check the input condition for one integral AVG group")
    deviation = commands.add_parser("check-stddev-group", help="check the input condition for one integral STDDEV_SAMPLE group")
    for profile in (avg, deviation):
        profile.add_argument("--type", required=True, help="integer type of the original aggregate argument")
        profile.add_argument("--counts", type=argparse.FileType("r"), default=sys.stdin,
                             help="JSONL pairs [value or null, nonnegative multiplicity] (default: stdin)")
    avg.add_argument("--compare-reductions", action="store_true", help="evaluate two binary64 reductions of this histogram")
    commands.add_parser("find-scalar-input", help="find a replay candidate for a logical pair or a final scalar guard")
    convert = commands.add_parser("lower", help="lower reviewed operators and captured execution routes")
    convert.add_argument("input", type=Path)
    convert.add_argument("--output", type=Path, required=True)
    options = parser.parse_args(arguments)
    if options.command in {"check-avg-group", "check-stddev-group"}:
        from rbo_verifier.integral_average import group_profile
        from rbo_verifier.integral_variance import deviation_profile
        try:
            def runs():
                for line in options.counts:
                    pair = json.loads(line)
                    if not isinstance(pair, list) or len(pair) != 2:
                        raise ValueError("expected one [value, multiplicity] pair per line")
                    yield pair
            if options.command == "check-stddev-group":
                result = deviation_profile(options.type, runs())
            else:
                result = group_profile(options.type, runs(), compare_reductions=options.compare_reductions)
            print(json.dumps(result, sort_keys=True))
            return 0 if result["admitted"] else 2
        except (ValueError, OSError) as error:
            print(json.dumps({"error": str(error)}), file=sys.stderr)
            return 2
        finally:
            if options.counts is not sys.stdin:
                options.counts.close()
    try:
        identity = source_identity()
        archive, initial_hash = load_archive(options.input, with_digest=True)
        if options.command == "inspect":
            result = archive.inspect()
        else:
            output = options.output
            receipt = Path(str(output) + ".provenance.json")
            require(not output.exists() and not output.is_symlink() and not receipt.exists() and not receipt.is_symlink(),
                    "output and provenance must be new paths")
            snapshot = lower(archive)
            data = (json.dumps(snapshot, indent=2, sort_keys=True) + "\n").encode()
            staged = snapshot["stage_graph"] is not None
            result = {"format": "ydb-rbo-native-adaptation", "version": 1,
                      "status": "LOWERED_PHYSICAL_ENDPOINT" if staged else "LOWERED_DIAGNOSTIC",
                      "comparison_scope": "PHYSICAL_ENDPOINT" if staged else SCOPE,
                      "source_archive_sha256": initial_hash, "semantic_snapshot_sha256": hashlib.sha256(data).hexdigest(),
                      "adapter_source": identity,
                      "capture_origin": "not established by adaptation; retain the native capture receipt",
                      "note": ("Compare with the logical initial snapshot for endpoint verification." if staged else
                               "Requires the original observation anchor for diagnostic pair verification; this receipt is not a proof.")}
            require(archive_digest(options.input) == initial_hash,
                    "native archive changed during lowering")
            require(source_identity() == identity, "adapter source changed during lowering")
            with output.open("xb") as target:
                target.write(data)
            # Completion marker is last. An interrupted write without a receipt
            # is not a complete adaptation and must not be imported as one.
            try:
                with receipt.open("x") as target:
                    json.dump(result, target, sort_keys=True, indent=2)
                    target.write("\n")
            except BaseException:
                output.unlink()
                raise
        print(json.dumps(result, sort_keys=True, indent=2))
        return 0
    except (AdapterError, OSError, ValueError, KeyError, TypeError, RecursionError) as error:
        print(json.dumps({"status": "UNSUPPORTED_NATIVE_ADAPTATION", "reason": str(error)}, sort_keys=True), file=sys.stderr)
        return 2

