"""Recheck sufficient input restrictions and make successful checks reproducible."""

from dataclasses import replace

from . import verify
from .bounds import KeyRowBound, as_table_bounds, base_table_resolver, resolve_table_bounds, rows_with_fixed_columns
from .ir import NativePartitionStep, decode_table_identity


def restricted_report(bound, reason, proofs):
    """Keep the original domain and verdict distinct from the checked subdomains."""
    proof = next(iter(proofs.values()))
    mode = proof.get("input_semantic_mode", proof.get("semantic_mode"))
    return {
        **verify.Result("UNKNOWN", bound, reason=reason, semantic_mode=mode).to_json(),
        **({"observation_kind": proof["observation_kind"]} if "observation_kind" in proof else {}),
        "restricted_proofs": proofs,
    }


def with_replay_bounds(proof, limits, tables):
    """Offer replacement CLI arguments only if they resolve to the exact proved domain."""
    resolve = base_table_resolver(tables)

    def name(table):
        try:
            path = decode_table_identity(table)["path"]
            if resolve(path, "replay").name == table:
                return path
        except ValueError:
            pass  # Synthetic table name or ambiguous path. Keep the full identity.
        return table

    options = {
        "--table-rows": [f"{name(t)}={n}" for t, n in sorted(limits.caps.items())],
        "--not-null": [f"{name(t)}.{c}" for t, c in sorted(limits.not_null_columns)],
        "--integer-range": [f"{name(t)}.{c}={lo}..{hi}" for (t, c), (lo, hi) in sorted(limits.integer_ranges.items())],
        "--determines": [f"{name(d.table)}:{','.join(d.columns)}={d.dependent}" for d in limits.dependencies],
        "--max-text-bytes": [f"{name(t)}.{c}={n}" for (t, c), n in sorted(limits.text_byte_limits.items())],
        "--max-key-rows": [f"{name(k.table)}:{','.join(k.columns)}={k.maximum}" for k in limits.key_row_bounds],
        "--max-decimal-abs-sum": [f"{name(t)}.{c}={n}" for (t, c), n in sorted(limits.decimal_abs_sums.items())],
    }
    try:
        restored = resolve_table_bounds(
            limits.default, options["--table-rows"], tables,
            integer_ranges=options["--integer-range"], dependencies=options["--determines"],
            text_byte_limits=options["--max-text-bytes"], key_row_bounds=options["--max-key-rows"],
            decimal_abs_sums=options["--max-decimal-abs-sum"], not_null_columns=options["--not-null"])
    except ValueError:
        return proof  # A column can contain a delimiter in the option grammar.
    args = [f"--rows={limits.default}"]
    args.extend(f"{option}={value}" for option, values in options.items() for value in values)
    if restored != limits or any("\0" in arg for arg in args):
        return proof
    return {**proof, "replay_bounds": args}


def prove_restricted_pair(before, after, observation, candidate, timeout_ms, solver, *, boundaries=()):
    """Recheck a proposed input restriction without constructing a new row model.

    An unstaged physical choice can block the logical interpretation even
    when the two logical skeletons coincide. Discharge every such obligation
    at the proposed limits before permitting a structural proof.
    """
    if any(verify.native_context_requirement(b, candidate) is not None for b in boundaries):
        return None
    problem = verify.build_transformation_pair_problem(
        before, after, candidate, timeout_ms, observation_snapshot=observation, structural_only=True)
    if problem is None or not problem.unconditional_certificate:
        return None
    result = verify.solve(problem, solver, candidate, timeout_ms)
    if result.status == "VERIFIED_BOUNDED":
        proof = {**result.to_json(), "proof_method": problem.proof_method, "observation_kind": problem.observation_kind}
        return with_replay_bounds(proof, candidate, before.tables)
    return None


def explain_window_limit(before, after, bound, reason, timeout_ms, solver):
    """Suggest one cap, then independently recheck the complete window programs."""
    from .window_proof import ReductionLimit, proof_method

    table = next(t for t in before.tables if t.name == before.steps[0][1])
    if table.derived_from is not None:
        return None
    limits = as_table_bounds(bound)
    # A cap per common stored key also bounds every finer partition.
    # A global aggregate or assigned count can require a table-wide cap.
    keys = [{t[1] for t in a.partition if t[0] == "stored"}
            for a, b in zip(before.steps, after.steps) if a != b and isinstance(a, NativePartitionStep)]
    columns = tuple(sorted(set.intersection(*keys))) if keys else ()
    if before.assigned_count_join or after.assigned_count_join:
        columns = ()

    def candidate(n):
        if not columns:
            return replace(limits, caps={**limits.caps, table.name: n})
        caps = {(k.table, k.columns): k for k in limits.key_row_bounds}
        caps[table.name, columns] = KeyRowBound(table.name, columns, n)
        return replace(limits, key_row_bounds=tuple(sorted(caps.values())))

    # Search only structural checks. An accepted point always gets its
    # own full proof, so the search need not establish a necessary bound.
    lo, hi = 0, min(rows_with_fixed_columns(limits, table, frozenset(columns)), 1 << 64)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        try:
            proof_method(before, after, before.observation, candidate(mid))
            lo = mid
        except ReductionLimit:
            hi = mid
    if not lo:
        return None
    proof = prove_restricted_pair(before, after, before.observation, candidate(lo), timeout_ms, solver)
    if proof is None:
        return None
    return restricted_report(bound, reason, {"key_rows" if columns else "table_rows": proof})
