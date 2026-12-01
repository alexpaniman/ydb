"""Import per-root logical stage archives using the benchmark query list as denominator."""

from pathlib import Path

from .corpus import OfflineError, digest, insert_case, read_json, relative_file, writable_manifest


def _pairs(attempt, stage):
    boundaries = attempt.get("boundaries")
    if attempt.get("requested_stage") != stage or not isinstance(boundaries, list):
        raise OfflineError("missing requested stage or boundary list")
    count, remainder = divmod(len(boundaries), 2)
    if not count or remainder:
        raise OfflineError("missing initial or stage roots")
    pairs = []
    filenames = set()
    for i, (initial, candidate) in enumerate(zip(boundaries[:count], boundaries[count:])):
        for boundary, kind in ((initial, "Initial"), (candidate, "Prefix")):
            if (not isinstance(boundary, dict) or boundary.get("boundary") != kind
                    or type(boundary.get("root_count")) is not int or boundary["root_count"] != count
                    or type(boundary.get("root_ordinal")) is not int or boundary["root_ordinal"] != i
                    or boundary.get("native_structure_error") or not isinstance(boundary.get("native_structure"), str)):
                raise OfflineError(f"incomplete {kind} structure for root {i}")
            results = boundary.get("result_count")
            ordinal = boundary.get("result_ordinal")
            if (type(results) is not int or not 0 <= results < 2**32 or "result_ordinal" not in boundary
                    or (ordinal is not None and (type(ordinal) is not int or not 0 <= ordinal < results))):
                raise OfflineError(f"invalid {kind} result metadata for root {i}")
            name = boundary["native_structure"]
            if name in filenames:
                raise OfflineError("two native boundaries refer to the same filename")
            filenames.add(name)
        if (candidate.get("completed_stage") != stage or initial.get("completed_stage")
                or initial.get("result_count") != candidate.get("result_count")
                or initial.get("result_ordinal") != candidate.get("result_ordinal")):
            raise OfflineError(f"stage or result identity mismatch for root {i}")
        pairs.append((initial["native_structure"], candidate["native_structure"]))
    return pairs


def import_stage(root, captures, queries, suite, stage, provenance):
    standard_count = {"tpch": 22, "tpcds": 99}.get(suite.lower().replace("-", ""))
    if standard_count:
        inputs = []
        for index in range(1, standard_count + 1):
            candidates = [queries / f"q{index}{extension}" for extension in (".yql", ".sql")]
            inputs.extend([path for path in candidates if path.is_file()] or candidates[:1])
    else:
        inputs = sorted(p for p in queries.iterdir() if p.is_file() and p.suffix in {".sql", ".yql"})
    if not inputs:
        raise OfflineError("no benchmark query files")
    imported, gaps = [], {}
    with writable_manifest(root, provenance) as manifest:
        existing = {case["id"]: case for case in manifest["cases"]}
        for query in inputs:
            try:
                if not query.is_file():
                    raise OfflineError("expected benchmark query file is missing")
                attempt_path = relative_file(captures, f"{query.name}/attempt.json")
                attempt_digest = digest(attempt_path)
                attempt = read_json(attempt_path)
                if digest(attempt_path) != attempt_digest:
                    raise OfflineError("capture evidence changed while reading")
                if Path(attempt.get("query_path", "")).name != query.name:
                    raise OfflineError("attempt query name differs from expected input")
                pairs = [(relative_file(attempt_path.parent, before), relative_file(attempt_path.parent, after))
                         for before, after in _pairs(attempt, stage)]
            except (OfflineError, OSError, TypeError, ValueError) as error:
                gaps[query.name] = str(error)
                continue
            for index, (before, after) in enumerate(pairs):
                case_id = f"{suite}.{query.name}.root{index}"
                origin = {**provenance, "query": query.name, "stage": stage, "root_ordinal": index,
                          "root_count": len(pairs), "query_mode": attempt.get("query_mode")}
                if case_id in existing:
                    previous = existing[case_id]
                    before_digest = digest(before)
                    expected = {"before": before_digest, "after": digest(after), "observation": before_digest}
                    if (previous["scope"] != "native-pair" or previous["provenance"] != origin
                            or previous["attachments"].get("attempt.json", {}).get("sha256") != attempt_digest
                            or {k: v["sha256"] for k, v in previous["inputs"].items()} != expected):
                        raise OfflineError(f"existing case differs from capture: {case_id}")
                else:
                    insert_case(root, manifest, case_id, origin, scope="native-pair", before=before, after=after,
                                observation=before, attachments={"attempt.json": attempt_path},
                                attachment_hashes={"attempt.json": attempt_digest})
                imported.append(case_id)
    return {"suite": suite, "stage": stage, "expected_queries": len(inputs), "captured_queries": len(inputs) - len(gaps),
            "root_cases": imported, "capture_gaps": gaps}
