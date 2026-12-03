"""Pair all result slots of a completed Final capture on one shared database."""

from pathlib import Path
import re

from rbo_verifier.ir import SnapshotError

from .archive import array, load_json_artifact, require, uint


def load_capture(path, load_endpoint):
    path = Path(path)
    try:
        record, digest = load_json_artifact(path)
        require(isinstance(record, dict) and record.get("requested_boundary") == "Final"
                and record.get("preparation_succeeded") is True, "expected a successfully prepared Final capture")
        boundaries = array(record["boundaries"])
        slots = {"Initial": {}, "Final": {}}
        count = len(boundaries) // 2
        require(count and len(boundaries) == 2 * count, "capture must have both boundaries for every result")
        paths = set()
        for boundary in boundaries:
            role = boundary["boundary"]
            require(role in slots, "unexpected capture boundary")
            root = uint(boundary["root_ordinal"])
            result = uint(boundary["result_ordinal"])
            require(uint(boundary["root_count"]) == uint(boundary["result_count"]) == count
                    and root < count and result < count and result not in slots[role], "incomplete or duplicate result slot")
            name = boundary["native_structure"]
            require(isinstance(name, str) and re.fullmatch(r"native-structure-[0-9]+\.json", name)
                    and name not in paths and boundary["native_structure_error"] == "", "missing or repeated native archive")
            paths.add(name)
            slots[role][result] = (root, path.parent / name)
        expected = set(range(count))
        for side in slots.values():
            require(side.keys() == expected and {root for root, _ in side.values()} == expected,
                    "capture must cover all roots and results")
        pairs = []
        digests = []
        for result in range(count):
            (initial_root, initial), (final_root, final) = (slots[role][result] for role in ("Initial", "Final"))
            require(initial_root == final_root, "root/result mapping changed between boundaries")
            before, before_hash = load_endpoint(initial)
            after, after_hash = load_endpoint(final)
            pairs.append((before, after))
            digests.append({"before": before_hash, "after": after_hash})
        return tuple(pairs), {"native_capture_sha256": digest,
                              "native_structure_sha256": digests}
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as error:
        raise SnapshotError(f"{path}: {error}") from error
