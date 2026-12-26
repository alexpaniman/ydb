"""Decode semantic snapshots and evidence before interpreting any fields.

The default JSON decoder silently keeps the last of two equal keys.
Proof, inspection and replay must see one unambiguous object at every depth.
"""

import json
import math
from typing import Any


class JsonInputError(ValueError):
    """The input did not describe one unambiguous UTF-8 JSON value."""


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def _invalid_constant(token: str) -> float:
    raise ValueError(f"non-standard JSON constant {token!r}")


def _finite_float(token: str) -> float:
    value = float(token)
    if not math.isfinite(value):
        raise ValueError(f"non-finite JSON number {token!r}")
    return value


def _reject_float(token: str) -> float:
    raise ValueError(f"unsupported floating value {token!r}")


def decode_json(source: bytes | str, *, integers_only: bool = False) -> Any:
    """Keep integer payloads exact. Some consumers also exclude floating point tokens."""
    try:
        # Passing bytes to json.loads would also admit UTF-16 and UTF-32.
        text = source.decode("utf-8") if isinstance(source, bytes) else source
        return json.loads(text, object_pairs_hook=_unique_object, parse_constant=_invalid_constant,
                          parse_float=_reject_float if integers_only else _finite_float)
    except RecursionError as error:
        raise JsonInputError("JSON nesting exceeds the decoder limit") from error
    except ValueError as error:
        # Includes invalid UTF-8, malformed syntax and Python's integer digit limit.
        raise JsonInputError(str(error)) from error
