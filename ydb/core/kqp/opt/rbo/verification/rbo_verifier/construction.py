"""Cost limits on explicit rows, pairs, alternatives and network lanes.

These are limits on construction work. They must never narrow a theorem's
input domain. An unavailable encoding must fall back or stop the proof."""

from __future__ import annotations

from .errors import RowConstructionLimit


MAX_OUTCOME_ALTERNATIVES = 256
MAX_ENUMERATED_SEQUENCE_ROWS = 3
MAX_RELATION_ROWS = 4096
MAX_RELATION_ROW_PAIRS = 16384
MAX_SORT_NETWORK_COMPARATORS = 32768
# Stable logical-width budget for the packed representation: live input rows
# times scalar payload lanes. It is not a Python-memory or final-formula byte
# estimate; constructors, output selectors, and later relational comparison
# still materialize terms. Compare-exchange cells themselves move one whole
# row term independently of its width.
MAX_SORT_NETWORK_PAYLOAD_CELLS = 131072
# The exact lexicographic comparator is emitted once as a define-fun. Keeping
# its key width bounded makes that shared definition easy to audit.
MAX_SORT_NETWORK_KEY_COLUMNS = 64


def require_rows(count: int, operation: str) -> None:
    if count > MAX_RELATION_ROWS:
        raise RowConstructionLimit(
            f"{operation} requires {count} candidate rows, exceeding "
            f"the {MAX_RELATION_ROWS} row construction audit bound"
        )


def require_row_pairs(count: int, operation: str) -> None:
    if count > MAX_RELATION_ROW_PAIRS:
        raise RowConstructionLimit(
            f"{operation} requires {count} candidate-row pairs, exceeding "
            f"the {MAX_RELATION_ROW_PAIRS} pair construction audit bound"
        )


def unordered_pairs(count: int) -> int:
    return count * (count - 1) // 2
