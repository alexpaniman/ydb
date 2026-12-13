"""The shared failure boundary for bounded relational encodings."""


class RelationError(ValueError):
    """A valid snapshot uses relational semantics not modeled by this evaluator."""


class RowConstructionLimit(RelationError):
    """The explicit row encoding would exceed its construction budget."""


class DecimalAccumulatorLimit(RelationError):
    """Finite Decimal terms could overflow in an intermediate reduction."""
