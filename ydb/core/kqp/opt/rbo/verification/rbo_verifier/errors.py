"""Failures shared by admission, symbolic evaluation and solver clients."""


class VerificationError(ValueError):
    """The requested comparison cannot be verified under its stated contract."""


class SchemaMismatch(VerificationError):
    """The two plans have observably different root result schemas."""


class ObservationSchemaMismatch(VerificationError):
    """The pair agrees on its schema but an earlier event changed it."""


class SolverError(RuntimeError):
    """The solver protocol failed. There is no verdict."""


class RelationError(ValueError):
    """A valid snapshot uses relational semantics not modeled by this evaluator."""


class RowConstructionLimit(RelationError):
    """The explicit row encoding would exceed its construction budget."""


class DecimalAccumulatorLimit(RelationError):
    """Finite Decimal terms could overflow in an intermediate reduction."""
