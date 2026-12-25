"""Pin the explicit row model to a concrete solver witness for offline diagnostics."""

from .corpus import OfflineError


def bind_witness(problem, tables, parameters=None):
    """Prepare a restricted script for low-level diagnostic queries."""
    from rbo_verifier.errors import VerificationError
    from rbo_verifier.witness import bind_input

    try:
        bind_input(problem, tables, parameters)
    except VerificationError as error:
        raise OfflineError(str(error)) from error
