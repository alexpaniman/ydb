"""Validate and bind one decoded verifier database for diagnostic tracing."""

from __future__ import annotations

from typing import Any

from ..rbo_verifier.errors import VerificationError
from ..rbo_verifier.problem import Problem
from ..rbo_verifier.witness import bind_input
from .plan import InspectionError


class InvalidWitness(InspectionError):
    """A saved solver database cannot be bound to this obligation."""


def bind_witness(
    problem: Problem,
    value: Any,
) -> dict[str, list[dict[str, Any]]]:
    """Constrain an inspector obligation to one decoded input database.

    A verifier witness intentionally omits absent slots and the payload under a
    SQL NULL. Base tables are bags, so present rows are placed densely in the
    first slots; remaining slots are fixed absent. Routing, opaque functions,
    and plan choices remain free for reconstructing an execution of those rows.
    """

    if problem.parameters or problem.list_parameters:
        raise InvalidWitness(
            "UNSUPPORTED_PARAMETER_REPLAY: a table-only witness cannot fix query parameter values"
        )
    try:
        return bind_input(problem, value)
    except VerificationError as error:
        raise InvalidWitness(str(error)) from error
