"""Limit construction time independently of the solver process budget.

The POSIX interval timer is process-wide. Only the main thread can borrow
an idle timer. Restore the caller's handler on every exit. Solver processes
have a separate budget in smt_process.SolverBudget.
"""

import signal
import threading
from contextlib import contextmanager


class ConstructionTimeout(Exception):
    """The interrupted construction supplies no proof."""


class DeadlineUnavailable(Exception):
    """A requested alarm would interfere with its caller."""


@contextmanager
def construction_deadline(timeout_ms: int | None):
    """Interrupt a bounded construction, leaving the caller's timer untouched."""
    if timeout_ms is None:
        yield
        return
    if type(timeout_ms) is not int or timeout_ms <= 0:
        raise DeadlineUnavailable("construction timeout must be a positive integer")
    if not all(hasattr(signal, name) for name in ("SIGALRM", "ITIMER_REAL", "setitimer", "getitimer")):
        raise DeadlineUnavailable("construction deadline requires POSIX interval timers")
    if threading.current_thread() is not threading.main_thread():
        raise DeadlineUnavailable("construction deadline requires the main thread")
    if any(signal.getitimer(signal.ITIMER_REAL)):
        raise DeadlineUnavailable("construction deadline cannot replace an active interval timer")
    previous = signal.getsignal(signal.SIGALRM)
    if previous is None:
        raise DeadlineUnavailable("construction deadline cannot restore a native signal handler")

    def expired(signum, frame):
        raise ConstructionTimeout(f"construction deadline exceeded ({timeout_ms} ms)")

    signal.signal(signal.SIGALRM, expired)
    try:
        try:
            signal.setitimer(signal.ITIMER_REAL, timeout_ms / 1000)
        except (OverflowError, OSError, ValueError) as error:
            raise DeadlineUnavailable("cannot set the requested construction deadline") from error
        try:
            yield
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    finally:
        signal.signal(signal.SIGALRM, previous)
