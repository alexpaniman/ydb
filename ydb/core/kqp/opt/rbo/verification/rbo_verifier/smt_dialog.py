"""Send a prepared SMT-LIB projection only after the solver reports SAT.

The status line controls which bytes to send next. It never authorizes
a result. Return the complete transcript for the normal protocol checks,
including diagnostics and the process exit status.
"""

import os
import select
import selectors
import subprocess
import time

from .errors import SolverError


def _check(child, pending: memoryview, remaining) -> bytes:
    """Wait for one line without blocking on input or diagnostic pipes."""
    response = bytearray()
    with selectors.DefaultSelector() as streams:
        streams.register(child.stdin, selectors.EVENT_WRITE)
        streams.register(child.stdout, selectors.EVENT_READ)
        streams.register(child.stderr, selectors.EVENT_READ)
        while True:
            for event, _ in streams.select(remaining()):
                pipe = event.fileobj
                if pipe is child.stdin:
                    # A writable pipe guarantees this much space. In
                    # particular an early parse error cannot deadlock us.
                    written = os.write(event.fd, pending[:select.PIPE_BUF])
                    pending = pending[written:]
                    if not pending:
                        streams.unregister(pipe)
                    continue
                chunk = os.read(event.fd, 4096)
                if pipe is child.stderr:
                    if chunk.strip():
                        raise SolverError(f"solver diagnostic during check: {chunk!r}")
                    if not chunk:
                        streams.unregister(pipe)
                    continue
                response.extend(chunk)
                if not chunk or len(response) > 4096:
                    raise SolverError(f"missing or invalid solver status line: {response[:256]!r}")
                if b"\n" in response:
                    if pending:
                        raise SolverError("solver replied before receiving the full check")
                    if response.strip() not in (b"sat", b"unsat", b"unknown"):
                        raise SolverError(f"unexpected solver status: {response[:256]!r}")
                    return bytes(response)


def run(command, formula: str, timeout: float) -> subprocess.CompletedProcess[str]:
    """Run one check followed, on SAT only, by read-only model requests."""
    deadline = time.monotonic() + timeout

    def remaining():
        seconds = deadline - time.monotonic()
        if seconds <= 0:
            raise subprocess.TimeoutExpired(command, timeout)
        return seconds

    data = formula.encode()
    marker = b"(check-sat)\n"
    split = data.find(marker) + len(marker)
    if split <= len(marker) or split == len(data) or data.find(marker, split) >= 0:
        raise SolverError("interactive model read requires one check and one projection")
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as child:
        try:
            status = _check(child, memoryview(data)[:split], remaining)
            request = data[split:] if status.strip() == b"sat" else b""
            output, errors = child.communicate(request, timeout=remaining())
        except BaseException:
            child.kill()
            raise
    return subprocess.CompletedProcess(command, child.returncode, (status + output).decode(), errors.decode())
