"""Checked bytecode for multi-case replay. Each case gets a fresh process.

The coordinator prepares an empty, run-private cache once. Importing with -B
and checked hashes makes stale modules fall back to source without updating
the cache. A recorded command also works after the cache has been deleted.
"""

from contextlib import contextmanager, nullcontext
import os
from pathlib import Path
import py_compile
import subprocess
import sys
import tempfile

from .corpus import OfflineError


def command(cache: Path, *, native: bool = True) -> list[str]:
    return [sys.executable, "-B", "--check-hash-based-pycs", "always",
            "-X", f"pycache_prefix={cache}", "-m", "offline.cached_native" if native else "rbo_verifier"]


def replay_cache(verifier_root: Path, count: int, shared: Path | None):
    """Only share bytecode within this source tree. The creator owns cleanup."""
    if verifier_root != Path(__file__).resolve().parents[1]:
        return nullcontext(None)
    if shared is not None:
        return nullcontext(shared)
    return sweep_cache(count)


@contextmanager
def sweep_cache(count: int):
    """Amortize imports across the sweep, including all its shards."""
    if count < 8:
        yield None
        return
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(prefix="rbo-sweep-") as directory:
        cache = Path(directory).resolve()
        result = subprocess.run(
            [*command(cache), "--prepare"], cwd=root,
            env={**os.environ, "PYTHONPATH": str(root)}, capture_output=True,
        )
        if result.returncode:
            raise OfflineError(f"cannot prepare sweep imports: {result.stderr[-512:]!r}")
        yield cache


def _prepare():
    # The same entry point imports the adapter and its dependencies in both
    # modes. Include lazily loaded proof modules in the cache as well.
    from rbo_verifier import cli  # noqa: F401

    root = Path(__file__).resolve().parents[1]
    sources = {path for package in ("offline", "native_adapter", "rbo_verifier")
               for path in (root / package).glob("*.py")}
    for module in tuple(sys.modules.values()):
        origin = getattr(module, "__file__", None)
        if origin and origin.endswith(".py") and Path(origin).is_file():
            sources.add(Path(origin).resolve())
    for source in sorted(sources):
        py_compile.compile(str(source), doraise=True, invalidation_mode=py_compile.PycInvalidationMode.CHECKED_HASH)


if __name__ == "__main__":
    from native_adapter.cli import main

    if sys.argv[1:] == ["--prepare"] and sys.pycache_prefix:
        _prepare()
    else:
        raise SystemExit(main())
