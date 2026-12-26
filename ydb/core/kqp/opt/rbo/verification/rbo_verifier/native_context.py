"""Tie a trusted native check to one ordered pair of loaded archives.

The adapter sees expression details absent from the lowered snapshots. A
proof applies only to the inputs the adapter checked. The public method
code is for reporting and does not carry evidence.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable

from .errors import VerificationError
from .ir import Snapshot
from .methods import Method


@dataclass(frozen=True, slots=True)
class ArchiveProof:
    """Evidence from the adapter over the ordered hashes it actually checked."""

    method: Method
    before_digest: str
    after_digest: str

    def __post_init__(self):
        if self.method not in (Method.ARCHIVE_IDENTITY, Method.NATIVE_EXPRESSION):
            raise VerificationError("unexpected native archive proof method")
        if not all(isinstance(d, str) and d for d in (self.before_digest, self.after_digest)):
            raise VerificationError("a native proof needs both archive hashes")
        if self.method is Method.ARCHIVE_IDENTITY and self.before_digest != self.after_digest:
            raise VerificationError("archive identity requires equal hashes")


@dataclass(frozen=True, slots=True)
class NativeContextCheck:
    """Run the expensive check lazily and only on its original inputs."""

    before: Snapshot
    after: Snapshot
    before_digest: str
    after_digest: str
    check: Callable[[], ArchiveProof | None]

    def require_pair(self, before: Snapshot, after: Snapshot) -> None:
        # Distinct archives can lower to equal IR. Check object identity
        # before admission can normalize either peer to a new snapshot.
        if self.before is not before or self.after is not after:
            raise VerificationError("native context check belongs to different snapshots")

    def __call__(self) -> Method | None:
        proof = self.check()
        if proof is None:
            return None
        if not isinstance(proof, ArchiveProof):
            raise VerificationError("native context check needs an ArchiveProof")
        if (proof.before_digest, proof.after_digest) != (self.before_digest, self.after_digest):
            raise VerificationError("native proof applies to different archive bytes")
        if self.before_digest == self.after_digest and self.before != self.after:
            raise VerificationError("identical archives produced different snapshots")
        return proof.method
