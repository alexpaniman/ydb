"""Checked fragments of default RE2 and compiled LIKE for exact literal facts.

Do not evaluate a captured pattern using Python's regex engine. Among other
differences, RE2's default $ means end of input even after a final newline.
"""

from dataclasses import dataclass
from functools import lru_cache
import re


OPERATIONS = ("Re2.Grep", "Re2.Match")
LIKE_PATTERN = r"[a-zA-Z0-9%_ ():-]{1,4096}"
_META = r"\.^$*+?()[]{}|"


def unbalanced_groups(pattern: str) -> bool:
    """Prove a syntax error only where every parenthesis is a group boundary."""
    if not re.fullmatch(r"[a-zA-Z0-9 _()]{1,256}", pattern):
        return False
    depth = 0
    for token in pattern:
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
            if depth < 0:
                return True
    return depth != 0


@dataclass(frozen=True)
class _Atom:
    characters: str
    exclude: bool
    repeat: str


@dataclass(frozen=True)
class Pattern:
    start: bool
    end: bool
    ascii: bool
    atoms: tuple[_Atom, ...]

    def matches(self, data: bytes, *, full: bool) -> bool:
        # ExtractOptions uses Latin-1 for an ASCII pattern, including
        # on Utf8 input. Every known string atom is valid UTF-8.
        text = data.decode("latin1" if self.ascii else "utf-8")
        # Positions reachable after each atom. Repetitions propagate
        # left to right with no recursive search or backtracking.
        reachable = {0} if self.start or full else set(range(len(text) + 1))
        for atom in self.atoms:
            ends = set()
            for i, char in enumerate(text):
                if i in reachable or (atom.repeat in ("+", "*") and i in ends):
                    if (char in atom.characters) != atom.exclude:
                        ends.add(i + 1)
            if atom.repeat in ("?", "*"):
                ends.update(reachable)
            if not ends:
                return False
            reachable = ends
        return len(text) in reachable if self.end or full else bool(reachable)

    def example(self) -> str:
        """One short search hint. It cannot establish a verdict."""
        # Negated ASCII alphanumeric classes and dot both admit a space.
        return "".join(" " if a.exclude else a.characters[0] for a in self.atoms if a.repeat not in ("?", "*"))


@lru_cache(maxsize=256)
def parse(pattern: str) -> Pattern | None:
    """Admit only bounded, unambiguous RE2 syntax that cannot fail compilation."""
    if len(pattern) > 256:
        return None
    start = pattern.startswith("^")
    end = False
    atoms = []
    pos = int(start)
    while pos < len(pattern):
        chars = pattern[pos]
        pos += 1
        exclude = False
        if chars == "$" and pos == len(pattern):
            end = True
            break
        if chars == ".":
            chars, exclude = "\n", True
        elif chars == "\\":
            if pos == len(pattern) or pattern[pos] not in _META:
                return None
            chars = pattern[pos]
            pos += 1
        elif chars == "[":
            close = pattern.find("]", pos)
            if close < 0:
                return None
            exclude = pattern[pos] == "^"
            chars = pattern[pos + int(exclude):close]
            if not chars.isascii():
                return None
            if len(chars) == 3 and chars[1] == "-" and chars[0] <= chars[2] and (chars[0] + chars[2]).isalnum():
                chars = "".join(map(chr, range(ord(chars[0]), ord(chars[2]) + 1)))
            elif not chars.isalnum():
                return None
            pos = close + 1
        elif chars in _META:
            return None
        repeat = ""
        if pos < len(pattern) and pattern[pos] in "*+?":
            repeat = pattern[pos]
            pos += 1
        atoms.append(_Atom(chars, exclude, repeat))
    return Pattern(start, end, pattern.isascii(), tuple(atoms))


def parse_like(pattern: str) -> Pattern | None:
    """Translate a short no-escape LIKE pattern for printable ASCII inputs.

    PatternFromLike quotes metacharacters, expands % and _, and enables
    dot-all. On this input domain no newline can distinguish the dot modes.
    """
    if len(pattern) > 128 or not re.fullmatch(LIKE_PATTERN, pattern):
        return None
    escaped = pattern.replace("(", r"\(").replace(")", r"\)")
    return parse(escaped.replace("%", ".*").replace("_", "."))
