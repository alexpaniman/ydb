"""Retain only checks made by a successful candidate, in dependency order."""

from __future__ import annotations

from dataclasses import dataclass

from .errors import VerificationError


@dataclass(frozen=True, slots=True)
class Step:
    """One successful check. Do not retain steps from abandoned alternatives."""

    rule: str
    children: tuple[Step, ...] = ()
    facts: tuple[tuple[str, str | int | bool | tuple[str, ...]], ...] = ()

    def __post_init__(self):
        if not self.rule or not isinstance(self.rule, str):
            raise VerificationError("a proof step needs a rule")
        if type(self.children) is not tuple or not all(isinstance(s, Step) for s in self.children):
            raise VerificationError("a proof step needs immutable child checks")
        if (type(self.facts) is not tuple or len(dict(self.facts)) != len(self.facts)
                or any(type(item) is not tuple or not isinstance(item[0], str) or not item[0]
                       or not (type(item[1]) in (str, int, bool)
                               or type(item[1]) is tuple and all(isinstance(v, str) for v in item[1]))
                       for item in self.facts)):
            raise VerificationError("a proof step needs named immutable facts")

    def to_json(self) -> dict:
        record = {"rule": self.rule}
        if self.facts:
            record["facts"] = {k: list(v) if type(v) is tuple else v for k, v in self.facts}
        if self.children:
            record["children"] = [s.to_json() for s in self.children]
        return record


def step(rule: str, children: tuple[Step, ...] = (), **facts) -> Step:
    return Step(rule, children, tuple(facts.items()))
