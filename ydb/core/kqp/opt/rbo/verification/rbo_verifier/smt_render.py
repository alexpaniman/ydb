"""Render one SMT term graph at a time, keeping quantifier bindings local.

Only immutable, complete quantifier bodies can cross between requests.
A local let must avoid names used anywhere inside its body, including in
a cached scope. Alias order depends on traversal order, never on a hash.
"""

from __future__ import annotations

import sys
from collections import OrderedDict
from dataclasses import dataclass
from typing import TYPE_CHECKING, Callable, Iterable

if TYPE_CHECKING:
    from .smt import Term


# Keep structural interning bounded; larger scopes retain exact identity sharing.
_MAX_STRUCTURAL_CSE_SCOPE_NODES = 16_384
# Quantifier bodies are closed rendering scopes, reusable across obligations.
_MAX_RENDERED_SCOPE_BYTES = 128 * 1024 * 1024
_MAX_RENDERED_SCOPE_ENTRIES = 4096
_CHECK_INTERVAL = 8192


@dataclass(slots=True)
class Progress:
    """One cancellation check shared by all scopes of a solver request.

    Walks of a large graph report in chunks. Many small quantified bodies
    can also be expensive, even when each one fits in the scope cache.
    The callback can stop rendering. It never picks terms or bindings.
    """

    check: Callable[[], None]
    work: int = 0

    def advance(self, nodes: int) -> None:
        self.work += nodes
        if self.work >= _CHECK_INTERVAL:
            self.check()
            self.work = 0


class ScopeCache:
    """Bounded identity cache of independently hygienic quantifier bodies."""

    def __init__(self) -> None:
        self.entries: OrderedDict[int, tuple[Term, str, frozenset[str], int]] = OrderedDict()
        self.bytes = 0

    def source_names(self, root: Term) -> frozenset[str] | None:
        cached = self.entries.get(id(root))
        return cached[2] if cached is not None and cached[0] is root else None

    def render(self, root: Term, progress: Progress | None = None) -> str:
        identity = id(root)
        cached = self.entries.get(identity)
        if cached is not None and cached[0] is root:
            self.entries.move_to_end(identity)
            return cached[1]
        # No containing-scope aliases are visible to the body renderer. Reserve
        # every source symbol/function used below this root before allocating
        # local lets, including names shadowed by nested quantifier binders.
        context = RenderContext((), self, progress)
        context.reserve((root,))
        source_names = frozenset(context.reserved)
        rendered = render_scope(root, context)
        size = (sys.getsizeof(rendered) + sys.getsizeof(source_names)
                + sum(sys.getsizeof(name) for name in source_names))
        if size <= _MAX_RENDERED_SCOPE_BYTES and _MAX_RENDERED_SCOPE_ENTRIES > 0:
            while self.entries and (
                self.bytes + size > _MAX_RENDERED_SCOPE_BYTES
                or len(self.entries) >= _MAX_RENDERED_SCOPE_ENTRIES
            ):
                _, removed = self.entries.popitem(last=False)
                self.bytes -= removed[3]
            # Keep the immutable root alive: identity reuse must never produce
            # a cache hit for a different term.
            self.entries[identity] = (root, rendered, source_names, size)
            self.bytes += size
        return rendered


class RenderContext:
    """Allocate hygienic aliases across all scopes in one rendered script."""

    def __init__(self, reserved: Iterable[str], scope_cache: ScopeCache | None = None,
                 progress: Progress | None = None) -> None:
        self.scope_cache = scope_cache
        self.progress = progress
        self.reserved = set(reserved)
        self.next_alias = 0

    def reserve(self, roots: Iterable[Term]) -> int:
        """Reserve names once across the complete shared assertion DAG."""
        pending = list(roots)
        seen: set[int] = set()
        while pending:
            term = pending.pop()
            identity = id(term)
            if identity in seen:
                continue
            seen.add(identity)
            if self.progress and len(seen) % _CHECK_INTERVAL == 0:
                self.progress.check()
            cached_names = (self.scope_cache.source_names(term)
                            if self.scope_cache is not None else None)
            if cached_names is not None:
                # Outer lets must also avoid every free name in
                # a cached body. Reuse its complete source-name
                # set instead of walking the immutable DAG again.
                self.reserved.update(cached_names)
                continue
            self.reserved.add(term.operation)
            if term.operation == "symbol":
                assert isinstance(term.atom, str)
                self.reserved.add(term.atom)
            pending.extend(term.arguments)
        return len(seen)

    def fresh_alias(self) -> str:
        while True:
            name = f"rbo_let_{self.next_alias}"
            self.next_alias += 1
            if name not in self.reserved:
                self.reserved.add(name)
                return name


def _structural_ids(root: Term, progress: Progress | None) -> dict[int, int] | None:
    """Intern equal structures in a bounded scope, falling back to object identity.

    Visit children first so the key is shallow even for a very deep expression.
    Count on entry so a deep path cannot bypass the cap until its first leaf.
    Quantifiers are opaque here. Their bodies are separate scopes.
    """
    identities: dict[int, int] = {}
    structures: dict[tuple[object, ...], int] = {}
    pending = [(root, False)]
    count = 0
    while pending:
        term, expanded = pending.pop()
        identity = id(term)
        if identity in identities:
            continue
        if not expanded:
            count += 1
            if count > _MAX_STRUCTURAL_CSE_SCOPE_NODES:
                return None
            if term.operation in {"forall", "exists"}:
                identities[identity] = identity
                continue
            if term.arguments:
                pending.append((term, True))
                pending.extend((child, False) for child in reversed(term.arguments) if id(child) not in identities)
                continue
        key = (term.__class__, term.sort, term.operation, term.atom,
               tuple(identities[id(child)] for child in term.arguments))
        identities[identity] = structures.setdefault(key, identity)
    if progress:
        progress.advance(count)
    return identities


def _binding_groups(root: Term, identify: Callable[[Term], int],
                    progress: Progress | None) -> list[list[Term]]:
    """Collect let bindings in dependency levels, breaking ties by first discovery."""
    # Visit a distinct parent only once. If it occurs again, its alias
    # already shares all of its children. Quantifier bodies get a new scope.
    seen: dict[int, Term | None] = {}
    postorder: list[Term] = []
    pending = [(root, False)]
    while pending:
        term, expanded = pending.pop()
        if expanded:
            postorder.append(term)
            continue
        key = identify(term)
        if key in seen:
            seen[key] = term
            continue
        seen[key] = None
        if progress and len(seen) % _CHECK_INTERVAL == 0:
            progress.check()
        if term.operation in {"forall", "exists"}:
            postorder.append(term)
            continue
        pending.append((term, True))
        for child in reversed(term.arguments):
            if child.arguments:
                pending.append((child, False))

    shared = {key: term for key, term in seen.items() if term is not None}
    if not shared:
        return []
    del seen
    # A binding must be outside every binding which uses it. Its level
    # is one more than the highest binding it depends on.
    levels: dict[int, int] = {}
    for term in postorder:
        key = identify(term)
        depth = 0
        if term.operation not in {"forall", "exists"}:
            for child in term.arguments:
                if child.arguments:
                    depth = max(depth, levels[identify(child)])
        levels[key] = depth + (key in shared)
        if progress and len(levels) % _CHECK_INTERVAL == 0:
            progress.check()

    by_level: dict[int, list[Term]] = {}
    for key, term in shared.items():
        by_level.setdefault(levels[key], []).append(term)
    return [by_level[level] for level in sorted(by_level)]


def _identifier(identities: dict[int, int] | None) -> Callable[[Term], int]:
    if identities is None:
        return id
    return lambda term: identities[id(term)]


def render_scope(root: Term, context: RenderContext) -> str:
    """Render one scope with the same binding rules for both sharing strategies."""
    identify = _identifier(_structural_ids(root, context.progress))
    groups = _binding_groups(root, identify, context.progress)
    aliases = {identify(term): context.fresh_alias() for group in groups for term in group}
    body = _render_term(root, context, aliases, identify)
    if not groups:
        return body

    # Render from the body outward so nested quantifier names stay stable.
    # Join the wrappers once to avoid copying a growing expression per level.
    prefixes = []
    for group in reversed(groups):
        rendered = []
        for term in group:
            alias = aliases[identify(term)]
            definition = _render_term(term, context, aliases, identify)
            rendered.append(f"({alias} {definition})")
        prefixes.append(f"(let ({' '.join(rendered)}) ")
    return "".join([*reversed(prefixes), body, ")" * len(groups)])


def _render_term(
    root: Term,
    context: RenderContext,
    aliases: dict[int, str],
    identify: Callable[[Term], int],
) -> str:
    """Render the root itself. Only its children can use aliases."""

    pieces: list[str] = []
    pending: list[Term | str] = [root]
    next_check = _CHECK_INTERVAL
    first = True
    while pending:
        item = pending.pop()
        if context.progress and len(pieces) >= next_check:
            context.progress.check()
            next_check += _CHECK_INTERVAL
        if isinstance(item, str):
            pieces.append(item)
            continue

        if first:
            first = False
        else:
            pieces.append(" ")
            if aliases and (alias := aliases.get(identify(item))) is not None:
                pieces.append(alias)
                continue
        if item.operation == "symbol":
            assert isinstance(item.atom, str)
            pieces.append(item.atom)
            continue
        if item.operation == "bool":
            pieces.append("true" if item.atom else "false")
            continue
        if item.operation == "int":
            assert isinstance(item.atom, int)
            pieces.append(
                str(item.atom) if item.atom >= 0 else f"(- {-item.atom})"
            )
            continue
        if item.operation in {"forall", "exists"}:
            variables = item.arguments[:-1]
            body = item.arguments[-1]
            bindings = " ".join(
                f"({variable.render()} {variable.sort})"
                for variable in variables
            )
            rendered_body = (context.scope_cache.render(body, context.progress) if context.scope_cache is not None
                             else render_scope(body, context))
            # Keep cached bodies as pieces until the final join; they may be large.
            pieces.extend((f"({item.operation} ({bindings}) ", rendered_body, ")"))
            continue
        if not item.arguments:
            pieces.append(item.operation)
            continue

        pieces.append(f"({item.operation}")
        pending.append(")")
        pending.extend(reversed(item.arguments))
    return "".join(pieces)
