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


def _bounded_identity_discovery(root: Term) -> list[Term] | None:
    """Collect one quantifier scope while structural CSE stays bounded."""

    discovery: list[Term] = []
    seen: set[int] = set()
    pending = [root]
    while pending:
        term = pending.pop()
        identity = id(term)
        if identity in seen:
            continue
        seen.add(identity)
        discovery.append(term)
        if len(discovery) > _MAX_STRUCTURAL_CSE_SCOPE_NODES:
            return None
        if term.operation in {"forall", "exists"}:
            continue
        pending.extend(reversed(term.arguments))
    return discovery


def render_scope(root: Term, context: RenderContext) -> str:
    """Linearize shared terms without lifting bound expressions.

    Quantifier bodies start fresh scopes because their symbol names deliberately
    shadow global witness constants.  Within one bounded scope, structurally
    equal compound terms become let aliases; oversized scopes use the original
    identity-only sharing.  Dependency levels use nested, parallel-binding
    lets, so every alias is defined outside the aliases that refer to it.
    """

    identity_discovery = _bounded_identity_discovery(root)
    if identity_discovery is None:
        return _render_identity_scope(root, context)
    if context.progress:
        context.progress.advance(len(identity_discovery))

    # Give every exact structure a small scope-local identity.  Keys contain
    # only scalar metadata and already-computed child identities, so even deep
    # Terms with colliding cached hashes never trigger recursive equality here.
    # Quantifiers are opaque in their containing scope; their bodies are
    # independently interned by the nested render_scope call below.
    structural_ids: dict[int, int] = {}
    structures: dict[tuple[object, ...], int] = {}
    next_structural_id = 0
    pending_structure = [(root, False)]
    while pending_structure:
        term, expanded = pending_structure.pop()
        identity = id(term)
        if identity in structural_ids:
            continue
        if term.operation in {"forall", "exists"}:
            structural_ids[identity] = next_structural_id
            next_structural_id += 1
            continue
        if not expanded:
            pending_structure.append((term, True))
            pending_structure.extend(
                (argument, False)
                for argument in reversed(term.arguments)
                if id(argument) not in structural_ids
            )
            continue
        structure = (
            term.__class__,
            term.sort,
            term.operation,
            term.atom,
            tuple(structural_ids[id(argument)] for argument in term.arguments),
        )
        structural_id = structures.get(structure)
        if structural_id is None:
            structural_id = next_structural_id
            next_structural_id += 1
            structures[structure] = structural_id
        structural_ids[identity] = structural_id

    terms: dict[int, Term] = {}
    discovery: list[int] = []
    children: dict[int, tuple[int, ...]] = {}
    for term in identity_discovery:
        structural_id = structural_ids[id(term)]
        if structural_id in terms:
            continue
        terms[structural_id] = term
        discovery.append(structural_id)
        children[structural_id] = (
            ()
            if term.operation in {"forall", "exists"}
            else tuple(
                structural_ids[id(argument)]
                for argument in term.arguments
            )
        )

    references = {structural_id: 0 for structural_id in discovery}
    references[structural_ids[id(root)]] = 1
    for structural_id in discovery:
        for child in children[structural_id]:
            references[child] += 1
    candidates = {
        structural_id
        for structural_id in discovery
        if (
            references[structural_id] > 1
            and terms[structural_id].arguments
        )
    }
    if not candidates:
        return _render_unshared(root, context)

    levels: dict[int, int] = {}
    maximum_below: dict[int, int] = {}
    pending_levels = [(structural_ids[id(root)], False)]
    while pending_levels:
        structural_id, expanded = pending_levels.pop()
        if structural_id in maximum_below:
            continue
        if not expanded:
            pending_levels.append((structural_id, True))
            pending_levels.extend(
                (child, False)
                for child in reversed(children[structural_id])
                if child not in maximum_below
            )
            continue
        child_level = max(
            (maximum_below[child] for child in children[structural_id]),
            default=0,
        )
        if structural_id in candidates:
            levels[structural_id] = child_level + 1
            child_level += 1
        maximum_below[structural_id] = child_level

    by_level: dict[int, list[int]] = {}
    for structural_id in discovery:
        if structural_id in candidates:
            by_level.setdefault(levels[structural_id], []).append(
                structural_id
            )
    aliases = {
        structural_id: context.fresh_alias()
        for level in sorted(by_level)
        for structural_id in by_level[level]
    }
    body = _render_term(root, context, aliases, structural_ids)
    # Build wrappers separately instead of repeatedly copying the growing body.
    prefixes = []
    for level in sorted(by_level, reverse=True):
        rendered_bindings = []
        for structural_id in by_level[level]:
            definition = _render_term(
                terms[structural_id],
                context,
                aliases,
                structural_ids,
                structural_id,
            )
            rendered_bindings.append(
                f"({aliases[structural_id]} {definition})"
            )
        bindings = " ".join(rendered_bindings)
        prefixes.append(f"(let ({bindings}) ")
    return "".join([*reversed(prefixes), body, ")" * len(prefixes)])


def _render_identity_scope(root: Term, context: RenderContext) -> str:
    """Render one oversized scope with the original identity-only sharing."""

    # Only repeated compound terms need aliases. Keep first-visit order for
    # deterministic names, marking repeats in place without counting edges.
    seen: dict[int, Term | None] = {}
    pending = [root]
    while pending:
        term = pending.pop()
        if not term.arguments:
            continue
        identity = id(term)
        if identity in seen:
            seen[identity] = term
            continue
        seen[identity] = None
        if context.progress and len(seen) % _CHECK_INTERVAL == 0:
            context.progress.check()
        if term.operation in {"forall", "exists"}:
            continue
        pending.extend(reversed(term.arguments))
    shared = {identity: term for identity, term in seen.items() if term is not None}
    del seen
    if not shared:
        return _render_unshared(root, context)

    maximum_below: dict[int, int] = {}
    pending_levels = [(root, False)]
    while pending_levels:
        term, expanded = pending_levels.pop()
        identity = id(term)
        if identity in maximum_below:
            continue
        if not expanded:
            pending_levels.append((term, True))
            if term.operation not in {"forall", "exists"}:
                pending_levels.extend(
                    (argument, False)
                    for argument in reversed(term.arguments)
                    if argument.arguments and id(argument) not in maximum_below
                )
            continue
        child_level = 0
        if term.operation not in {"forall", "exists"}:
            child_level = max(
                (
                    maximum_below[id(argument)]
                    for argument in term.arguments
                    if argument.arguments
                ),
                default=0,
            )
        if identity in shared:
            child_level += 1
        maximum_below[identity] = child_level
        if context.progress and len(maximum_below) % _CHECK_INTERVAL == 0:
            context.progress.check()

    by_level: dict[int, list[Term]] = {}
    for identity, term in shared.items():
        by_level.setdefault(maximum_below[identity], []).append(term)
    del maximum_below, shared
    aliases = {
        id(term): context.fresh_alias()
        for level in sorted(by_level)
        for term in by_level[level]
    }
    body = _render_term(root, context, aliases)
    prefixes = []
    for level in sorted(by_level, reverse=True):
        rendered_bindings = []
        for term in by_level[level]:
            identity = id(term)
            definition = _render_term(
                term,
                context,
                aliases,
                defining=identity,
            )
            rendered_bindings.append(
                f"({aliases[identity]} {definition})"
            )
        bindings = " ".join(rendered_bindings)
        prefixes.append(f"(let ({bindings}) ")
    return "".join([*reversed(prefixes), body, ")" * len(prefixes)])


def _render_unshared(term: Term, context: RenderContext) -> str:
    """Render without aliases while giving nested quantifiers their own DAG scope."""

    return _render_term(term, context, {})


def _render_term(
    root: Term,
    context: RenderContext,
    aliases: dict[int, str],
    structural_ids: dict[int, int] | None = None,
    defining: int | None = None,
) -> str:
    """Render one scope with an explicit stack and optional let aliases."""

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
            bypass = defining
            first = False
        else:
            pieces.append(" ")
            bypass = None
        render_id = (
            id(item)
            if structural_ids is None
            else structural_ids[id(item)]
        )
        alias = aliases.get(render_id)
        if alias is not None and render_id != bypass:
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
