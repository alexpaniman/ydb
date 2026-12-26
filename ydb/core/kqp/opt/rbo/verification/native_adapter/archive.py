"""Bounded structural decoder. Decoding a diagnostic archive is never a proof."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re


MAX_BYTES = 64 << 20
MAX_NODES = 65_536
MAX_REFERENCES = MAX_NODES * 8
MAX_DEPTH = 128
# Small plans seldom repeat enough wide rows to pay for a second scan.
_SHARE_TYPES_FROM = 128 << 10


class AdapterError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise AdapterError(message)


def keys(value, required, optional=()):
    if not isinstance(value, dict):
        raise AdapterError("expected object")
    actual = value.keys()
    if actual == required:
        return
    missing = set(required) - actual
    extra = (actual - required).difference(optional)
    if missing or extra:
        raise AdapterError(f"object fields differ: missing={sorted(missing)}, unknown={sorted(extra)}")


def uint(value):
    if type(value) is not int or value < 0:
        raise AdapterError("expected nonnegative integer")
    return value


def boolean(value):
    if type(value) is not bool:
        raise AdapterError("expected Boolean")
    return value


def string(value):
    if not isinstance(value, str):
        raise AdapterError("expected string")
    return value


def array(value):
    if not isinstance(value, list) or len(value) > MAX_NODES:
        raise AdapterError("invalid or oversized array")
    return value


_HEX = re.compile(r"[0-9a-f]*")


def _check_hex(value):
    """Validate opaque archive bytes without allocating a decoded copy."""
    string(value)
    if len(value) > MAX_BYTES or len(value) % 2 or not _HEX.fullmatch(value):
        raise AdapterError("expected lowercase byte hex")


def unhex(value, *, text=True):
    _check_hex(value)
    result = bytes.fromhex(value)
    if not text:
        return result
    try:
        return result.decode("utf-8")
    except UnicodeDecodeError as error:
        raise AdapterError("this adapter requires a UTF-8 name or callable") from error


def unique_map(items, key="id"):
    result = {}
    for item in array(items):
        require(isinstance(item, dict), "expected indexed object")
        name = string(item.get(key))
        require(name and name not in result, f"duplicate/empty {key}: {name!r}")
        result[name] = item
    return result


def _json_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        # Only walk the pairs a second time to name the first duplicate.
        seen = set()
        for key, _ in pairs:
            if key in seen:
                raise AdapterError(f"duplicate JSON key: {key}")
            seen.add(key)
        raise AdapterError("duplicate JSON key")
    return result


def _read_bytes(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "archive must be a regular file")
    size = path.stat().st_size
    require(size <= MAX_BYTES, "archive byte budget exceeded")
    with path.open("rb") as source:
        # A buffered read can reserve the full requested amount. Read one
        # extra byte to detect growth without reserving 64 MiB per file.
        data = source.read(size + 1)
    require(len(data) == size, "archive length changed during read")
    return data


def archive_digest(path):
    return hashlib.sha256(_read_bytes(path)).hexdigest()


def _invalid_constant(value):
    raise AdapterError(f"invalid JSON constant: {value}")


def _decode(data, *, parse_float=float):
    return json.loads(data, object_pairs_hook=_json_object, parse_constant=_invalid_constant, parse_float=parse_float)


class MemberChecks:
    """Reuse checks on identical struct members within a native comparison.

    Keys are complete JSON bytes. Values record the number of type nodes
    validated at each enclosing depth. Never keep a decoded plan or an
    object that a caller could mutate between reads.
    """

    MAX_ARRAYS = 1024
    MAX_BYTES = 2 << 20

    def __init__(self):
        self._counts: dict[bytes, dict[int, int]] = {}
        self._bytes = 0

    def _decode(self, payload):
        counts = self._counts.get(payload)
        if counts is not None:
            # The strict decoder already checked these exact bytes for
            # duplicate keys and invalid constants. Make a fresh list.
            return json.loads(payload), counts
        values = _decode(payload)
        counts = {}
        if len(self._counts) < self.MAX_ARRAYS and self._bytes + len(payload) <= self.MAX_BYTES:
            self._counts[payload] = counts
            self._bytes += len(payload)
        return values, counts


def _decode_readonly(data, checks=None, member_counts=None):
    """Share identical struct member arrays within one read-only native plan."""
    # The exporter repeats entire input schemas at many expression nodes.
    # Match only its compact UTF-8 spelling. Neither an existing number
    # nor a string in the input may supply one of our temporary tokens.
    prefix = b'"items":'
    start = prefix + b'[{"name_hex":'
    if not data.startswith(b'{"') or not 2 <= data.count(start) <= MAX_NODES or b'0e+' in data:
        return _decode(data)

    tokens = {}
    members = {}
    charges = {}
    chunks = []
    cursor = 0
    while (pos := data.find(start, cursor)) >= 0:
        pos += len(prefix)
        end = data.find(b']', pos)
        if end < 0:
            return _decode(data)
        payload = data[pos:end + 1]
        if payload not in tokens:
            # The first ']' is only a guess. An embedded ']' or a nested
            # array will fail standalone decoding. Use the original reader
            # in that case, also preserving its diagnostics on invalid JSON.
            try:
                if checks is None:
                    values = _decode(payload)
                else:
                    values, counts = checks._decode(payload)
                    charges[id(values)] = counts
            except (ValueError, RecursionError):
                return _decode(data)
            token = f"0e+{len(tokens)}"
            members[token] = values
            tokens[payload] = token.encode("ascii") + b" "
        chunks.extend((data[cursor:pos], tokens[payload]))
        cursor = end + 1
    chunks.append(data[cursor:])

    # The unescaped quote ending 'items' and the colon force a value
    # position in any valid document. The trailing space prevents suffix
    # digits from extending a token. parse_float receives the exact spelling.
    def restore(token):
        return members[token] if token in members else float(token)

    try:
        raw = _decode(b"".join(chunks), parse_float=restore)
    except (ValueError, RecursionError):
        return _decode(data)
    # Only the successful compressed parse contains these exact lists.
    # A fallback must validate all lists from its own independent parse.
    if member_counts is not None:
        member_counts.update(charges)
    return raw


def _read_document(path, share_types, checks, member_counts):
    data = _read_bytes(path)
    try:
        raw = (_decode_readonly(data, checks, member_counts)
               if share_types and len(data) >= _SHARE_TYPES_FROM else _decode(data))
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError) as error:
        raise AdapterError(f"invalid archive JSON: {error}") from error
    return raw, hashlib.sha256(data).hexdigest()


def load_json_artifact(path, *, share_types=False):
    return _read_document(path, share_types, None, None)


def load_archive(path, *, with_digest=False, share_types=False, checks=None):
    counts = {}
    raw, digest = _read_document(path, share_types, checks, counts)
    archive = NativeArchive(raw, _member_counts=counts)
    return (archive, digest) if with_digest else archive


# Wide row types repeat at each typed expression. Reuse the expected
# field sets while validating every annotation and counting every node.
_TYPE_FIELDS = frozenset({"kind", "text", "flags"})
_TYPE_SHAPES = {3: _TYPE_FIELDS | {"items"}, 5: _TYPE_FIELDS | {"item"}, 8: _TYPE_FIELDS | {"item"}}
_MEMBER_FIELDS = frozenset({"name_hex", "type"})
_EXPRESSION_FIELDS = frozenset({
    "id", "kind", "content_hex", "flags", "state", "type", "children", "has_result", "result",
    "position_aware", "has_side_effects", "cse_safe", "unordered_children", "dependency_scope",
    "constraints_available", "constraints_text_hex",
})
_ARGUMENT_FIELDS = _EXPRESSION_FIELDS | {"argument_index", "used_in_depends_on"}


class _GraphCheck:
    """Validate all components, including edges to already visited subgraphs."""

    def __init__(self, nodes):
        self.nodes = nodes
        self.heights = {}
        self.references = 0

    def run(self):
        for root in self.nodes:
            if root not in self.heights:
                self._height(root, 0)

    def _height(self, key, depth):
        # Zero marks the active path. A completed leaf has height one.
        height = self.heights.get(key)
        if height is not None:
            require(height != 0, "cyclic structural graph")
            return height
        # Bound recursion before descending. Check the full height on
        # return as a cached child can extend a longer path to this node.
        require(depth <= MAX_DEPTH, "structural graph depth budget exceeded")
        self.heights[key] = 0
        children = NativeArchive._edges(self.nodes[key])
        self.references += len(children)
        require(self.references <= MAX_REFERENCES, "structural reference budget exceeded")
        height = 1
        for child in children:
            height = max(height, 1 + self._height(child, depth + 1))
        require(height <= MAX_DEPTH + 1, "structural graph depth budget exceeded")
        self.heights[key] = height
        return height


class NativeArchive:
    def __init__(self, raw, *, _member_counts=None):
        keys(raw, {"format", "version", "observation", "root", "catalog", "catalog_complete",
                   "logical_complete", "operators", "expressions", "registry", "subplans",
                   "stage_graph_present", "stage_graph", "pg_syntax", "with_effects", "with_returning"},
             {"catalog_error", "unordered_result", "execution", "execution_error", "join_settings", "language_version"})
        require(raw["format"] == "ydb-rbo-native-structure" and type(raw["version"]) is int and raw["version"] == 1,
                "unsupported native archive format/version")
        require(raw["observation"] == "diagnostic_only", "native structures are diagnostic-only")
        for name in ("catalog_complete", "logical_complete", "stage_graph_present", "pg_syntax", "with_effects", "with_returning"):
            boolean(raw[name])
        if "language_version" in raw:
            require(uint(raw["language_version"]) < 1 << 32, "invalid YQL language version")
        if "unordered_result" in raw:
            boolean(raw["unordered_result"])
        if "execution" in raw:
            require(raw["stage_graph_present"] and not raw["logical_complete"] and "execution_error" not in raw,
                    "execution metadata requires a staged archive")
            keys(raw["execution"], {"graph", "reads"})
        self.raw = raw
        self.operators = unique_map(raw["operators"])
        self.expressions = unique_map(raw["expressions"])
        self.registry = unique_map(raw["registry"])
        require(string(raw["root"]) in self.operators, "missing root operator")
        self._type_nodes = 0
        self._member_counts = {} if _member_counts is None else _member_counts
        for item in self.registry.values():
            keys(item, {"id", "alias_hex", "column_hex"})
            require(re.fullmatch(r"0|[1-9][0-9]*", item["id"]) is not None, "IU ID must be canonical decimal")
            _check_hex(item["alias_hex"])
            _check_hex(item["column_hex"])
        for node in self.operators.values():
            keys(node, {"id", "kind", "native_kind", "complete", "type", "children", "fields",
                        "expressions", "stage_id", "physical_properties_present"}, {"unstaged_properties"})
            string(node["kind"])
            uint(node["native_kind"])
            boolean(node["complete"])
            boolean(node["physical_properties_present"])
            if node["stage_id"] is not None:
                uint(node["stage_id"])
            if "unstaged_properties" in node:
                require(node["stage_id"] is None and node["physical_properties_present"] and not node["complete"]
                        and isinstance(node["unstaged_properties"], dict) and node["unstaged_properties"],
                        "unstaged properties require an unassigned operator with physical properties")
            self._type(node["type"])
            require(isinstance(node["fields"], dict), "operator fields must be an object")
            for child in self._edges(node):
                require(string(child) in self.operators, "dangling operator child")
            roles = set()
            for expression in array(node["expressions"]):
                keys(expression, {"role", "root"})
                role = string(expression["role"])
                require(role not in roles, "duplicate expression role")
                roles.add(role)
                self._ref(expression["root"])
        if "join_settings" in raw:
            keys(raw["join_settings"], {"use_block_hash_join"})
            boolean(raw["join_settings"]["use_block_hash_join"])
            require(any(n["kind"] == "Join" and "join_algo" in n.get("unstaged_properties", {})
                        for n in self.operators.values()), "join settings require an unstaged join algorithm")
        for node in self.expressions.values():
            keys(node, _ARGUMENT_FIELDS if node.get("kind") == "Argument" else _EXPRESSION_FIELDS)
            require(node["kind"] in {"Atom", "Callable", "Lambda", "Argument", "Arguments", "List", "World"},
                    "unknown expression node kind")
            _check_hex(node["content_hex"])
            uint(node["flags"])
            uint(node["state"])
            self._type(node["type"])
            for flag in ("has_result", "position_aware", "has_side_effects", "cse_safe", "unordered_children", "constraints_available"):
                boolean(node[flag])
            require(node["has_result"] == (node["result"] is not None), "inconsistent result metadata")
            self._ref(node["result"])
            for child in array(node["children"]):
                self._ref(child, optional=False)
            scope = node["dependency_scope"]
            if scope is not None:
                keys(scope, {"outer", "inner"})
                self._ref(scope["outer"])
                self._ref(scope["inner"])
            for constraint in array(node["constraints_text_hex"]):
                _check_hex(constraint)
            require(node["constraints_available"] or not node["constraints_text_hex"], "constraints unavailable but supplied")
            if node["kind"] == "Argument":
                uint(node["argument_index"])
                boolean(node["used_in_depends_on"])
            if node["kind"] in {"Atom", "Argument", "World"}:
                require(not node["children"], "leaf expression has children")
        del self._member_counts
        _GraphCheck(self.operators).run()
        _GraphCheck(self.expressions).run()
        # Subplan bindings are validated against operator schemas during lowering.
        array(raw["subplans"])
        require(isinstance(raw["stage_graph"], dict), "stage_graph must be an object")

    def _ref(self, value, optional=True):
        require((optional and value is None) or isinstance(value, str) and value in self.expressions,
                "dangling expression reference")

    def _type(self, value, depth=0):
        if value is None:
            return
        self._type_nodes += 1
        require(depth <= 64 and self._type_nodes <= MAX_REFERENCES, "type depth/node budget exceeded")
        require(isinstance(value, dict), "invalid type annotation")
        kind = uint(value.get("kind"))
        keys(value, _TYPE_SHAPES.get(kind, _TYPE_FIELDS))
        uint(value["flags"])
        string(value["text"])
        if kind in {5, 8}:
            require(value["item"] is not None, "missing item type")
            self._type(value["item"], depth + 1)
        if kind == 3:
            self._members(array(value["items"]), depth)

    def _members(self, items, depth):
        # All lists stay live in self.raw throughout validation. Reuse
        # only an identical list at the same depth and charge every visit.
        counts = self._member_counts.setdefault(id(items), {})
        if depth in counts:
            self._type_nodes += counts[depth]
            require(self._type_nodes <= MAX_REFERENCES, "type depth/node budget exceeded")
            return
        initial = self._type_nodes
        for item in items:
            keys(item, _MEMBER_FIELDS)
            # Optimizer source/provenance expressions can retain repeated SQL
            # labels. Interpreted IU rows check uniqueness at scope binding.
            _check_hex(item["name_hex"])
            require(item["type"] is not None, "untyped struct member")
            self._type(item["type"], depth + 1)
        counts[depth] = self._type_nodes - initial

    @staticmethod
    def _edges(node):
        children = array(node["children"])
        if node["kind"] == "CBOTree" and node["complete"]:
            return [*children, node["fields"].get("tree_root")]
        if node.get("result") is not None:
            return [*children, node["result"]]
        return children

    def inspect(self):
        return {"status": "DIAGNOSTIC_ONLY", "logical_complete": self.raw["logical_complete"],
                "operators": dict(sorted(Counter(n["kind"] for n in self.operators.values()).items())),
                "callables": dict(sorted(Counter(unhex(n["content_hex"]) for n in self.expressions.values()
                                                 if n["kind"] == "Callable").items())),
                "incomplete_operators": [n["id"] for n in self.operators.values() if not n["complete"]],
                "note": "Structural completeness and inspection establish no equivalence."}
