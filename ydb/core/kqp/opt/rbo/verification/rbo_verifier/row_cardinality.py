"""Upper bounds used by the logical equality proof.

One RowCardinality belongs to one traversal of one plan. A factor denotes
an occurrence of a scan, group or other bag. Fields and predicates are
interned expressions. A field can occur in several bags with different
filters. Apply filter facts only to rows that require those predicates.

The three questions are distinct. How many rows can a bag contain?
How many can share a given tuple? How many different groups can it form?
A per-key cap limits the second quantity even if the first is large.
"""

from collections import defaultdict
from dataclasses import dataclass, field, replace
from math import prod

from .ir import Aggregate, Filter, Project
from .predicate_facts import PredicateFacts


def grouping_subset(nodes, root, columns):
    """Trace a fixed tuple to part of a GROUP BY through row-local copies.

    Filters can only drop groups. A projection may hide or duplicate keys,
    so require a direct source for every field in the requested tuple.
    """
    node = nodes[root]
    fields = frozenset(columns)
    while isinstance(node, (Project, Filter)):
        if isinstance(node, Project):
            aliases = {c.output: c.expression.column for c in node.columns if c.expression.kind == "column"}
            if node.logical_window or not fields <= aliases.keys():
                return None, ()
            fields = frozenset(aliases[k] for k in fields)
        node = nodes[node.input]
    if isinstance(node, Aggregate) and not node.distinct_all and fields < set(node.keys):
        return node.id, fields
    return None, ()


def _product_row_bound(source, unique_keys, owners, equalities, factor_bounds):
    # For a fixed row of the seed table, an ordinary equality on every
    # component of a unique key admits at most one matching row. Follow
    # these dependencies through a star or chain of inner equijoins.
    if not 2 <= len(source.factors) <= 64 or not source.predicates:
        return source.max_rows
    links = defaultdict(set)
    for predicate in source.predicates:
        if predicate in equalities:
            a, b = equalities[predicate]
            if a in owners and b in owners and owners[a][1] == owners[b][1]:
                links[a].add(owners[b][0])
                links[b].add(owners[a][0])
    if not links:
        return source.max_rows
    # Fix one row per seed. A complete UNIQUE key determined by those rows
    # determines at most one matching row of its table. Recompute the closure
    # after each removal so cyclic dependencies cannot remove their last seed.
    seeds = set(source.factors)
    determinants = {}
    for factor in seeds:
        keys = [tuple(links[field] for field in key) for key in unique_keys.get(factor, ())]
        complete = [key for key in keys if all(key)]
        if complete:
            determinants[factor] = complete

    # Eliminate expensive dimensions first; for equal bounds prefer simple
    # keys, retaining fact rows which can determine several other tables.
    def priority(factor):
        return -factor_bounds.get(factor, source.max_rows), min(map(len, determinants[factor])), factor

    for candidate in sorted(determinants, key=priority):
        known = seeds - {candidate}
        while candidate not in known:
            more = {f for f in determinants.keys() - known if any(
                all(origins & known for origins in key) for key in determinants[f]
            )}
            if not more:
                break
            known.update(more)
        if candidate in known:
            seeds.remove(candidate)
    return min(source.max_rows, prod(factor_bounds.get(f, source.max_rows) for f in seeds))


@dataclass(slots=True)
class RowCardinality:
    conditions: PredicateFacts
    before_evaluation: bool

    # A nullable SQL unique key may admit repeated NULLs. A key limit
    # stores that policy alongside the columns and maximum multiplicity.
    unique_keys: dict[int, dict[tuple[int, ...], bool]] = field(default_factory=dict)
    factor_key_limits: dict[int, list[tuple[frozenset[int], bool, int]]] = field(default_factory=dict)
    factor_bounds: dict[int, int] = field(default_factory=dict)
    factor_fields: dict[int, tuple[int, ...]] = field(default_factory=dict)
    owners: dict[int, tuple[int, str]] = field(default_factory=dict)
    text_scan_factors: dict[int, int] = field(default_factory=dict)

    # Facts about values which hold independently of any one filter.
    required_values: set[int] = field(default_factory=set)
    field_domain_sizes: dict[int, int] = field(default_factory=dict)
    integer_images: dict[int, int] = field(default_factory=dict)
    determining_fields: dict[int, list[tuple[int, ...]]] = field(default_factory=lambda: defaultdict(list))

    # Each fact below is keyed by a predicate. A finite domain counts
    # present values. An IS NULL test fixes a value without proving presence.
    finite_key_domains: dict[int, tuple[int, int]] = field(default_factory=dict)
    null_conditions: dict[int, int] = field(default_factory=dict)
    null_safe_equalities: dict[int, tuple[int, int]] = field(default_factory=dict)

    def record_scan(self, factor, maximum, fields, integer_fields, *, table, catalog, key_limits, dependencies):
        """Keep null-safe multiplicity caps separate from keys used for integer join lookups."""
        self.factor_fields[factor] = tuple(fields.values())
        self.factor_key_limits[factor] = [
            (frozenset(fields[k] for k in key.columns), key.nulls_distinct, 1)
            for key in table.unique_keys if all(k in fields for k in key.columns)
        ] + [
            (frozenset(fields[k] for k in limit.columns if k in fields), False, limit.maximum)
            for limit in key_limits
            if limit.maximum == 0 or all(k in fields for k in limit.columns)
        ]
        self.owners.update({field: (factor, self.conditions.equality_types[field]) for field in integer_fields.values()})
        self.unique_keys[factor] = {
            tuple(integer_fields[k] for k in key.columns): key.nulls_distinct
            for key in table.unique_keys if all(k in integer_fields for k in key.columns)
        }
        # The explicit per-key cap counts NULLs together. A cap of one
        # therefore supplies a null-safe key, including after grouping
        # by this key and additional fields of the same occurrence.
        for limit in key_limits:
            if limit.maximum == 1 and limit.columns and all(k in integer_fields for k in limit.columns):
                self.unique_keys[factor][tuple(integer_fields[k] for k in limit.columns)] = False
        for d in dependencies:
            if not all(c in integer_fields for c in d.columns):
                continue
            columns = tuple(integer_fields[c] for c in d.columns)
            if d.dependent in integer_fields:
                self.determining_fields[integer_fields[d.dependent]].append(columns)
            base = catalog[table.derived_from] if table.derived_from else table
            if any(k.columns == (d.dependent,) and
                   (not k.nulls_distinct or not base.column_map()[d.dependent].nullable) for k in base.unique_keys):
                self.unique_keys[factor].setdefault(columns, True)
        self.factor_bounds[factor] = maximum

    def record_group(self, group, source, projected):
        """Record keys that hold for every use of a grouped bag, before any lifted filters."""
        keys = frozenset(projected)
        self.unique_keys[group] = {tuple(projected.values()): False}
        # A group with keys (k, v, ...) retains k -> v when every
        # determinant is a key too. Keep this as a dependency, since a
        # NULL in k still exempts the row and other keys can vary.
        for key, result in projected.items():
            for determinant in self.determining_fields.get(key, ()):
                if keys.issuperset(determinant):
                    columns = tuple(projected[k] for k in determinant)
                    if columns not in self.determining_fields[result]:
                        self.determining_fields[result].append(columns)
        # Grouping by (customer_id, address_id) can repeat a customer
        # across input joins, but each customer row fixes its address.
        # Preserve a narrower source key only if that same occurrence
        # determines every grouping field.
        if keys and all(k in self.owners for k in keys):
            origins = {self.owners[k][0] for k in keys}
            if len(origins) == 1 and origins <= source.factors:
                origin, = origins
                for key, nulls_distinct in self.unique_keys.get(origin, {}).items():
                    if key and set(key) <= keys:
                        self.unique_keys[group].setdefault(tuple(projected[k] for k in key), nulls_distinct)
        self.factor_key_limits[group] = [
            (frozenset(key), nulls_distinct, 1) for key, nulls_distinct in self.unique_keys[group].items()
        ]

    def filtered_intervals(self, predicates):
        intervals = {}
        for predicate in self.conditions.integer_ranges.keys() & predicates:
            field, low, high = self.conditions.integer_ranges[predicate]
            if field in intervals:
                old_low, old_high = intervals[field]
                low, high = max(low, old_low), min(high, old_high)
            intervals[field] = low, high
        return intervals

    def null_fields(self, predicates):
        return {self.null_conditions[p] for p in predicates if p in self.null_conditions}

    def key_domains(self, predicates):
        bounds = {}
        for predicate in predicates:
            if predicate in self.finite_key_domains:
                field, size = self.finite_key_domains[predicate]
                bounds[field] = min(bounds.get(field, size), size)
        for field, (low, high) in self.filtered_intervals(predicates).items():
            size = max(0, high - low)
            bounds[field] = min(bounds.get(field, size), size)
        return bounds

    def group_bound(self, maximum, keys, predicates):
        """Bound the number of groups formed by a nonempty grouping key."""
        nonnull = self.key_domains(predicates)
        null_only = self.null_fields(predicates)

        def cardinality(field):
            size = nonnull.get(field, maximum)
            if field in self.field_domain_sizes:
                # GROUP BY gives all NULLs a single additional group. A
                # SQL-TRUE finite filter already excludes that group.
                may_be_null = field not in self.required_values and field not in nonnull
                size = min(size, self.field_domain_sizes[field] + may_be_null)
            if field in null_only or field in self.conditions.literals:
                size = min(size, 1)
            for columns in self.determining_fields.get(field, ()):
                # The dependency covers NULL on its right side. A NULL in
                # any determinant exempts the row from the dependency.
                if all(c in nonnull for c in columns):
                    size = min(size, prod(nonnull[c] for c in columns))
            return size

        if not keys:
            return maximum
        count = 1
        for key in keys:
            size = cardinality(key)
            if key in self.integer_images:
                size = min(size, cardinality(self.integer_images[key]))
            count = min(maximum, count * size)
        return count

    def eligible_factor_rows(self, factor, predicates):
        maximum = self.factor_bounds[factor]
        present = self.key_domains(predicates)
        nullable = dict.fromkeys(self.null_fields(predicates), 1) | present if self.null_conditions else present
        # A filter fixing a key to NULL bounds matching rows only when
        # that key groups NULLs together. SQL UNIQUE may allow duplicates.
        for key, nulls_distinct in self.unique_keys.get(factor, {}).items():
            domains = present if nulls_distinct else nullable
            if key and all(k in domains for k in key):
                maximum = min(maximum, prod(domains[k] for k in key))
        for key, nulls_distinct, cap in self.factor_key_limits.get(factor, ()):
            if cap == 0:
                return 0
            domains = present if nulls_distinct else nullable
            if all(k in domains for k in key):
                maximum = min(maximum, cap * prod(domains[k] for k in key))
        return maximum

    def product_bound(self, rows):
        """Bound the complete bag, counting all duplicates."""
        if not self.before_evaluation:
            return rows.max_rows
        maximum = _product_row_bound(rows, self.unique_keys, self.owners,
                                     self.conditions.equalities, self.factor_bounds)
        if len(rows.factors) == 1:
            factor, = rows.factors
            if self.unique_keys.get(factor) or self.factor_key_limits.get(factor):
                maximum = min(maximum, self.eligible_factor_rows(factor, rows.predicates))
        elif maximum > 1 and rows.predicates:
            # With no grouping fields fixed, the same fanout argument bounds
            # the entire join. Each selected row fixes the equality keys for
            # the next factor. Keep the independent unique-key bound too.
            maximum = min(maximum, self.joined_row_bound(rows))
        return maximum

    def relaxed_product_bound(self, rows, retained):
        """Bound a relaxed bag using only factor caps and remaining equalities.

        A filter may already have tightened rows.max_rows. Start again
        from the cartesian product before using uniqueness on a join.
        """
        if not (self.before_evaluation and retained <= rows.predicates
                and len(rows.factors) <= 64 and rows.factors <= self.factor_bounds.keys()):
            return None
        full = prod(self.factor_bounds[f] for f in rows.factors)
        relaxed = replace(rows, predicates=retained, max_rows=full)
        return _product_row_bound(relaxed, self.unique_keys, self.owners,
                                  self.conditions.equalities, self.factor_bounds)

    def checked_demand(self, rows, columns):
        """Bound the prefix needed to observe each distinct checked input."""
        maximum = self.product_bound(rows)
        arguments = {rows.columns[name] for name in columns}
        origins = {self.text_scan_factors.get(v) for v in arguments}
        if (maximum <= 1 or not self.before_evaluation or not origins or not origins <= rows.factors
                or not rows.factors <= self.factor_bounds.keys()):
            return maximum

        # Pick an arbitrary eligible tuple of source row occurrences.
        # Every combination that agrees on its origins repeats the same
        # arguments, even if other scans multiply that combination.
        choices = prod(self.factor_bounds[f] for f in origins)
        copies = prod(self.factor_bounds[f] for f in rows.factors - origins)
        maximum = min(maximum, max(0, choices - 1) * copies + 1)
        if maximum <= 1 or not rows.predicates:
            return maximum
        if len(rows.factors) > 64:
            # Keep the single-scan estimate beyond the join analysis budget.
            if len(origins) == 1:
                origin, = origins
                maximum = min(maximum, self._other_rows(rows, origin, copies) + 1)
            return maximum

        _, fixed = self.joined_row_facts(rows, (), infer_constants=True)
        if arguments <= fixed:
            return 1

        # A single occurrence can also determine arguments in other scans
        # through equalities and unique lookups. Only use facts that hold
        # before choosing any row of a fanout.
        for factor in rows.factors:
            copies, fixed = self.joined_row_facts(rows, (), fixed_factor=factor, infer_constants=True)
            if arguments <= fixed:
                maximum = min(maximum, self._other_rows(rows, factor, copies) + 1)
                if maximum <= 1:
                    break
        return maximum

    def _other_rows(self, rows, factor, copies):
        """Bound joined rows excluding one eligible row of this occurrence."""
        eligible = self.eligible_factor_rows(factor, rows.predicates)
        if len(rows.factors) > 1:
            eligible = min(eligible, self.joined_row_bound(rows, count_factor=factor))
        remaining = {**self.factor_bounds, factor: max(0, eligible - 1)}
        others = min(rows.max_rows, remaining[factor] * copies)
        return _product_row_bound(replace(rows, max_rows=others), self.unique_keys, self.owners,
                                  self.conditions.equalities, remaining)

    def distinct_nonnull_bound(self, source, keys, value):
        """Bound distinct arguments before a join can duplicate their source rows."""
        maximum = self.key_domains(source.predicates).get(value, source.max_rows)
        owner = self.owners.get(value)
        if owner is None:
            return maximum
        factor, _ = owner
        if factor not in source.factors or value not in self.factor_fields.get(factor, ()):
            return maximum
        # A present field of one factor has at most one value per
        # participating row of that factor. Subsequent matches can
        # duplicate this value, but cannot create another one.
        return min(maximum, self.joined_row_bound(source, keys, count_factor=factor, nonnull=(value,)))

    def joined_row_bound(self, source, keys=(), *, fixed_factor=None, count_factor=None, nonnull=()):
        """Bound contributors to one tuple of key values, including NULLs."""
        maximum, _ = self.joined_row_facts(source, keys, fixed_factor=fixed_factor,
                                           count_factor=count_factor, nonnull=nonnull)
        return maximum

    def joined_row_facts(self, source, keys, *, fixed_factor=None, count_factor=None, nonnull=(), infer_constants=False):
        """Return a row bound and fields fixed throughout the group.

        A lookup may determine another field even if a later join fans
        out. Only facts established before that fanout apply to every row.
        """
        keys = frozenset(keys)
        if len(source.factors) > 64:
            return source.max_rows, keys
        # A true ordinary equality fixes both operands to the same present
        # value. NULL in a GROUP BY key is fixed too, but cannot activate a
        # NULLS DISTINCT unique key without separate evidence of presence.
        links = defaultdict(set)
        domains = self.key_domains(source.predicates)
        present = self.required_values.union(domains, nonnull)
        # IS NULL fixes a field for null-safe row caps, without proving
        # presence for SQL uniqueness or a functional dependency.
        seeds = set(keys) | self.null_fields(source.predicates) | {k for k, count in domains.items() if count <= 1}
        types = self.conditions.equality_types
        for predicate in source.predicates:
            ordinary = predicate in self.conditions.equalities
            pair = self.conditions.equalities.get(predicate) if ordinary else self.null_safe_equalities.get(predicate)
            if pair is None:
                continue
            a, b = pair
            if a in types and types[a] == types.get(b):
                links[a].add(b)
                links[b].add(a)
                if ordinary:
                    present.update((a, b))
                if a in self.conditions.literals or b in self.conditions.literals:
                    seeds.update((a, b))

        fixed = set()
        # A dependency applies only when all determinant columns are present.
        # Index its inputs so a newly fixed field can finish a composite key,
        # including a key reached through another dependency or join equality.
        dependents = defaultdict(list)
        for dependent, alternatives in self.determining_fields.items():
            for columns in alternatives:
                if all(c in present for c in columns):
                    for column in columns:
                        dependents[column].append((columns, dependent))

        def fix(fields):
            pending = list(fields)
            while pending:
                field = pending.pop()
                if field not in fixed:
                    fixed.add(field)
                    pending.extend(links.get(field, ()))
                    for columns, result in dependents.get(field, ()):
                        if all(c in fixed for c in columns):
                            pending.append(result)

        def possibilities(factor):
            maximum = self.factor_bounds.get(factor, source.max_rows)
            for columns, nulls_distinct, cap in self.factor_key_limits.get(factor, ()):
                if cap == 0:
                    return 0
                if nulls_distinct and not columns <= present:
                    continue
                count = cap
                for column in columns - fixed:
                    # Filter domains exclude NULL. A catalog integer range
                    # also permits one NULL when its column is optional.
                    choices = domains.get(column)
                    if column in self.field_domain_sizes:
                        size = self.field_domain_sizes[column] + (column not in present)
                        choices = size if choices is None else min(choices, size)
                    if choices is None:
                        break
                    count *= choices
                else:
                    maximum = min(maximum, count)
            return maximum

        fix(seeds)
        remaining = set(source.factors)
        if fixed_factor is not None:
            remaining.remove(fixed_factor)
            fix(self.factor_fields.get(fixed_factor, ()))
        bound = 1
        maximum = source.max_rows
        constants = None if infer_constants else keys
        while remaining:
            # Try eliminating unique lookups with the per-factor limits from
            # the group and its filters. Do this before fixing any particular
            # row. Starting the greedy walk from a two-row dimension could
            # otherwise count the same three fact rows once per dimension row.
            if (self.before_evaluation and count_factor is None and len(remaining) == len(source.factors)
                    and len(remaining) > 1 and source.predicates):
                eligible = {f: possibilities(f) for f in remaining}
                if any(n < self.factor_bounds.get(f, maximum) for f, n in eligible.items()):
                    maximum = _product_row_bound(source, self.unique_keys, self.owners,
                                                 self.conditions.equalities, eligible)
                cap, factor = min((n, f) for f, n in eligible.items())
            else:
                cap, factor = min((possibilities(f), f) for f in remaining)
            if constants is None and cap > 1:
                # Choosing one of several rows fixes its fields only for
                # that particular tuple. Stop collecting group-wide facts.
                constants = frozenset(fixed)
            if count_factor is not None:
                # Each eligible row of this scan must match at least one
                # prefix tuple. Once selected, later joins can only remove
                # or repeat it. Count the scan rows before multiplying by
                # any remaining fanouts, including unrelated dimensions.
                maximum = min(maximum, bound * possibilities(count_factor))
                if factor == count_factor:
                    return maximum, keys
            # For each chosen tuple of preceding rows, at most cap rows
            # have the now-fixed key. Choosing one fixes all of its fields.
            bound *= cap
            remaining.remove(factor)
            fix(self.factor_fields.get(factor, ()))
        return min(maximum, bound), frozenset(fixed) if constants is None else constants
