"""Exhaustive small-domain check for direct scalar comparisons.

Run with RBO_Z3 set via python3 -m native_adapter.tests.check_global_scalar.
Add --pages for comparisons below a sort and returned scalars with OFFSET.
The expected outcomes below use only Python integers, bags and comparisons.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from itertools import chain, combinations_with_replacement, product
import operator

from rbo_verifier.bounds import TableRowBounds
from rbo_verifier.ir import Expr, Sort, SortOrder

from .test_scalar_demand import GlobalScalarTests, SOLVER, col, pair


OPERATORS = {"eq": operator.eq, "lt": operator.lt, "lte": operator.le, "gt": operator.gt, "gte": operator.ge}
BAGS = [bag for size in range(3) for bag in combinations_with_replacement((-1, 0, 1), size)]
DOMAIN = TableRowBounds(2, {}, integer_ranges={("T", "v"): (-1, 1), ("P", "p"): (-1, 1)})


@dataclass(frozen=True)
class Case:
    probe: str
    comparison: str
    reverse_args: bool
    scalar_on_left: bool
    join_predicate: bool
    change: str
    order: str | int  # An integer is the offset of a single-row page.

    def outcomes(self, lookup, outer):
        if self.probe == "constant":
            outer = (1,)
        elif self.probe == "same":
            outer = lookup
        elif self.probe == "filtered":
            outer = tuple(x for x in lookup if x > 0)

        if self.comparison == "return":
            page = sorted(outer)[self.order:self.order + 1]

            def result(values, read):
                if len(values) > 1 and read:
                    return "error"
                return tuple((x, values[0] if values else None) for x in page)

            # The raw scalar is invoked by each row before sorting.
            # The checked projection can fail early or at a returned copy.
            checked = tuple(set(lookup)) if self.change == "dedup" else lookup
            return result(lookup, bool(outer)), {result(checked, True), result(checked, bool(page))}

        def evaluate(values, compare, eager):
            if len(values) > 1 and (outer or eager):
                return "error"
            if not values:
                return ()
            rows = sorted(x for x in outer if (compare(values[0], x) if self.reverse_args else compare(x, values[0])))
            if isinstance(self.order, int):
                return tuple(rows[self.order:self.order + 1])
            # Sorted tuples also give a canonical representation of a bag.
            return tuple(rows[:1] if self.order == "first" else rows)

        op = OPERATORS[self.comparison]
        original = evaluate(lookup, op, False)
        if self.change == "dedup":
            lookup = tuple(set(lookup))
        if self.change == "predicate":
            op = operator.gt if self.comparison == "eq" else operator.eq
        return original, {evaluate(lookup, op, False), evaluate(lookup, op, True)}

    def expected(self):
        status = "VERIFIED_BOUNDED"
        for lookup, outer in product(BAGS, repeat=2):
            original, alternatives = self.outcomes(lookup, outer)
            if original not in alternatives:
                status = "COUNTEREXAMPLE"
            elif len(alternatives) > 1 and status != "COUNTEREXAMPLE":
                status = "UNKNOWN"
        return status

    def ordered(self, snapshot):
        if isinstance(self.order, int):
            return GlobalScalarTests.page(snapshot, self.order)
        if self.order == "bag":
            return snapshot
        cap = Expr("literal", result_type="Uint64", nullable=False, value=1) if self.order == "first" else None
        plan = snapshot.plan
        sort = Sort("sorted", plan.root, (SortOrder("p", True, True),), cap, "undefined")
        return replace(snapshot, unordered_result=False, plan=replace(plan, nodes=(*plan.nodes, sort), root=sort.id))

    def plans(self):
        raw, checked = GlobalScalarTests.returned_pair() if self.comparison == "return" else pair()
        if self.probe == "constant":
            raw, checked = map(GlobalScalarTests.singleton, (raw, checked))
        elif self.probe in ("same", "filtered"):
            positive = Expr("gt", (col("p"), Expr("literal", result_type="Int64", nullable=False, value=0)))
            gate = positive if self.probe == "filtered" else None
            raw, checked = (GlobalScalarTests.same_table(s, gate) for s in (raw, checked))

        if self.change == "dedup":
            checked = GlobalScalarTests.dedup(checked)
        if self.comparison == "return":
            return self.ordered(raw), self.ordered(checked)
        *prefix, test = raw.plan.nodes
        args = test.predicate.args
        predicate = replace(test.predicate, kind=self.comparison, args=args[::-1] if self.reverse_args else args)
        raw = replace(raw, plan=replace(raw.plan, nodes=(*prefix, replace(test, predicate=predicate))))
        if self.change == "predicate":
            predicate = replace(predicate, kind="gt" if predicate.kind == "eq" else "eq")
        *prefix, cross, test = checked.plan.nodes
        if self.scalar_on_left:
            cross = replace(cross, left=cross.right, right=cross.left)
        if self.join_predicate:
            tail = (replace(cross, kind="inner", predicate=predicate),)
        else:
            tail = (cross, replace(test, predicate=predicate))
        checked = replace(checked, plan=replace(checked.plan, nodes=(*prefix, *tail), root=tail[-1].id))
        return self.ordered(raw), self.ordered(checked)


def check(case):
    expected = case.expected()
    left, right = case.plans()
    for explicit in (False, True):
        result = GlobalScalarTests.solve(left, right, DOMAIN, explicit=explicit)
        if result.status != expected:
            raise AssertionError((case, explicit, expected, result.to_json()))
        if expected == "COUNTEREXAMPLE":
            lookup = [r["v"] for r in result.witness["T"]]
            outer = [r["p"] for r in result.witness["P"]]
            original, alternatives = case.outcomes(lookup, outer)
            side = "before" if original == "error" else None
            if original in alternatives or result.witness_error_side != side:
                raise AssertionError((case, explicit, original, alternatives, result.to_json()))
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pages", action="store_true")
    args = parser.parse_args()
    if not SOLVER:
        raise SystemExit("Set RBO_Z3 to the solver executable.")
    choices = (False, True)
    probes = ("constant", "same", "filtered", "independent")
    orders = (1, 2) if args.pages else ("bag", "sort", "first")
    cases = (Case(*fields) for fields in product(
        probes, OPERATORS, choices, choices, choices, ("original", "dedup", "predicate"), orders,
    ))
    if args.pages:
        cases = chain(cases, (Case(probe, "return", False, False, False, change, offset)
                              for probe, change, offset in product(probes, ("original", "dedup"), range(3))))
    with ProcessPoolExecutor(12) as pool:
        results = Counter(pool.map(check, cases))
    print(f"{len(BAGS)**2} databases per comparison, {results.total()} pairs, {dict(results)}")
