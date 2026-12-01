"""Independently enumerate small mixed refinements and check refinement.py.

Run from any directory with Python 3.10+:
    python3 /path/to/E03/verify_refinement.py

The reference enumerator lists unordered set partitions directly and takes the
Cartesian product of site choices. The tested solver uses neither operation
across all global choices. Reference evaluations use 70 decimal digits.
"""
from decimal import Decimal, localcontext
from functools import cache
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from refinement import Refinements


@cache
def shapes(labels):
    """All phylogenetic trees whose leaves are the given original children."""
    if len(labels) == 1:
        return (labels[0],)
    partitions = [()]
    for label in labels:
        expanded = []
        for groups in partitions:
            expanded.append(groups + ((label,),))
            for j, group in enumerate(groups):
                expanded.append(groups[:j] + (group + (label,),) + groups[j+1:])
        partitions = expanded
    trees = []
    for groups in partitions:
        if len(groups) > 1:
            trees.extend(product(*(shapes(g) for g in groups)))
    return tuple(trees)


def is_binary(tree):
    return isinstance(tree, int) or (len(tree) == 2 and all(map(is_binary, tree)))


@cache
def ln(x):
    return Decimal(x).ln()


def split(parts):
    """Direct definition via child proportions, independent of term rounding."""
    s = sum(parts)
    if len(parts) < 2:
        return Decimal(0)
    return sum(m * (ln(s)-ln(m)) for m in parts) / ln(len(parts))


def local_cost(tree, masses):
    if isinstance(tree, int):
        return Decimal(0), Decimal(0), masses[tree]
    children = [local_cost(child, masses) for child in tree]
    parts = [child[2] for child in children]
    a = split(parts) + sum(child[0] for child in children)
    b = sum(parts) + sum(child[1] for child in children)
    return a, b, sum(parts)


def all_scores(parents, weights, soft, binary):
    children = [[] for _ in parents]
    for i, p in enumerate(parents):
        if p:
            children[p-1].append(i)
    order = [parents.index(0)]
    for v in order:
        order.extend(children[v])
    masses = list(map(Decimal, weights))
    sites = []
    for v in reversed(order):
        children_here = tuple(children[v])
        if not children_here:
            continue
        if len(children_here) >= 3 and v+1 in binary:
            legal = filter(is_binary, shapes(children_here))
        elif len(children_here) >= 3 and v+1 in soft:
            legal = shapes(children_here)
        else:
            legal = (children_here,)
        sites.append([local_cost(t, masses)[:2] for t in legal])
        masses[v] += sum(masses[i] for i in children_here)
    return [sum(a for a, b in picked)/sum(b for a, b in picked) for picked in product(*sites)]


def witness_value(parents, weights, original):
    """Check contraction and recompute the score from the returned parent array."""
    children = [[] for _ in parents]
    for i, p in enumerate(parents):
        if p:
            children[p-1].append(i)
    assert parents.count(0) == 1
    for j, old_parent in enumerate(original):
        p = parents[j]
        while p > len(original):
            p = parents[p-1]
        assert p == old_parent
    assert all(len(kids) >= 2 for kids in children[len(original):])
    mass = list(map(Decimal, weights)) + [Decimal(0)]*(len(parents)-len(original))
    order = [parents.index(0)]
    for v in order:
        order.extend(children[v])
    assert len(order) == len(parents)
    a, b = Decimal(0), Decimal(0)
    for v in reversed(order):
        parts = [mass[i] for i in children[v]]
        total = sum(parts)
        a += split(parts) if parts else 0
        b += total
        mass[v] += total
    return a / b


def decimal_ratio(rational):
    return Decimal(rational.numerator)/Decimal(rational.denominator)


def check(parents, weights, soft, binary, bits):
    result = Refinements(parents, weights, bits=bits, soft=soft, binary=binary).solve()
    scores = all_scores(parents, weights, soft, binary)
    tolerance = Decimal("1e-45")
    for name, choose in (("minimum", min), ("maximum", max)):
        answer = result[name]
        true_bound = choose(scores)
        lo, hi = map(decimal_ratio, answer["interval"])
        assert lo-tolerance <= true_bound <= hi+tolerance
        actual = witness_value(answer["parents"], weights, parents)
        terms = (Decimal(c)*ln(m)/ln(d) for d, m, c in answer["log_terms"])
        symbolic = sum(terms, Decimal(0))/answer["weighted_depth"]
        assert abs(symbolic-actual) < tolerance
        assert abs(true_bound-actual) <= decimal_ratio(answer["witness_additive_error"])+tolerance
        if answer["true_witness_proved"]:
            assert abs(true_bound-actual) < tolerance
        if answer["true_unique_proved"]:
            assert sum(abs(x-true_bound) < tolerance for x in scores) == 1
    return len(scores)


def main():
    rng = Random(20261126)
    mixed = ([0,1,1,1,2,2,2], [5,4,1,2,1,2,3])
    examples = [
        mixed,
        ([0,1,1,1,1,2,2,2,2], [2,3,1,3,1,4,7,1,1]),
        ([0,1,1,1,1,1], [4,1,2,1,4,5]),
        ([0,1,2,3,4], [1,1,1,1,1]),
        ([0,1,1,1], [0,1,1,1]),
        ([0,1,1,1], [1,2,2,3]),
    ]
    for _ in range(60):
        n = rng.randrange(2,9)
        examples.append(([0]+[rng.randrange(1,j+1) for j in range(1,n)],
                         [rng.randrange(1,7) for _ in range(n)]))
    ncases = ntrees = 0
    with localcontext() as ctx:
        ctx.prec = 70
        for parents, weights in examples:
            n = len(parents)
            labels = range(1,n+1)
            for soft in (set(labels), set(rng.sample(labels,n//2))):
                for bits in (1,29):
                    for binary in (set(), set(rng.sample(labels,n//2))):
                        ntrees += check(parents, weights, soft, binary, bits)
                        ncases += 1

        parents, weights = mixed
        answer = Refinements(parents, weights, bits=40).solve()
        u = sum(Decimal(m)*(ln(13)-ln(m)) for m in (10,1,2))
        v = sum(Decimal(m)*(ln(6)-ln(m)) for m in (1,2,3))
        lo, hi = (u/ln(2)+v/ln(3))/31, (u+v)/(ln(2)*25)
        for label, reference in (("minimum", lo), ("maximum", hi)):
            assert answer[label]["true_unique_proved"]
            assert abs(witness_value(answer[label]["parents"], weights, parents)-reference) < Decimal("1e-45")
        assert (u+v)/(36*ln(2)) > lo  # locally minimizing both sites loses globally

        # Two optional equal trichotomies with different branch masses.
        # A very heavy external leaf puts the baseline below the universal slope.
        for outside in (2, 80):
            parents = [0, 1, 1, 1, 2, 2, 2, 3, 3, 3]
            weights = [0, 0, 0, outside, 1, 1, 1, 2, 2, 2]
            scores = all_scores(parents, weights, {2, 3}, set())
            base = all_scores(parents, weights, set(), set())[0]
            base_depth = Decimal(18 + outside)
            rho = Decimal(3) / 2 * (ln(3) / ln(2) - 1)
            expected_width = Decimal(6) / (base_depth + 6) * abs(rho - base)
            assert abs(max(scores) - min(scores) - expected_width) < Decimal("1e-45")
            assert (base < rho) == (outside == 80)
        equal_forced = all_scores([0,1,1,1], [0,2,2,2], set(), {1})
        four_forced = all_scores([0,1,1,1,1], [0,2,2,2,2], set(), {1})
        assert max(equal_forced) - min(equal_forced) < Decimal("1e-45")
        assert max(four_forced) - min(four_forced) > Decimal("0.01")

    print(f"PASS: {ncases} tree/constraint/precision combinations, "
          f"{ntrees} global refinements counted across them.")
    print("The seven-node example has both stated exact expressions and unique witnesses.")
    print("Equal-trichotomy width formula and four-child strict spread verified.")


if __name__ == "__main__":
    main()
