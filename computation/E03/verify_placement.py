"""Check placement.bounds by inserting leaves to enumerate whole binary trees."""
from fractions import Fraction
from math import factorial, prod
from placement import bounds


def insert(tree, label):
    yield (tree, label)
    if isinstance(tree, tuple):
        left, right = tree
        for graft in insert(left, label):
            yield (graft, right)
        for graft in insert(right, label):
            yield (left, graft)


def all_trees(n):
    if n == 1:
        yield 1
        return
    for tree in all_trees(n - 1):
        yield from insert(tree, n)


def analyze(tree, weights):
    clades = set()
    cost = Fraction(0)

    def descend(node, depth):
        nonlocal cost
        if isinstance(node, int):
            cost += depth * weights[node - 1]
            mask = 1 << (node - 1)
        else:
            mask = 0
            for child in node:
                mask |= descend(child, depth + 1)
        clades.add(mask)
        return mask

    return descend(tree, 0), clades, cost


def from_parents(parents, n):
    children = [[] for _ in parents]
    for label, p in enumerate(parents, 1):
        if p:
            children[p - 1].append(label)
    assert len(parents) == 2 * n - 1 and parents.count(0) == 1

    def visit(i):
        if i <= n:
            assert not children[i - 1]
            return i
        assert len(children[i - 1]) == 2
        return tuple(map(visit, children[i - 1]))

    return visit(parents.index(0) + 1)


def check(backbone, values):
    weights = list(map(Fraction, values))
    n = len(weights)
    known, required, _ = analyze(backbone, weights)

    def evaluate(candidate):
        all_leaves, clades, depth = analyze(candidate, weights)
        assert all_leaves == (1 << n) - 1
        return depth if required <= {c & known for c in clades} else None

    depths = [d for tree in all_trees(n) if (d := evaluate(tree)) is not None]
    result = bounds(backbone, weights)
    for name, choose in (("minimum", max), ("maximum", min)):
        entry = result[name]
        exact = choose(depths)
        assert Fraction(entry["weighted_depth"]) == evaluate(from_parents(entry["parents"], n)) == exact
        assert entry["count"] == depths.count(exact)
    return len(depths)


def main():
    cases = [
        (((1, 2), 3), [1, 7, 6, 4]),           # one taxon can also go above the old root
        ((4, (1, 3)), [8, 2, 4, 1, 2, 2]),     # equal unplaced weights, unequal known ones
        ((1, 4, 5), [2, 1, 3, 2, 1, 6]),        # a multifurcation plus three missing leaves
        (((2, 5), 6, 1), [3, 2, 5, 1, 7, 1, 5]),
        (3, ["1/3", "1/2", "3/7", "4/5", "2/9"]),
        (((1, 2), 3, 4), [4, 3, 2, 1]),         # no missing labels
        (2, [1, 1, 1, 1, 1, 1]),
    ]
    counts = [check(backbone, weights) for backbone, weights in cases]
    print("Compatible binary trees checked per instance:", counts)
    n = 32
    many = bounds([1, 2], [1] * n)
    # Every labelled tree displays the two-leaf backbone.
    assert many["maximum"]["count"] == factorial(n) // (2 ** (n - 1))
    assert Fraction(many["maximum"]["weighted_depth"]) == n * 5
    assert many["minimum"]["count"] == factorial(n) // 2
    assert Fraction(many["minimum"]["weighted_depth"]) == (n - 1) * (n + 2) // 2
    print("30 unplaced equal-weight leaves: both depths and labelled counts agree;",
          prod(range(1, 2 * n - 2, 2)), "compatible trees.")


if __name__ == "__main__":
    main()
