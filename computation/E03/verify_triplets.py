"""Independent leaf-insertion enumeration for partial-topology J1 bounds."""

from fractions import Fraction
from itertools import combinations, product
from math import isclose, log2
from random import Random

from triplets import bounds, comb_bound


def insert_leaf(tree, label):
    """Insert above each node including the old root; deleting label inverts this."""
    yield tree, label
    if isinstance(tree, tuple):
        left, right = tree
        for new_left in insert_leaf(left, label):
            yield new_left, right
        for new_right in insert_leaf(right, label):
            yield left, new_right


def inspect(tree):
    clades = set()
    depths = {}

    def visit(node, depth):
        if isinstance(node, int):
            cluster = frozenset([node])
            depths[node] = depth
        else:
            cluster = visit(node[0], depth+1) | visit(node[1], depth+1)
        clades.add(cluster)
        return cluster

    visit(tree, 0)
    return clades, depths


def displays(clades, triples, required, forbidden):
    return (all(frozenset(c) in clades for c in required)
            and all(frozenset(c) not in clades for c in forbidden)
            and all(any(a in c and b in c and z not in c for c in clades)
                    for a, b, z in triples))


def depth(weights, depths):
    return sum(weights[i-1]*d for i, d in depths.items())


def verify_observations():
    rng = Random(345682)
    trees = [1]
    comparisons = cases = 0
    for n in range(2, 8):
        trees = [new for old in trees for new in insert_leaf(old, n)]
        descriptions = [inspect(t) for t in trees]
        labels = list(range(1, n+1))
        for trial in range(18):
            weights = ([Fraction(rng.randint(1, 7), rng.randint(1, 5)) for _ in labels]
                       if trial % 2 else [Fraction(1)] * n)
            required = [rng.sample(labels, rng.randint(1, n)) for _ in range(rng.randrange(3))]
            forbidden = [rng.sample(labels, rng.randint(1, n)) for _ in range(rng.randrange(3))]
            triples = ([rng.sample(labels, 3) for _ in range(rng.randrange(6))] if n >= 3 else [])
            all_depths, positive_depths, allowed = [], [], []
            for clades, depths in descriptions:
                value = depth(weights, depths)
                all_depths.append(value)
                if displays(clades, triples, required, []):
                    positive_depths.append(value)
                    if all(frozenset(c) not in clades for c in forbidden):
                        allowed.append(value)
            comb = comb_bound(weights, triples, required)
            assert Fraction(comb["unconstrained_weighted_depth"]) == max(all_depths)
            assert comb["attained"] == (max(all_depths) in positive_depths)
            if comb["attained"]:
                clades, depths = inspect(comb["tree"])
                assert displays(clades, triples, required, [])
                assert depth(weights, depths) == max(all_depths)
            result = bounds(weights, triples, required, forbidden)
            assert result["feasible"] == bool(allowed)
            assert result["compatible_count"] == len(allowed)
            if allowed:
                for key, extremum in [("minimum", max), ("maximum", min)]:
                    endpoint = result[key]
                    target = extremum(allowed)
                    assert Fraction(endpoint["weighted_depth"]) == target
                    assert endpoint["count"] == allowed.count(target)
                    clades, depths = inspect(endpoint["tree"])
                    assert displays(clades, triples, required, forbidden)
                    assert depth(weights, depths) == target
                symbolic = sum(Fraction(t["coefficient"])*log2(Fraction(t["mass"]))
                               for t in result["numerator_log2_terms"])
                entropy = sum(w*log2(sum(weights)/w) for w in weights)
                assert isclose(symbolic, entropy, rel_tol=1e-12, abs_tol=1e-12)
            cases += 1
            comparisons += len(trees)
    print(f"Compatible sets, endpoints, tie counts, witnesses and comb criterion: "
          f"{cases} scenarios; {comparisons} tree/scenario comparisons.")


def verify_quartet_reduction():
    quartets = list(combinations(range(1, 9), 4))
    edges = list(product([1, 2], [3, 4], [5, 6]))
    for mask in range(1 << len(edges)):
        allowed = {edge for i, edge in enumerate(edges) if mask & (1 << i)}
        matching = any(set(a).isdisjoint(b) for a, b in combinations(allowed, 2))
        allowed_quartets = {edge+(marker,) for edge in allowed for marker in (7, 8)}
        forbidden = [q for q in quartets if q not in allowed_quartets]
        result = bounds([1]*8, forbidden=forbidden)
        assert result["feasible"]
        assert (Fraction(result["maximum"]["weighted_depth"]) == 24) == matching
    print("Forbidden four-leaf clades: all 256 tripartite hypergraphs on 2+2+2 vertices passed.")


if __name__ == "__main__":
    verify_observations()
    verify_quartet_reduction()
