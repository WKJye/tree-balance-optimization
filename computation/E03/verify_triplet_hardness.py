"""Cross-check the equal-leaf rooted-triplet reduction using integer arithmetic.

Run python3 verify_triplet_hardness.py. The generic tree predicate accepts
only a leaf count, a shuffled set of positive triples and allowed arities.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from random import Random


def combine_balanced(trees):
    if len(trees) == 1:
        return trees[0]
    middle = len(trees) // 2
    return combine_balanced(trees[:middle]), combine_balanced(trees[middle:])


def restricted_prefix(start, count, capacity):
    """Keep the leftmost count leaves in a complete tree of the given capacity."""
    if count == 1:
        return start
    half = capacity // 2
    if count <= half:
        return restricted_prefix(start, count, half)
    return (restricted_prefix(start, half, half),
            restricted_prefix(start + half, count - half, half))


def skeleton_triples(tree):
    """One defining triple for every internal non-root edge of a binary tree."""
    triples = []

    def visit(node):
        if isinstance(node, int):
            return node, None
        a, pair_a = visit(node[0])
        b, pair_b = visit(node[1])
        if pair_a:
            triples.append((*pair_a, b))
        if pair_b:
            triples.append((*pair_b, a))
        return a, (a, b)

    visit(tree)
    return triples


def reduce_to_triples(items, target):
    source_bins, rem = divmod(sum(items), target)
    if rem or source_bins < 2 or min(items) < 1:
        raise ValueError("Use positive integral data summing to at least two bins.")
    bins = 1 << (source_bins - 1).bit_length()
    q = 1 << target.bit_length()
    marker_subtrees, representatives = [], []
    next_leaf = 0
    for _ in range(bins):
        representatives.append(next_leaf)
        full_side = restricted_prefix(next_leaf, q, q)
        next_leaf += q
        reserve_side = restricted_prefix(next_leaf, q - target, q)
        next_leaf += q - target
        marker_subtrees.append((full_side, reserve_side))
    triples = skeleton_triples(combine_balanced(marker_subtrees))
    for size in [*items, *([target] * (bins - source_bins))]:
        for other in range(next_leaf + 1, next_leaf + size):
            triples.extend((next_leaf, other, marker) for marker in representatives)
        next_leaf += size
    assert next_leaf == 2 * q * bins
    return next_leaf, triples


def can_pack(items, target):
    """Check the source instance by filling integer bins, independently of trees."""
    bins = sum(items) // target
    residual = [target] * bins
    items = sorted(items, reverse=True)

    def assign(i):
        if i == len(items):
            return True
        visited = set()
        for j, cap in enumerate(residual):
            if cap >= items[i] and cap not in visited:
                visited.add(cap)
                residual[j] -= items[i]
                if assign(i + 1):
                    return True
                residual[j] += items[i]
        return False

    return assign(0)


def compatible_full_score(n, triples, binary):
    """Equal-mass recursive partitions subject only to positive rooted triples."""
    # For xy|z with all three active, x,y must lie in the same root part.
    witnesses = defaultdict(int)
    for x, y, z in triples:
        witnesses[(1 << x) | (1 << y)] |= 1 << z

    @cache
    def possible(subset):
        count = subset.bit_count()
        if count == 1:
            return True
        if binary and count & (count - 1):
            return False
        family = [{leaf} for leaf in range(n) if subset & (1 << leaf)]
        owner = {leaf: group for group in family for leaf in group}
        has_constraints = False
        for pair, outside in witnesses.items():
            if pair & subset != pair or not outside & subset:
                continue
            has_constraints = True
            x = (pair & -pair).bit_length() - 1
            y = pair.bit_length() - 1
            a, b = owner[x], owner[y]
            if a is b:
                continue
            if len(a) < len(b):
                a, b = b, a
            for leaf in b:
                owner[leaf] = a
            a.update(b)
            b.clear()
        if not has_constraints:
            return True
        components = sorted((sum(1 << leaf for leaf in group) for group in family if group),
                            key=int.bit_count, reverse=True)

        def split(degree):
            capacity = count // degree
            if components[0].bit_count() > capacity:
                return False
            parts = [0] * degree

            def assign(i):
                if i == len(components):
                    return all(possible(part) for part in parts)
                block = components[i]
                for j, part in enumerate(parts):
                    if part.bit_count() + block.bit_count() > capacity:
                        continue
                    parts[j] |= block
                    if assign(i + 1):
                        return True
                    parts[j] = part
                    if not part:
                        break
                return False

            return assign(0)

        degrees = (2,) if binary else range(2, len(components) + 1)
        return any(count % d == 0 and split(d) for d in degrees)

    return possible((1 << n) - 1)


@cache
def binary_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    trees = []
    for k in range(len(labels) - 1):
        for others in combinations(labels[1:], k):
            left = (labels[0], *others)
            right = tuple(i for i in labels if i not in left)
            trees.extend((a, b) for a in binary_trees(left) for b in binary_trees(right))
    return trees


def paths(tree, prefix, output):
    if isinstance(tree, int):
        output[tree] = prefix
    else:
        for i, child in enumerate(tree):
            paths(child, (*prefix, i), output)


def shared_length(a, b):
    for k, (left, right) in enumerate(zip(a, b)):
        if left != right:
            return k
    return min(len(a), len(b))


def verify_lower_bounds():
    """Compare optimal schedules against all rooted binary trees, including non-combs."""
    rng = Random(4203)
    checked = 0
    total_instances = 0
    for n in range(2, 6):
        trees = binary_trees(tuple(range(n + 1)))
        for _ in range(5):
            weights = [rng.randrange(1, 9) for _ in range(n)]
            arcs = [(i, j) for i in range(n) for j in range(i + 1, n)
                    if rng.choice((False, True))]
            opt_schedule = min(
                sum(weights[j] * (1 + t) for t, j in enumerate(order))
                for order in permutations(range(n))
                if all(order.index(i) < order.index(j) for i, j in arcs)
            )
            total_weight = sum(weights)
            heavy = n * total_weight + 1
            expected_depth = n * heavy + (n + 1) * total_weight - opt_schedule
            observed_depth = 0
            for tree in trees:
                locations = {}
                paths(tree, (), locations)
                divergence = [shared_length(locations[i], locations[n]) for i in range(n)]
                if all(divergence[i] > divergence[j] for i, j in arcs):
                    actual = sum(weights[i] * len(locations[i]) for i in range(n))
                    actual += heavy * len(locations[n])
                    observed_depth = max(observed_depth, actual)
            assert expected_depth == observed_depth, (weights, arcs)
            total_instances += 1
            checked += len(trees)
    print(f"{total_instances} precedence-constrained scheduling inputs: "
          f"{checked} binary tree candidates checked; all maximum depths agree.")


def main():
    cases = [
        (2, (1, 1, 1, 1)), (3, (2, 1, 2, 1)), (3, (2, 2, 2)),
        (5, (2, 3, 3, 2)), (5, (2, 2, 2, 2, 2)),
        (6, (4, 1, 1, 4, 1, 1)), (6, (4, 4, 4)),
        (5, (2, 3, 3, 2, 1, 4)), (5, (3, 3, 3, 3, 3)),
        (9, (3, 3, 3, 3, 3, 3)), (9, (2, 2, 2, 4, 4, 4)),
        (13, (4, 4, 5, 4, 4, 5)), (13, (4, 4, 4, 4, 4, 6)),
        (13, (4, 4, 5, 4, 4, 5, 4, 4, 5)),
        (13, (4, 4, 4, 4, 4, 4, 4, 5, 6)),
    ]
    rng = Random(3003)
    positives = 0
    max_leaves = 0
    for target, items in cases:
        expected = can_pack(items, target)
        n, triples = reduce_to_triples(items, target)
        labels = list(range(n))
        rng.shuffle(labels)
        observed = [(labels[x], labels[y], labels[z]) for x, y, z in triples]
        rng.shuffle(observed)
        for binary in (True, False):
            assert compatible_full_score(n, observed, binary) == expected, (items, binary)
        positives += expected
        max_leaves = max(max_leaves, n)
    print(f"{len(cases)} packing inputs: {positives} YES, {len(cases)-positives} NO. "
          f"All {2*len(cases)} shuffled tree decisions agree, up to {max_leaves} leaves.")


if __name__ == "__main__":
    main()
    verify_lower_bounds()
