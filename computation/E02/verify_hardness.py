"""Cross-check two E02 reductions from Numerical 3-Dimensional Matching.

From the project root, run
    python3 broom-tree-proofs/E02/verify_hardness.py

Uses Python 3.10+ and its standard library. The two exhaustive solvers use only
integer arithmetic. One enumerates permutations of the matching instance; the
other receives only the shuffled list of positive node weights and enumerates
possible roots and equal-mass partitions. The second reduction restricts each
branching node to exactly two children. Finite tests complement the proofs.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import isqrt
from random import Random


def matching_exists(x, y, z, target):
    """Fix x's order and test all assignments of y and z."""
    z_orders = set(permutations(z))
    for y_order in set(permutations(y)):
        required_z = tuple(target - a - b for a, b in zip(x, y_order))
        if required_z in z_orders:
            return True
    return False


def pad_instance(x, y, z, target, *, binary=False):
    size = max(2, len(x))
    if binary:
        size = 1 << (size - 1).bit_length()
    else:
        while any(size % divisor == 0 for divisor in range(2, isqrt(size) + 1)):
            size += 1
    count = size - len(x)
    new_target = 10 * target
    return (
        [10 * a for a in x] + [1] * count,
        [10 * b for b in y] + [2] * count,
        [10 * c for c in z] + [new_target - 3] * count,
        new_target,
    )


def encode_weights(x, y, z, target, *, binary=False):
    size = len(x)
    base = 1 + 4 * size * target + 4 * size
    weights = [4 * a + base for a in x]
    weights.extend(2 * b + base**2 for b in y)
    weights.extend(c + base**3 for c in z for _ in range(2))
    weights.extend(2 * (target - a) + base**2 + 2 * base**3 for a in x)
    if binary:
        return weights + [base**4] * (size - 1)
    return weights + [1 + sum(weights)]


def subset_index(weights, start, stop):
    """Index subsets of one half of the input by their exact total weight."""
    sums = [(0, 0)]
    for i in range(start, stop):
        bit = 1 << i
        sums.extend([(mass + weights[i], mask | bit) for mass, mask in sums])
    index = defaultdict(list)
    for mass, mask in sums:
        index[mass].append(mask)
    return index


def node_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def perfect_tree_exists(weights, *, binary=False):
    """Exhaust all trees on the supplied weights, without knowing the encoding."""
    n = len(weights)
    if n < 2 or min(weights) <= 0:
        raise ValueError("The decision problem requires at least two positive node weights.")
    left = subset_index(weights, 0, n // 2)
    right = subset_index(weights, n // 2, n)

    @cache
    def subsets_of_mass(target):
        blocks = []
        for left_mass, left_masks in left.items():
            right_masks = right.get(target - left_mass)
            if right_masks:
                blocks.extend(a | b for a in left_masks for b in right_masks)
        return blocks

    @cache
    def can_partition(remaining, part_mass):
        if remaining == 0:
            return True
        # Every unordered partition has one part containing the first node.
        first = remaining & -remaining
        for part in subsets_of_mass(part_mass):
            if part & first and (part & remaining) == part:
                if can_form_tree(part) and can_partition(remaining ^ part, part_mass):
                    return True
        return False

    @cache
    def can_form_tree(nodes):
        if nodes.bit_count() == 1:
            return True  # A leaf contributes no branching constraint.
        if binary and nodes.bit_count() % 2 == 0:
            return False  # A full binary tree has an odd number of vertices.
        indices = tuple(node_indices(nodes))
        total_mass = sum(weights[i] for i in indices)
        degrees = (2,) if binary else range(2, len(indices))
        for root in indices:
            remaining = nodes ^ (1 << root)
            children_mass = total_mass - weights[root]
            largest = max(weights[i] for i in indices if i != root)
            for degree in degrees:
                part_mass, remainder = divmod(children_mass, degree)
                if remainder == 0 and part_mass >= largest:
                    if can_partition(remaining, part_mass):
                        return True
        return False

    return can_form_tree((1 << n) - 1)


def examples(rng, size, count):
    """Mix feasible instances with sum-preserving perturbations; keep duplicates."""
    for trial in range(count):
        target = 15
        x = [rng.randint(1, 6) for _ in range(size)]
        y = [rng.randint(1, 6) for _ in range(size)]
        z = [target - a - b for a, b in zip(x, y)]
        if trial % 2 and size >= 2:
            z[0] += 1
            z[-1] -= 1
        rng.shuffle(z)
        yield x, y, z, target


def run_suite(*, binary):
    cases = Random(7021)
    order = Random(419)
    print("Full binary trees" if binary else "Unrestricted branching")
    print("input -> padded size | vertices | YES | NO | repeated within an input list")
    total_trials = 0
    for size, count in ((2, 22), (3, 7), (4, 20)):
        outcomes = Counter()
        repeated_inputs = 0
        for x, y, z, target in examples(cases, size, count):
            if any(len(set(values)) < size for values in (x, y, z)):
                repeated_inputs += 1
            reference = matching_exists(x, y, z, target)
            padded = pad_instance(x, y, z, target, binary=binary)
            after_padding = matching_exists(*padded)
            weights = encode_weights(*padded, binary=binary)
            order.shuffle(weights)
            tree_answer = perfect_tree_exists(weights, binary=binary)
            if reference != after_padding or reference != tree_answer:
                raise AssertionError((x, y, z, target, reference, after_padding, tree_answer))
            outcomes[reference] += 1
        if not outcomes[True] or not outcomes[False] or not repeated_inputs:
            raise AssertionError("The fixed suite must cover YES, NO, and repeated input values.")
        print(f"{size} -> {len(padded[0])} | {len(weights)} | "
              f"{outcomes[True]} | {outcomes[False]} | {repeated_inputs}")
        total_trials += count
    print(f"All {total_trials} instances agree before padding, after padding, and on the tree.")


if __name__ == "__main__":
    run_suite(binary=False)
    run_suite(binary=True)
