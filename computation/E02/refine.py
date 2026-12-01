"""Exact J1 extrema over binary refinements of a fixed rooted, labelled tree.

Original nodes retain their own weights. Resolving a d-way split introduces
exactly d-2 zero-weight nodes. Unary edges are preserved. Labels start at 1;
0 in a parent array denotes the root.

    python3 refine.py 7 3 1 5 2 --parents 0,1,1,1,3

The shared numerator equals sum(coefficient * log2(mass)) over the output
terms. Each extremal J1 is this numerator divided by its exact weighted_depth.
"""
import argparse
from fractions import Fraction
from heapq import heapify, heappop, heappush
import json


def extrema(parents, weights):
    """Return a minimizing and a maximizing refinement with exact scores."""
    parents = list(parents)
    weights = list(weights)
    n = len(parents)
    if n < 2 or len(weights) != n:
        raise ValueError("Supply at least two original nodes and one weight per node.")
    if any(isinstance(w, (float, bool)) for w in weights):
        raise ValueError("Use integers, exact rationals or decimal strings for masses.")
    weights = [Fraction(w) for w in weights]
    if min(weights) < 0:
        raise ValueError("Masses must be nonnegative.")
    if any(type(p) is not int or not 0 <= p <= n for p in parents):
        raise ValueError("Each parent must be a node number or 0 for the root.")
    if parents.count(0) != 1:
        raise ValueError("Exactly one root is required.")
    root = parents.index(0) + 1
    children = [[] for _ in range(n + 1)]
    for i, parent in enumerate(parents, 1):
        if parent:
            children[parent].append(i)
    if any(not children[i] and weights[i-1] == 0 for i in range(1, n+1)):
        raise ValueError("Every leaf must have positive mass.")
    order = [root]
    for i in order:
        order.extend(children[i])
    if len(order) != n:
        raise ValueError("Parents must specify a connected rooted tree.")

    # At the root of a local merge pattern, its own weight is excluded.
    # The original child masses already include all their own descendants.
    mass = [Fraction(0)] + weights
    coefficients = {}
    for i in reversed(order):
        masses = [mass[j] for j in children[i]]
        t = sum(masses)
        mass[i] += t
        if len(masses) >= 2:
            coefficients[t] = coefficients.get(t, 0) + t
            for m in masses:
                coefficients[m] = coefficients.get(m, 0) - m

    def build(sign):
        # Smallest-first minimizes depth; largest-first maximizes it.
        witness = parents.copy()
        depth = Fraction(0)
        for i in order:
            if len(children[i]) == 1:
                depth += mass[children[i][0]]
                continue
            heap = [(sign * mass[j], j) for j in children[i]]
            heapify(heap)
            while len(heap) >= 2:
                a, left = heappop(heap)
                b, right = heappop(heap)
                merged = a + b
                depth += sign * merged
                if heap:
                    parent = len(witness) + 1
                    witness.append(0)
                    heappush(heap, (merged, parent))
                else:
                    parent = i
                witness[left-1] = parent
                witness[right-1] = parent
        return {"weighted_depth": str(depth), "parents": witness}

    terms = [{"mass": str(m), "coefficient": str(c)}
             for m, c in coefficients.items() if c and m != 1]
    return {"numerator_log2_terms": terms, "minimum": build(-1), "maximum": build(1)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+", help="own masses in label order, e.g. 3/2")
    parser.add_argument("--parents", required=True, help="parent array as comma-separated integers")
    args = parser.parse_args()
    try:
        result = extrema([int(p) for p in args.parents.split(",")], args.weights)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))
