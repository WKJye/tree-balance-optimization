"""Exact J1 endpoints for binary trees subject to rooted triples and clades.

Leaf labels start at 1. A triple (a,b,c) means ab|c. Internal weights are zero.
Child order does not distinguish trees. Counts always distinguish leaf labels.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from graphlib import CycleError, TopologicalSorter


@dataclass(frozen=True)
class End:
    depth: Fraction
    count: int
    tree: object


@dataclass(frozen=True)
class State:
    total: int
    shortest: End
    longest: End


def improve(best, a, b, mass, minimize):
    depth = mass + a.depth + b.depth
    count = a.count * b.count
    if best is None or (depth < best.depth if minimize else depth > best.depth):
        return End(depth, count, (a.tree, b.tree))
    if depth == best.depth:
        return End(depth, count + best.count, best.tree)
    return best


def local_bounds(atoms, masses, triples, forbidden):
    """Optimize one backbone polytomy; each atom already holds its own bounds."""
    full = (1 << len(atoms)) - 1
    mass = [Fraction(0)] * (full + 1)
    for mask in range(1, full + 1):
        bit = mask & -mask
        mass[mask] = mass[mask ^ bit] + masses[bit.bit_length() - 1]

    @cache
    def solve(mask):
        if mask in forbidden:
            return None
        if mask.bit_count() == 1:
            return atoms[mask.bit_length() - 1]
        # An active xy|z forces x and y into one side of this root split.
        components = [1 << i for i in range(len(atoms)) if mask & (1 << i)]
        for scope, pair in triples:
            if scope & mask == scope:
                indices = [j for j, block in enumerate(components) if block & pair]
                if len(indices) == 2:
                    i, j = indices
                    components[i] |= components.pop(j)
        # Keep the first component on the left to avoid counting mirror images.
        right_sides = [0]
        for block in components[1:]:
            right_sides += [part | block for part in right_sides]
        shortest = longest = None
        total = 0
        for right in right_sides[1:]:
            a = solve(mask ^ right)
            if a is None:
                continue
            b = solve(right)
            if b is None:
                continue
            total += a.total * b.total
            shortest = improve(shortest, a.shortest, b.shortest, mass[mask], True)
            longest = improve(longest, a.longest, b.longest, mass[mask], False)
        return State(total, shortest, longest) if total else None

    answer = solve(full)
    solve.cache_clear()
    return answer


def exact_weights(weights):
    weights = tuple(weights)
    if any(isinstance(w, (float, bool)) for w in weights):
        raise ValueError("Use exact rational weights or decimal strings.")
    weights = tuple(map(Fraction, weights))
    if len(weights) < 2 or min(weights) <= 0:
        raise ValueError("Supply at least two leaves, all of positive weight.")
    return weights


def leaf_bit(i, n):
    if type(i) is not int or not 1 <= i <= n:
        raise ValueError(f"Leaf labels must be integers from 1 to {n}.")
    return 1 << (i - 1)


def comb_bound(weights, triples=(), required=()):
    """Decide whether a compatible tree attains the unconstrained lower bound."""
    weights = exact_weights(weights)
    n = len(weights)
    labels = set(range(1, n + 1))
    graph = TopologicalSorter()
    for i in sorted(labels):
        graph.add(i, *(j for j in labels if weights[j-1] < weights[i-1]))
    for a, b, c in triples:
        for node in (a, b, c):
            leaf_bit(node, n)
        if len({a, b, c}) != 3:
            raise ValueError("A rooted triple uses three distinct leaves.")
        graph.add(a, c)
        graph.add(b, c)
    for group in required:
        group = set(group)
        if not group:
            raise ValueError("An observed clade must be nonempty.")
        for i in group:
            leaf_bit(i, n)
        if len(group) > 1:
            outside = labels - group
            for i in group:
                graph.add(i, *outside)
    # Even if compatibility fails, this is the exact depth without observations.
    baseline = sum(min(i, n-1)*w for i, w in enumerate(sorted(weights), 1))
    try:
        order = tuple(graph.static_order())
    except CycleError:
        return {"attained": False, "unconstrained_weighted_depth": str(baseline)}
    tree = (order[-2], order[-1])
    for i in reversed(order[:-2]):
        tree = i, tree
    return {"attained": True, "unconstrained_weighted_depth": str(baseline),
            "shallow_to_deep": order, "tree": tree}


def bounds(weights, triples=(), required=(), forbidden=()):
    """Return exact scores as a shared log2 numerator and two rational depths."""
    weights = exact_weights(weights)
    n = len(weights)
    full = (1 << n) - 1

    def leaf(i):
        return leaf_bit(i, n)

    def clade(labels):
        mask = 0
        for i in labels:
            mask |= leaf(i)
        if not mask:
            raise ValueError("An observed clade must be nonempty.")
        return mask

    clusters = {full, *(1 << i for i in range(n))}
    clusters.update(clade(group) for group in required)
    banned = {clade(group) for group in forbidden}
    relations = set()
    for a, b, c in triples:
        x, y, z = leaf(a), leaf(b), leaf(c)
        if len({x, y, z}) != 3:
            raise ValueError("A rooted triple uses three distinct leaves.")
        relations.add((min(x, y), max(x, y), z))
    empty = {"feasible": False, "compatible_count": 0}
    if banned & clusters:
        return empty
    ordered = sorted(clusters, key=lambda mask: (mask.bit_count(), mask))
    children = {mask: [] for mask in ordered}
    for i, mask in enumerate(ordered[:-1]):
        parent = next(p for p in ordered[i+1:] if mask & p == mask)
        children[parent].append(mask)
    for mask, parts in children.items():
        covered = 0
        for child in parts:
            if covered & child:  # Crossing required clades.
                return empty
            covered |= child
        if parts and covered != mask:
            return empty

    def smallest_container(mask):
        return next(p for p in ordered if p & mask == mask)

    triple_at = {mask: set() for mask in ordered}
    for x, y, z in relations:
        parent = smallest_container(x | y | z)

        def part(bit):
            return 1 << next(i for i, block in enumerate(children[parent]) if bit & block)

        a, b, c = part(x), part(y), part(z)
        if a == b:
            continue
        if c in (a, b):
            return empty
        triple_at[parent].add((a | b | c, a | b))
    forbidden_at = {mask: set() for mask in ordered}
    for group in banned:
        parent = smallest_container(group)
        selected = 0
        for i, child in enumerate(children[parent]):
            hit = group & child
            if hit and hit != child:
                break  # The forbidden set crosses a required child and is impossible.
            if hit:
                selected |= 1 << i
        else:
            forbidden_at[parent].add(selected)

    states = {}
    masses = {}
    for node in ordered:
        kids = children[node]
        if not kids:
            label = node.bit_length()
            endpoint = End(Fraction(0), 1, label)
            states[node] = State(1, endpoint, endpoint)
            masses[node] = weights[label - 1]
        else:
            parts = [masses[c] for c in kids]
            masses[node] = sum(parts)
            states[node] = local_bounds([states[c] for c in kids], parts,
                                        triple_at[node], forbidden_at[node])
            if states[node] is None:
                return empty

    def export(endpoint):
        return {"weighted_depth": str(endpoint.depth), "count": endpoint.count,
                "tree": endpoint.tree}

    coefficients = {masses[full]: masses[full]}
    for w in weights:
        coefficients[w] = coefficients.get(w, 0) - w
    root = states[full]
    return {
        "feasible": True,
        "compatible_count": root.total,
        "numerator_log2_terms": [
            {"mass": str(w), "coefficient": str(c)}
            for w, c in sorted(coefficients.items()) if w != 1 and c
        ],
        "minimum": export(root.longest),
        "maximum": export(root.shortest),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+", help="positive rational weights, in label order")
    parser.add_argument("--comb", action="store_true",
                        help="test attainment of the unconstrained lower bound (positive observations)")
    for flag in ("triple", "require", "forbid"):
        parser.add_argument("--" + flag, action="append", default=[],
                            help="comma-separated leaf labels; repeat for additional observations")
    args = parser.parse_args()
    try:
        def groups(values):
            return [list(map(int, value.split(","))) for value in values]
        if args.comb:
            if args.forbid:
                parser.error("The --comb test accepts positive observations only.")
            result = comb_bound(args.weights, groups(args.triple), groups(args.require))
        else:
            result = bounds(args.weights, groups(args.triple), groups(args.require), groups(args.forbid))
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
