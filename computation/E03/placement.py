"""Sharp J1 bounds on binary trees whose restriction displays a given backbone.

The backbone is a nested JSON array with integer leaf labels. Weights are in
label order (1-based), including leaves absent from the backbone. All internal
weights are zero. A witness is a parent array, with leaves first and 0 for root.

    python3 placement.py '[[1,2],3]' 1 7 6 4
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import json


def submasks(mask):
    """Nonempty subsets, including mask."""
    part = mask
    while part:
        yield part
        part = (part - 1) & mask


def splits(mask):
    """Each split into two nonempty unordered parts, exactly once."""
    mobile = mask ^ (mask & -mask)
    for right in submasks(mobile):
        yield mask ^ right, right


@dataclass
class Core:
    mass: Fraction
    label: int = 0
    group: dict | None = None
    mask: int = 0


def backbone_states(tree, weights):
    """Index each observed leaf and each union of siblings once."""
    cores = [Core(Fraction(0))]
    seen = set()
    roots = []
    stack = [(False, tree)]
    while stack:
        join, node = stack.pop()
        if join:
            children = roots[-node:]
            del roots[-node:]
            group = {1 << j: u for j, u in enumerate(children)}
            full = (1 << node) - 1
            for mask in range(1, full + 1):
                if mask in group:
                    continue
                bit = mask & -mask
                mass = cores[group[bit]].mass + cores[group[mask ^ bit]].mass
                group[mask] = len(cores)
                cores.append(Core(mass, group=group, mask=mask))
            roots.append(group[full])
        elif type(node) is int:
            if not 1 <= node <= len(weights) or node in seen:
                raise ValueError("Backbone labels must be distinct and in 1..n.")
            seen.add(node)
            roots.append(len(cores))
            cores.append(Core(weights[node - 1], label=node))
        elif isinstance(node, (tuple, list)) and len(node) >= 2:
            stack.append((True, len(node)))
            stack.extend((False, child) for child in reversed(node))
        else:
            raise ValueError("Use a leaf label or a list of at least two children.")
    return cores, roots[0], [i for i in range(1, len(weights) + 1) if i not in seen]


@dataclass
class Entry:
    depth: Fraction
    count: int
    children: tuple | None


def bounds(backbone, weights):
    """Exact extrema, labelled tie counts and one witness per endpoint."""
    weights = list(weights)
    if any(isinstance(w, (bool, float)) for w in weights):
        raise ValueError("Give exact weights as integers, decimal or fraction strings.")
    weights = list(map(Fraction, weights))
    n = len(weights)
    if n < 2 or min(weights) <= 0:
        raise ValueError("At least two positive leaf weights are required.")
    cores, root, missing = backbone_states(backbone, weights)
    # Without observations on their positions, equally heavy missing taxa are
    # interchangeable in the objective. Keep their labels for counts and witnesses.
    same = len(missing) >= 2 and len({weights[x - 1] for x in missing}) == 1
    if same:
        full = len(missing)
        masses = [j * weights[missing[0] - 1] for j in range(full + 1)]
    else:
        full = (1 << len(missing)) - 1
        masses = [Fraction(0)] * (full + 1)
        for mask in range(1, full + 1):
            bit = mask & -mask
            masses[mask] = masses[mask ^ bit] + weights[missing[bit.bit_length() - 1] - 1]

    def allocations(state):
        """(left, right, labelled choices, choices sending a fixed taxon left)."""
        if same:
            ways = 1
            for j in range(state + 1):
                anchored = ways * j // state if state else 0
                yield j, state - j, ways, anchored
                if j < state:
                    ways = ways * (state - j) // (j + 1)
        else:
            yield 0, state, 1, 0
            first = state & -state
            for part in submasks(state):
                yield part, state ^ part, 1, int(bool(part & first))

    def optimize(max_depth):
        table = {}

        def update(key, increment, left, right, ways):
            a, b = table[left], table[right]
            depth = increment + a.depth + b.depth
            best = table.get(key)
            if best is None or (depth > best.depth if max_depth else depth < best.depth):
                table[key] = Entry(depth, ways * a.count * b.count, (left, right))
            elif depth == best.depth:
                best.count += ways * a.count * b.count

        # Core 0 contains only missing leaves.
        for mask in range(1, full + 1):
            if (mask == 1 if same else mask.bit_count() == 1):
                table[0, mask] = Entry(Fraction(0), 1, None)
            for left, right, _, anchored in allocations(mask):
                if right and anchored:
                    update((0, mask), masses[mask], (0, left), (0, right), anchored)

        for i, core in enumerate(cores[1:], 1):
            # Two known sides strictly decrease the core; one known side
            # keeps the core and strictly decreases the subset of missing taxa.
            for mask in range(full + 1):
                key = (i, mask)
                mass = core.mass + masses[mask]
                if mask == 0 and core.label:
                    table[key] = Entry(Fraction(0), 1, None)
                if core.group is not None:
                    for a, b in splits(core.mask):
                        left, right = core.group[a], core.group[b]
                        for part, rest, ways, _ in allocations(mask):
                            update(key, mass, (left, part), (right, rest), ways)
                for part, rest, ways, _ in allocations(mask):
                    if part:
                        update(key, mass, (i, rest), (0, part), ways)

        best = table[root, full]
        parents = [0] * (2 * n - 1)
        next_internal = n
        equal_labels = iter(missing)
        stack = [((root, full), 0)]
        while stack:
            key, parent = stack.pop()
            children = table[key].children
            if children is None:
                i, mask = key
                if i:
                    label = cores[i].label
                else:
                    label = next(equal_labels) if same else missing[mask.bit_length() - 1]
            else:
                next_internal += 1
                label = next_internal
                stack.extend((child, label) for child in reversed(children))
            parents[label - 1] = parent
        return {"weighted_depth": str(best.depth), "count": best.count, "parents": parents}

    total = sum(weights)
    coefficients = Counter({total: total})
    for w in weights:
        coefficients[w] -= w
    terms = [{"mass": str(m), "coefficient": str(c)} for m, c in sorted(coefficients.items())
             if c and m != 1]
    return {"unplaced": missing, "numerator_log2_terms": terms,
            "minimum": optimize(True), "maximum": optimize(False)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("backbone", help="nested JSON tree on a subset of the leaf labels")
    parser.add_argument("weights", nargs="+")
    args = parser.parse_args()
    try:
        result = bounds(json.loads(args.backbone), args.weights)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))
