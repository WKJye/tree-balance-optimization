"""Run independent small exhaustive checks with: python3 verify_solvers.py."""
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from operator import add

from optimize import Problem
from refine import extrema


def layout(parents):
    """Return children, depths and a postorder for a connected parent array."""
    children = [[] for _ in range(len(parents) + 1)]
    for label, p in enumerate(parents, 1):
        children[p].append(label)
    if len(children[0]) != 1:
        return None
    order = children[0].copy()
    depth = [0] * len(children)
    for u in order:
        for v in children[u]:
            depth[v] = depth[u] + 1
            order.append(v)
    return (children, depth, order[::-1]) if len(order) == len(parents) else None


def labelled_trees(n):
    labels = range(1, n + 1)
    for root in labels:
        choices = [(0,) if i == root else [j for j in labels if j != i] for i in labels]
        for parents in product(*choices):
            tree = layout(parents)
            if tree:
                yield parents, tree


def admissible(parents, tree, w, options):
    children, _, _ = tree
    if options.get('root') and parents.index(0) + 1 != options['root']:
        return False
    degree = [len(c) for c in children]
    allowed = options.get('degrees', range(2, len(parents)))
    for i, mass in enumerate(w, 1):
        if degree[i] and (degree[i] not in allowed or i in options.get('leaves', ())):
            return False
        if not degree[i] and (not mass or i in options.get('internal', ())):
            return False
    for a, b in options.get('parents', ()):
        if parents[b - 1] != a:
            return False
    for a, b in options.get('ancestors', ()):
        b = parents[b - 1]
        while b and b != a:
            b = parents[b - 1]
        if not b:
            return False
    return all(degree[i] == d for i, d in options.get('outdegrees', ()))


def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


@cache
def log(x):
    return decimal(x).ln()


def evaluate(tree, weights):
    """Compute weighted Shannon entropies directly from child probabilities."""
    children, depth, postorder = tree
    masses = [0, *weights]
    denominator = sum(w * d for w, d in zip(weights, depth[1:]))
    numerator = Decimal(0)
    splits = []
    for u in postorder:
        branch = tuple(masses[v] for v in children[u])
        if branch:
            splits.append(branch)
            total = sum(branch)
            masses[u] += total
            if len(branch) > 1:
                numerator += sum(decimal(s) * log(Fraction(total, s)) for s in branch) / log(len(branch))
    return numerator / decimal(denominator), denominator, splits


def check_problem(w, options, base=None):
    rows = {p: evaluate(tree, w) for p, tree in labelled_trees(len(w))
            if admissible(p, tree, w, options)}
    solver = Problem(w, **options)
    all_trees = solver.linear(minimize=True, combine=add, local=lambda *_: 0, child=lambda *_: 0)
    assert (all_trees[1] if all_trees else 0) == len(rows)
    for value in (0, 1):
        hits = set()
        for parents, (_, _, splits) in rows.items():
            if all((len(g) == 1 if value == 0 else len(g) >= 2 and min(g) == max(g))
                   for g in splits):
                hits.add(parents)
        result = solver.endpoint(value)
        assert result['count'] == len(hits)
        assert (tuple(result['parents']) in hits) if hits else result['parents'] is None
    if not rows:
        try:
            solver.certify()
        except ValueError as error:
            assert 'No feasible' in str(error)
        else:
            raise AssertionError('Infeasible topology accepted')
        return 0

    certified = solver.certify(bits=20)
    exact = solver.exact(base) if base else None
    tol = Decimal('1e-51')
    for key, op in [('minimum', min), ('maximum', max)]:
        item = certified[key]
        target = op(score for score, _, _ in rows.values())
        lo, hi = map(decimal, item['interval'])
        assert lo - tol <= target <= hi + tol
        witness = tuple(item['parents'])
        assert abs(rows[witness][0] - target) <= decimal(item['witness_additive_error']) + tol
        if item['true_unique_proved']:
            assert [p for p, (s, _, _) in rows.items() if abs(s - target) < tol] == [witness]
        if exact:
            result = exact[key]
            hits = set()
            # L=2 clears the local log-base conversion for arities 2 and 4;
            # the base-three test uses ternary splits only and L=1.
            L = 2 if base == 2 else 1
            for p, (_, depth, splits) in rows.items():
                ratio = Fraction(1)
                for g in splits:
                    if len(g) > 1:
                        power = 1 if len(g) == 4 else L
                        for s in g:
                            ratio *= Fraction(sum(g), s) ** (power * s)
                left = result['R'] ** (L * depth)
                right = ratio ** (result['L'] * result['B'])
                assert (left <= right if key == 'minimum' else left >= right)
                if left == right:
                    hits.add(p)
            assert tuple(result['parents']) in hits and len(hits) == result['count']
    return len(rows)


@cache
def merge_costs(masses):
    """All weighted-depth costs, independently trying every next binary merge."""
    if len(masses) == 1:
        return {0}
    costs = set()
    for i, j in combinations(range(len(masses)), 2):
        total = masses[i] + masses[j]
        other = [x for k, x in enumerate(masses) if k != i and k != j]
        costs.update(total + cost for cost in merge_costs(tuple(sorted(other + [total]))))
    return costs


def check_refinement(parents, w):
    tree = layout(parents)
    _, _, splits = evaluate(tree, w)
    smallest = largest = 0
    for branch in splits:
        costs = merge_costs(tuple(sorted(branch))) if len(branch) > 1 else {sum(branch)}
        smallest += min(costs)
        largest += max(costs)
    result = extrema(parents, w)
    numerator = sum(decimal(Fraction(t['coefficient'])) * log(Fraction(t['mass'])) / log(2)
                    for t in result['numerator_log2_terms'])
    auxiliaries = sum(max(0, len(g) - 2) for g in splits)
    for key, expected in [('minimum', largest), ('maximum', smallest)]:
        refined = result[key]['parents']
        n = len(w)
        child_tree = layout(refined)
        assert child_tree and len(refined) == n + auxiliaries
        assert all(len(c) <= 2 for c in child_tree[0][1:])
        assert all(len(c) == 2 for c in child_tree[0][n + 1:])
        for i, original in enumerate(parents):
            p = refined[i]
            while p > n:
                p = refined[p - 1]
            assert p == original
        score, depth, _ = evaluate(child_tree, list(w) + [0] * auxiliaries)
        assert depth == expected == Fraction(result[key]['weighted_depth'])
        assert abs(score * decimal(depth) - numerator) < Decimal('1e-51')


def partitions(labels, q):
    if not labels:
        yield ()
        return
    for others in combinations(labels[1:], q - 1):
        group = (labels[0], *others)
        for tail in partitions(tuple(i for i in labels if i not in group), q):
            yield (group, *tail)


def check_two_levels(w, q, equal_possible):
    m = len(w) // q
    c = 2
    total = sum(w)
    groups = list(partitions(tuple(range(len(w))), q))
    def pattern(grouping):
        return tuple(sorted(tuple(sorted(w[i] for i in g)) for g in grouping))
    scores = {}
    for grouping in groups:
        values = pattern(grouping)
        if values not in scores:
            parents = [0] + [1] * m + [j + 2 for j in range(m) for _ in range(q)]
            masses = [7] + [c] * m + [x for group in values for x in group]
            scores[values] = evaluate(layout(parents), masses)[0]
    def best(op):
        target = op(scores.values())
        return {g for g, score in scores.items() if abs(score - target) < Decimal('1e-51')}
    ordered = tuple(sorted(range(len(w)), key=w.__getitem__))
    assert best(max) == {pattern([ordered[i:i+q] for i in range(0, len(w), q)])}
    minimum = best(min)
    if q == 2:
        assert minimum == {pattern([(ordered[j], ordered[-j-1]) for j in range(m)])}
    equal = {g for g in scores if all(sum(group) * m == total for group in g)}
    assert bool(equal) == equal_possible
    # The analytic lower bound evaluates the convex group-sum term at its mean.
    def h(x):
        return decimal(x) * log(x)
    mean = Fraction(total, m)
    root_mass = m*c + total
    lower = ((h(root_mass) - m*h(mean + c)) / log(m)
             + (m*h(mean) - sum(h(x) for x in w)) / log(q)) / (root_mass + total)
    gap = min(scores.values()) - lower
    if equal:
        assert minimum == equal and abs(gap) < Decimal('1e-51')
    else:
        assert gap > Decimal('1e-51')
    return len(groups)


def main():
    cases = [
        ([2, 1], {'degrees': [1]}, 2),
        ([1, 1, 1, 1, 1], {'degrees': [1, 2, 4]}, 2),
        ([2, 3, 5, 7], {'degrees': [3]}, 3),
        ([4, 2, 5, 3, 1], {}, None),
        ([3, 2, 5, 4, 9, 6], {'root': 2, 'degrees': [1, 2, 3], 'internal': [1],
         'leaves': [4, 6], 'ancestors': [(2, 3), (1, 4)], 'parents': [(1, 5)],
         'outdegrees': [(2, 2)]}, None),
        ([0, 2, 3, 1, 4], {'root': 1, 'internal': [2], 'degrees': [2]}, 2),
        ([1, 2, 3, 4], {'degrees': [1, 2], 'ancestors': [(2, 3), (3, 2)]}, None),
    ]
    with localcontext() as ctx:
        ctx.prec = 65
        counts = [check_problem(*case) for case in cases]
        assert all(counts[:-1]) and counts[-1] == 0
        refinements = [
            ([0, 1, 1, 1, 1, 2, 2, 2], [3, Fraction(3, 2), 1, 4, 2, 3, 1, 7]),
            ([3, 1, 0, 3, 3, 3, 3], [2, 6, 4, 1, 3, 2, 9]),
            ([0, 1, 2], [7, 3, 1]),
        ]
        for parents, weights in refinements:
            check_refinement(parents, weights)
        families = [
            ((1, 1, 1, 2, 3, 5, 5, 7), 2, False),
            ((1, 2, 3, 4, 5, 6), 2, True),
            ((1, 1, 1, 2, 2, 2, 3, 3, 3), 3, True),
            ((1, 1, 1, 1, 1, 1, 1, 1, 4), 3, False),
        ]
        group_counts = [check_two_levels(*family) for family in families]
    print(f"optimize: {len(cases)} cases, feasible labelled-tree counts {counts}")
    print(f"refine: {len(refinements)} fixed trees verified against all local binary merges")
    print(f"two levels: {len(families)} cases, unordered leaf-grouping counts {group_counts}")


if __name__ == '__main__':
    main()
