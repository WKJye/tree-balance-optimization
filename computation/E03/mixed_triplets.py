"""J1 bounds for mixed-degree leaf-labelled trees displaying rooted triples.

A triple a,b,c means LCA(a,b) strictly descends from LCA(a,b,c).
Leaf masses are positive rationals. All internal vertices are unlabelled, have
zero own mass and have at least two children. The program returns an exact
feasible count and certified score intervals. A true_unique_proved witness
gives the exact optimum by its printed log expression. Components of an active
Aho graph remain fixed throughout a single parent's entire child partition.

With n leaves each linear pass costs O(poly(n, number of observations)*4**n)
arithmetic operations in the worst case. Required clades are checked directly
in the full leaf-set DP. For a binary-only instance triplets.py has an exact,
backbone-decomposed, integer/rational solver. No third-party packages needed.

    python3 mixed_triplets.py 1 7 6 4 --triple 1,2,3
    python3 mixed_triplets.py 1 1 1 1 1 --require 1,2,3 --forbid 1,2 --degrees 2,3
    python3 mixed_triplets.py --self-test
"""
import argparse
from decimal import Decimal
from fractions import Fraction
from functools import cache
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E01"))
from arbitrary_weights import ScoreTable, clades, integer_weights


class Incompatible(Exception):
    pass


class ConstrainedScores(ScoreTable):
    def __init__(self, weights, bits, triples, required, forbidden, degrees):
        super().__init__(weights, bits)
        self.degrees = tuple(sorted(set(range(2, self.n+1) if degrees is None else degrees)))
        if any(type(d) is not int or d < 2 for d in self.degrees):
            raise ValueError("All allowed arities must be integers >=2.")
        self.degrees = tuple(d for d in self.degrees if d <= self.n)

        def bit(i):
            if type(i) is not int or not 1 <= i <= self.n:
                raise ValueError(f"Use leaf labels from 1 to {self.n}.")
            return 1 << (i-1)

        def mask(labels):
            value = 0
            for label in labels:
                value |= bit(label)
            if not value:
                raise ValueError("A clade must contain at least one leaf.")
            return value

        self.required = {mask(group) for group in required}
        self.forbidden = {mask(group) for group in forbidden}
        relations = set()
        for a, b, c in triples:
            if len({a,b,c}) != 3:
                raise ValueError("A rooted triple needs three distinct labels.")
            pair = bit(a) | bit(b)
            relations.add((pair | bit(c), pair))
        self.relations = sorted(relations)
        self.components = cache(self._components)
        self.union = cache(self._union)

    def _components(self, scope):
        if scope in self.forbidden:
            return ()
        edges = [pair for triple, pair in self.relations if scope & triple == triple]
        for group in self.required:
            overlap = scope & group
            if overlap and overlap != scope and overlap != group:
                return ()  # required clades can only be disjoint with or nest this node
            if overlap == group and group != scope:
                edges.append(group)
        blocks = [1 << j for j in range(self.n) if scope >> j & 1]
        for edge in edges:
            hit = [b for b in blocks if b & edge]
            if len(hit) >= 2:
                blocks = [b for b in blocks if not b & edge] + [sum(hit)]
        return tuple(sorted(blocks))

    def _union(self, scope, selected):
        if not selected:
            return 0
        bit = selected & -selected
        return self.components(scope)[bit.bit_length()-1] | self.union(scope, selected ^ bit)

    def optimize_linear(self, num, den, minimize, reference=None, distance_charge=0):
        def update(best, value, count, key):
            if best is None or (value < best[0] if minimize else value > best[0]):
                return value, count, key
            if value == best[0]:
                return value, best[1]+count, best[2]
            return best

        @cache
        def tree(scope):
            atoms = self.components(scope)
            if not atoms:
                return None
            if scope.bit_count() == 1:
                return 0, 1, 0
            best = None
            full = (1 << len(atoms))-1
            for d in self.degrees:
                if d > len(atoms):
                    break
                grouping = forest(scope, full, d, d)
                if grouping is not None:
                    value = grouping[0] + den*self.term(self.mass[scope],d) - num*self.mass[scope]
                    if reference is not None:
                        value += den*distance_charge*(-1 if scope in reference else 1)
                    best = update(best, value, grouping[1], d)
            return best

        @cache
        def forest(scope, selected, k, d):
            if k == 1:
                leaf_group = self.union(scope, selected)
                sub = tree(leaf_group)
                if sub is None:
                    return None
                return sub[0]-den*self.term(self.mass[leaf_group],d), sub[1], selected
            best = None
            available = selected ^ (selected & -selected)
            tail = available
            while tail:
                if tail.bit_count() >= k-1:
                    head = selected ^ tail
                    one = forest(scope, head, 1, d)
                    rest = forest(scope, tail, k-1, d) if one is not None else None
                    if rest is not None:
                        best = update(best, one[0]+rest[0], one[1]*rest[1], head)
                tail = (tail-1) & available
            return best

        def recover(scope):
            d = tree(scope)[2]
            if not d:
                return scope.bit_length(), 0, 0
            blocks = (1 << len(self.components(scope)))-1
            numerator, depth = self.term(self.mass[scope],d), self.mass[scope]
            children = []
            for k in range(d,0,-1):
                part = forest(scope, blocks, k, d)[2]
                group = self.union(scope, part)
                witness, sub_num, sub_depth = recover(group)
                children.append(witness)
                numerator += sub_num - self.term(self.mass[group],d)
                depth += sub_depth
                blocks ^= part
            return tuple(children), numerator, depth

        optimum = tree(self.all_leaves)
        if optimum is None:
            forest.cache_clear()
            tree.cache_clear()
            raise Incompatible
        residual, self.last_count, _ = optimum
        witness, numerator, depth = recover(self.all_leaves)
        if reference is not None:
            residual += den*distance_charge*len(reference)
        assert residual == den*(numerator + distance_charge*(
            len(clades(witness)^reference) if reference is not None else 0)) - num*depth
        forest.cache_clear()
        tree.cache_clear()
        return residual, Fraction(numerator,depth), witness


def expression(tree, weights):
    terms = {}
    def visit(node):
        if isinstance(node, int):
            return weights[node-1], 0
        d = len(node)
        children = [visit(c) for c in node]
        total = sum(m for m, depth in children)
        terms[d,total] = terms.get((d,total), 0)+total
        for m, _ in children:
            terms[d,m] = terms.get((d,m),0)-m
        return total, total+sum(depth for m,depth in children)
    _, depth = visit(tree)
    return {"log_terms": [[d,m,c] for (d,m),c in sorted(terms.items()) if c and m != 1],
            "weighted_depth": depth}


def bounds(weights, triples=(), required=(), forbidden=(), *, degrees=None, bits=32):
    if type(bits) is not int or bits < 0:
        raise ValueError("bits must be a nonnegative integer.")
    weights = integer_weights(weights)
    table = ConstrainedScores(weights,bits,triples,required,forbidden,degrees)
    try:
        # Zero objective counts every unordered compatible labelled tree.
        table.optimize_linear(0, 0, True)
        result = {"feasible": True, "compatible_count": table.last_count,
                  "integer_weights": weights, "bits": bits}
        for name, minimize in (("minimum", True), ("maximum", False)):
            end = table.extremum(minimize)
            end.update(expression(end["witness"],weights))
            result[name] = end
        return result
    except Incompatible:
        return {"feasible": False, "compatible_count": 0}
    finally:
        table.components.cache_clear()
        table.union.cache_clear()


def self_test():
    from decimal import localcontext
    from verify_refinement import shapes, local_cost, decimal_ratio
    from random import Random
    rng = Random(3117)
    total_cases = total_trees = 0
    with localcontext() as ctx:
        ctx.prec = 70
        for n in (3,4,5):
            leaves = tuple(range(1,n+1))
            examples = [
                ((),(),(),None), (((1,2,3),),(),(),None),
                (((1,2,3),(1,3,2)),(),(),None), ((),((1,2),(2,3)),(),None),
                ((),(),((1,),),None), ((),(),(leaves,),None), ((),(),(),(3,)),
                (((1,2,3),),((1,2),),((1,2),),None),
            ]
            if n >= 4:
                examples += [(((1,2,3),),(),((1,2),),None),
                             (((2,3,1),),(),((2,3),),(2,3,4))]
            for _ in range(20):
                ts = [rng.sample(leaves,3) for _ in range(rng.randrange(4))]
                required = [rng.sample(leaves,rng.randrange(2,n+1)) for _ in range(rng.randrange(3))]
                forbidden = [rng.sample(leaves,rng.randrange(2,n+1)) for _ in range(rng.randrange(3))]
                examples.append((ts,required,forbidden,None))
            trees = shapes(leaves)
            def clusters(t):
                if isinstance(t,int): return {frozenset((t,))}
                subsets = set().union(*(clusters(c) for c in t))
                return subsets | {frozenset().union(*subsets)}
            def arities(t):
                return set() if isinstance(t,int) else {len(t)}.union(*(arities(c) for c in t))
            weights = list(range(2,n+2))
            masses = {i:Decimal(w) for i,w in zip(leaves,weights)}
            data = []
            for t in trees:
                a,b,_ = local_cost(t,masses)
                data.append((clusters(t), arities(t), a/b))
            for triples,required,banned,degrees in examples:
                allowed = set(range(2,n+1) if degrees is None else degrees)
                req = {frozenset(c) for c in required}
                forb = {frozenset(c) for c in banned}
                def compatible(family, ds):
                    return (ds<=allowed and req<=family and family.isdisjoint(forb)
                            and all(any(a in g and b in g and c not in g for g in family)
                                    for a,b,c in triples))
                scores = [score for family, ds, score in data if compatible(family, ds)]
                ans = bounds(weights,triples,required,banned,degrees=degrees,bits=25)
                assert ans["compatible_count"] == len(scores)
                assert ans["feasible"] == bool(scores)
                total_cases += 1
                total_trees += len(scores)
                if not scores:
                    continue
                for name, op in (("minimum",min),("maximum",max)):
                    r = ans[name]
                    val = op(scores)
                    lo,hi = map(decimal_ratio,r["interval"])
                    eps = Decimal("1e-45")
                    assert lo-eps <= val <= hi+eps
                    assert compatible(clusters(r["witness"]), arities(r["witness"]))
                    a,b,_ = local_cost(r["witness"],masses)
                    approx = a/b
                    pieces = (Decimal(c)*Decimal(m).ln()/Decimal(d).ln() for d,m,c in r["log_terms"])
                    assert abs(approx-sum(pieces,Decimal(0))/r["weighted_depth"]) < eps
                    assert abs(approx-val) <= decimal_ratio(r["witness_additive_error"])+eps
                    if r["true_unique_proved"]:
                        assert sum(abs(score-val)<eps for score in scores) == 1
    print(f"PASS: {total_cases} cases with 3–5 leaves, {total_trees} feasible trees across cases.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("weights", nargs="*")
    for name in ("triple","require","forbid"):
        parser.add_argument("--"+name,action="append",default=[],help="comma-separated labels; repeatable")
    parser.add_argument("--degrees",help="comma-separated permissible arities (default all >=2)")
    parser.add_argument("--bits",type=int,default=32)
    parser.add_argument("--self-test",action="store_true")
    args = parser.parse_args()
    try:
        if args.self_test:
            self_test()
        else:
            def ids(s):
                return tuple(int(x) for x in s.split(",") if x)
            ans = bounds(args.weights, map(ids,args.triple), map(ids,args.require), map(ids,args.forbid),
                         degrees=ids(args.degrees) if args.degrees else None, bits=args.bits)
            print(json.dumps(ans,default=str,indent=2))
    except (ValueError, ZeroDivisionError) as e:
        parser.error(str(e))
