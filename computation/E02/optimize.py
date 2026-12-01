"""E02. Optimize the original J1 on trees with prescribed masses on all nodes.

Examples (node labels start at 1, and a witness lists the parent of each node;
0 identifies the root):
  python3 optimize.py 1 1 2 3 4 --root 1 --degrees 2,3 --ancestor 2:5
  python3 optimize.py 0 2 2 3 4 --internal 1,2 --degrees 2 --exact-base 2
  python3 optimize.py 2 2 3 4 --degrees 1,2,3 --endpoints
All arithmetic certificates use just the Python standard library.
"""
import argparse
from decimal import Context, Decimal, ROUND_HALF_EVEN
from fractions import Fraction
from functools import cache
import json
from math import gcd, lcm
from operator import add, mul


def normalize(weights):
    weights = list(weights)
    if any(isinstance(x, (float, bool)) for x in weights):
        raise ValueError("Give exact weights as integers, decimals, or fraction strings.")
    values = [Fraction(x) for x in weights]
    if len(values) < 2 or min(values) < 0 or max(values) <= 0:
        raise ValueError("At least two nodes with nonnegative masses and some positive mass are needed.")
    denominator = lcm(*(x.denominator for x in values))
    integers = [x.numerator * (denominator // x.denominator) for x in values]
    divisor = gcd(*integers)
    return [x // divisor for x in integers]


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Problem:
    """Labelled, unordered rooted trees. All actual terminal nodes must be positive."""
    def __init__(self, weights, *, root=None, leaves=(), internal=(), degrees=None,
                 ancestors=(), parents=(), outdegrees=()):
        self.weights = normalize(weights)
        self.n = len(self.weights)
        self.full = (1 << self.n) - 1

        def index(i):
            if type(i) is not int or not 1 <= i <= self.n:
                raise ValueError("Node labels must be integers from 1 to the node count.")
            return i - 1

        self.root = None if root is None else index(root)
        self.leaves = {index(i) for i in leaves}
        self.internal = {index(i) for i in internal}
        self.internal.update(i for i, w in enumerate(self.weights) if w == 0)
        self.fixed_degree = {}
        for label, d in outdegrees:
            i = index(label)
            if type(d) is not int or not 0 <= d < self.n:
                raise ValueError("A fixed outdegree must be between 0 and n-1.")
            if i in self.fixed_degree and self.fixed_degree[i] != d:
                raise ValueError("A node cannot have two different fixed outdegrees.")
            self.fixed_degree[i] = d
            (self.internal if d else self.leaves).add(i)
        if self.leaves & self.internal:
            raise ValueError("Conflicting node roles, or a zero-weight terminal leaf.")
        self.degrees = tuple(range(2, self.n)) if degrees is None else tuple(sorted(set(degrees)))
        if any(type(d) is not int or d < 1 for d in self.degrees):
            raise ValueError("Positive internal outdegrees are required; supply 1 to allow unary nodes.")
        self.degrees = tuple(d for d in self.degrees if d < self.n)
        self.required = [0] * self.n
        self.known_parent = {}
        pairs = list(ancestors)
        for a, b in parents:
            i, j = index(a), index(b)
            if j in self.known_parent and self.known_parent[j] != i:
                raise ValueError("A node cannot have two different parents.")
            self.known_parent[j] = i
            pairs.append((a, b))
        for a, b in pairs:
            i, j = index(a), index(b)
            if i == j:
                raise ValueError("An ancestor must be distinct from its descendant.")
            self.required[i] |= 1 << j
        self.mass = [0] * (self.full + 1)
        for mask in range(1, self.full + 1):
            bit = mask & -mask
            self.mass[mask] = self.mass[mask ^ bit] + self.weights[bit.bit_length() - 1]
        total = sum(self.weights)
        root_limit = max(self.weights) if self.root is None else self.weights[self.root]
        self.lower_B = max(1, total - root_limit)
        self.upper_B = (self.n - 1) * (total if self.root is None else total - root_limit)

        @cache
        def roots(mask):
            # A prescribed edge crossing into a subtree must enter at its root.
            entrants = [j for j, i in self.known_parent.items()
                        if (mask >> j) & 1 and not (mask >> i) & 1]
            if len(entrants) > 1:
                return 0
            available = mask if not entrants else 1 << entrants[0]
            if mask == self.full and self.root is not None:
                available &= 1 << self.root
            return sum(1 << r for r in indices(available) if not self.required[r] & ~mask)

        self.roots = roots

    def linear(self, *, minimize, combine, local, child, endpoint=None):
        """Subset Bellman pass, using an additive or positive multiplicative objective.

        local(mask,r,t,d) is this root's reward before child charges;
        child(m,d) is its contribution for one child subtree of total mass m.
        Each state stores an optimum, its number of attaining ordered-by-label
        decompositions, and one backpointer. Counts refer to unordered trees.
        """
        def choose(best, value, count, choice):
            if best is None or (value < best[0] if minimize else value > best[0]):
                return value, count, choice
            if value == best[0]:
                return value, count + best[1], best[2]
            return best

        @cache
        def tree(mask):
            best = None
            for r in indices(self.roots(mask)):
                rest = mask ^ (1 << r)
                if not rest:
                    if r not in self.internal:
                        best = choose(best, local(mask, r, 0, 0), 1, (r, 0))
                    continue
                if r in self.leaves:
                    continue
                for d in self.degrees:
                    if d > rest.bit_count():
                        break
                    if r in self.fixed_degree and self.fixed_degree[r] != d:
                        continue
                    if (endpoint == 0 and d != 1) or (endpoint == 1 and d == 1):
                        continue
                    group = forest(rest, d, d)
                    if group is not None:
                        value = combine(local(mask, r, self.mass[rest], d), group[0])
                        best = choose(best, value, group[1], (r, d))
            return best

        @cache
        def forest(mask, k, d):
            if k == 1:
                item = tree(mask)
                if item is None:
                    return None
                return combine(item[0], child(self.mass[mask], d)), item[1], mask
            best = None
            remaining = mask ^ (mask & -mask)
            sub = remaining
            while sub:
                first = mask ^ sub
                if sub.bit_count() >= k - 1 and (endpoint != 1 or self.mass[first]*k == self.mass[mask]):
                    one = forest(first, 1, d)
                    if one is not None:
                        tail = forest(sub, k - 1, d)
                        if tail is not None:
                            best = choose(best, combine(one[0], tail[0]), one[1]*tail[1], first)
                sub = (sub - 1) & remaining
            return best

        root_result = tree(self.full)
        if root_result is None:
            tree.cache_clear()
            forest.cache_clear()
            return None
        parents = [0] * self.n
        records = []

        def recover(mask, parent):
            r, d = tree(mask)[2]
            parents[r] = parent
            rest = mask ^ (1 << r)
            parts = []
            for k in range(d, 0, -1):
                part = forest(rest, k, d)[2]
                parts.append(part)
                recover(part, r + 1)
                rest ^= part
            records.append((r, mask, tuple(parts)))

        recover(self.full, 0)
        result = (root_result[0], root_result[1], parents, records)
        tree.cache_clear()
        forest.cache_clear()
        return result

    def endpoint(self, value):
        """Count all trees attaining exactly 0 or exactly 1 and return one of them."""
        if value not in (0, 1):
            raise ValueError("Endpoint must be 0 or 1.")
        result = self.linear(minimize=True, combine=add, local=lambda *_: 0,
                             child=lambda *_: 0, endpoint=value)
        return {"count": result[1] if result else 0, "parents": result[2] if result else None}

    def exact(self, base=2):
        """Exact global extrema and tie counts for arities that are powers of base, plus unary."""
        if type(base) is not int or base < 2:
            raise ValueError("The logarithm base must be an integer >=2.")
        degrees = {}
        for d in self.degrees:
            if d == 1:
                continue
            x, j = d, 0
            while x % base == 0:
                x //= base
                j += 1
            if x != 1:
                raise ValueError("Every allowed non-unary outdegree must be a power of the chosen base.")
            degrees[d] = j
        L = lcm(*degrees.values())

        # B is additive, so its two extrema need only small integer comparisons.
        # When they agree, J is strictly increasing in R on the entire feasible family.
        depth_bounds = []
        for minimize in (True, False):
            result = self.linear(minimize=minimize, combine=add, local=lambda mask, r, t, d: t,
                                 child=lambda m, d: 0)
            if result is None:
                raise ValueError("No feasible rooted tree.")
            depth_bounds.append(result[0])
        fixed_depth = depth_bounds[0] == depth_bounds[1]

        @cache
        def factor(m, d):
            return 1 if d <= 1 else m ** (m * (L // degrees[d]))

        def extremum(minimize):
            R0, B0 = Fraction(1), 1
            calls = 0
            while True:
                calls += 1

                @cache
                def root_charge(t, d):
                    return Fraction(factor(t,d)**B0, 1) / R0**t

                @cache
                def child_charge(m, d):
                    return Fraction(1, factor(m,d)**B0)

                result = self.linear(minimize=minimize, combine=mul,
                    local=lambda mask, r, t, d: root_charge(t,d), child=child_charge)
                if result is None:
                    raise ValueError("No feasible rooted tree.")
                residual, count, parents, records = result
                R, B = Fraction(1), 0
                for r, mask, kids in records:
                    d = len(kids)
                    t = self.mass[mask] - self.weights[r]
                    R *= factor(t, d)
                    B += t
                    for block in kids:
                        R /= factor(self.mass[block], d)
                assert B > 0 and R**B0 / R0**B == residual
                # The first pass starts at R0=B0=1 and optimizes R directly.
                if fixed_depth or residual == 1:
                    return {"R": R, "L": L, "B": B, "base": base, "parents": parents,
                            "count": count, "linear_evaluations": calls}
                R0, B0 = R, B

        return {"score_formula": "ln(R)/(L*B*ln(base))", "depth_evaluations": len(depth_bounds),
                "minimum": extremum(True),
                "maximum": extremum(False), "integer_weights": self.weights}

    def certify(self, bits=32):
        """Rigorous enclosures and optional strict uniqueness certificate for arbitrary degrees."""
        if type(bits) is not int or bits < 0:
            raise ValueError("bits must be a nonnegative integer.")
        Q = 1 << bits
        C = 2 * (self.n - 1)
        H = self.upper_B

        @cache
        def ln_bounds(x, precision):
            ctx = Context(prec=precision, rounding=ROUND_HALF_EVEN)
            z = Decimal(x).ln(context=ctx)
            return Fraction(ctx.next_minus(z)), Fraction(ctx.next_plus(z))

        @cache
        def term(m, d):
            if d <= 1 or m <= 1:
                return 0
            precision = (Q * self.mass[-1]).bit_length() // 3 + 16
            while True:
                a, b = ln_bounds(m, precision)
                e, f = ln_bounds(d, precision)
                lo, hi = Q*m*a/f, Q*m*b/e
                mid = round((lo + hi)/2)
                if lo >= mid-1 and hi <= mid+1:
                    return mid
                precision *= 2

        def extremum(minimize):
            def query(p, q, reference=None, charge=0):
                def local(mask, r, t, d):
                    val = q*term(t,d)-p*t
                    if reference is not None and reference[r] != mask:
                        val += q*charge
                    return val
                res = self.linear(minimize=minimize, combine=add, local=local,
                                  child=lambda m,d: -q*term(m,d))
                if res is None:
                    raise ValueError("No feasible rooted tree.")
                return res

            grid = H*H + 1
            low, high = -C*grid, (Q+C)*grid
            calls = 0
            while high - low > 1:
                mid = (low + high)//2
                result = query(mid, grid)
                calls += 1
                if result[0] == 0:
                    break
                if result[0] > 0:
                    low = mid
                else:
                    high = mid
            else:
                result = query(high if minimize else low, grid)
                calls += 1
            _, _, parents, records = result
            B = sum(self.mass[mask] - self.weights[r] for r, mask, _ in records)
            N = sum(term(self.mass[mask]-self.weights[r],len(kids))
                    - sum(term(self.mass[u],len(kids)) for u in kids) for r,mask,kids in records)
            ratio = Fraction(N, B)
            error = Fraction(C, Q*self.lower_B)
            reference = {r: mask for r, mask, _ in records}
            charge = C*(B + H)//B + 1
            margin = query(ratio.numerator, ratio.denominator, reference, -charge if minimize else charge)[0]
            val = ratio/Q
            return {"interval": (max(Fraction(0), val-error), min(Fraction(1), val+error)),
                    "parents": parents, "true_unique_proved": margin == 0,
                    "witness_additive_error": 0 if margin == 0 else min(Fraction(1), 2*error),
                    "surrogate_optimum": val, "penalized_residual": Fraction(margin,ratio.denominator),
                    "linear_evaluations": calls+1}

        return {"minimum": extremum(True), "maximum": extremum(False),
                "integer_weights": self.weights, "bits": bits}


def int_list(s):
    return [int(x) for x in s.split(",") if x]


def fraction_text(value):
    """Serialize exact ratios without a decimal digit limit on their integers."""
    if not isinstance(value, Fraction):
        raise TypeError(f"Unsupported output type: {type(value).__name__}")
    numerator = str(Decimal(value.numerator))
    if value.denominator == 1:
        return numerator
    return numerator + "/" + str(Decimal(value.denominator))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("weights", nargs="+")
    parser.add_argument("--root", type=int)
    parser.add_argument("--leaves", type=int_list, default=[])
    parser.add_argument("--internal", type=int_list, default=[])
    parser.add_argument("--degrees", type=int_list, help="Allowed positive outdegrees, e.g. 1,2,3 (default: >=2)")
    parser.add_argument("--ancestor", action="append", default=[], help="Required strict ancestor pair A:B; repeatable")
    parser.add_argument("--parent", action="append", default=[], help="Required direct parent:child pair A:B; repeatable")
    parser.add_argument("--outdegree", action="append", default=[], help="Required node outdegree LABEL:D; repeatable")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--exact-base", type=int, help="Exact log-commensurate solver, e.g. base 2 for degrees 1,2,4")
    mode.add_argument("--endpoints", action="store_true", help="Exact attainment counts for score 0 and score 1")
    parser.add_argument("--bits", type=int, default=32, help="Precision of certified general solver")
    args = parser.parse_args()
    try:
        def pairs(options):
            return [tuple(int(x) for x in opt.split(":")) for opt in options]
        problem = Problem(args.weights, root=args.root, leaves=args.leaves, internal=args.internal,
                          degrees=args.degrees, ancestors=pairs(args.ancestor),
                          parents=pairs(args.parent), outdegrees=pairs(args.outdegree))
        if args.endpoints:
            output = {"zero": problem.endpoint(0), "one": problem.endpoint(1)}
        elif args.exact_base is not None:
            output = problem.exact(args.exact_base)
        else:
            output = problem.certify(args.bits)
    except (ValueError, ArithmeticError) as error:
        parser.error(str(error))
    print(json.dumps(output, default=fraction_text, indent=2))


if __name__ == "__main__":
    main()
