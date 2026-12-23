"""Exact small-system checks for the entropy theorem. Standard library only.

For a dyadic weight 2^-a, the entropy in bits equals log2(W) + M/W
when the weights are multiplied by a common 2^k, W is the resulting
integer sum, and M sums (a-k) times each integer weight. Log comparisons
use integer powers. No floating-point entropy evaluation is used.
"""
from itertools import product
from math import gcd
from functools import lru_cache


def subspaces(n):
    """Enumerate subspaces by choosing independent rows in reduced echelon form."""
    from itertools import combinations
    for rank in range(n + 1):
        for pivots in combinations(range(n), rank):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p+1, n) if j not in pivots]
            for values in product((0, 1), repeat=len(free)):
                rows = [1 << p for p in pivots]
                for (i, j), val in zip(free, values):
                    rows[i] |= val << j
                group = [0]
                for row in rows:
                    group += [a ^ row for a in group]
                yield group


@lru_cache(None)
def stats(costs):
    # Terms with equal energy retain their full multiplicity.
    scale = max(costs)
    weights = [1 << (scale-c) for c in costs]
    W = sum(weights)
    M = sum((c-scale)*w for c, w in zip(costs, weights))
    return W, M, sum(w*w for w in weights), sum(w**3 for w in weights)


@lru_cache(None)
def comparison(law, base):
    w, m, s, u = stats(law)
    v, n, r, t = stats(base)
    # log2(w/v) + (m/w-n/v) >= 0
    a, d = m*v-n*w, w*v
    g = gcd(a, d)
    a, d = a//g, d//g
    g = gcd(w, v)
    gap = ((w//g)**d << max(a, 0)) - ((v//g)**d << max(-a, 0))
    # Orders two and three have the opposite sign on power sums.
    return tuple((i > 0)-(i < 0) for i in (gap, r*w*w-s*v*v, t*w**3-u*v**3))


def verify(law, base, strict):
    signs = comparison(tuple(sorted(law)), tuple(sorted(base)))
    if signs != (int(strict),)*3:
        raise AssertionError((signs, law, base, strict))


def binary(n):
    groups = list(subspaces(n))
    if len(groups) != (1, 2, 5, 16, 67)[n]:
        raise AssertionError("subspace enumeration")
    count = strict_count = 0
    for x in product((0, 1, 2), repeat=n):
        costs = [sum(c for i, c in enumerate(x) if a & (1 << i))
                 for a in range(1 << n)]
        support = sum(1 << i for i, c in enumerate(x) if c)
        for group in groups:
            variable = 0
            for a in group:
                variable |= a
            active = variable & support
            base = [costs[a] for a in group]
            projected = {active & a for a in group}
            for v in range(1 << n):
                strict = (active & v) not in projected
                verify([costs[a ^ v] for a in group], base, strict)
                count += 1
                strict_count += strict
    print("binary", n, "cases", count, "strict", strict_count)
    return count, strict_count


def spins():
    # Directly build all three-spin laws at 2J_A/log(2) in {-1,0,1}.
    masks = range(1, 8)
    products = [[(-1)**((i & m).bit_count()) for m in masks] for i in range(8)]
    count = strict_count = 0
    for coupling in product((-1, 0, 1), repeat=7):
        law = [sum(s*j < 0 for s, j in zip(row, coupling)) for row in products]
        for ref in (tuple(map(abs, coupling)), (1,)*7):
            base = [sum(s*k < 0 for s, k in zip(row, ref)) for row in products]
            strict = sum(ref) > sum(map(abs, coupling)) or min(law) > 0
            verify(law, base, strict)
            count += 1
            strict_count += strict
    print("three spins", "cases", count, "strict", strict_count)


def graphs():
    """Check both conditional laws for every pair on weighted four-vertex graphs."""
    from itertools import combinations
    edges = list(combinations(range(4), 2))
    count = strict_count = 0
    for weights in product((0, 1, 2), repeat=len(edges)):
        energies = [sum(w for (i, j), w in zip(edges, weights)
                        if ((s >> i) ^ (s >> j)) & 1) for s in range(16)]
        for u, v in edges:
            # Explore connectivity independently of the Gibbs calculation.
            reached = {u}
            for _ in range(3):
                for (i, j), w in zip(edges, weights):
                    if w and (i, j) != (u, v) and (i in reached or j in reached):
                        reached.update((i, j))
            strict = v in reached
            plus, minus = [], []
            for s, energy in enumerate(energies):
                (plus, minus)[((s >> u) ^ (s >> v)) & 1].append(energy)
            if (min(minus) > weights[edges.index((u, v))]) != strict:
                raise AssertionError("limit criterion")
            verify(minus, plus, strict)
            count += 1
            strict_count += strict
    print("graph pairs", "cases", count, "strict", strict_count)


if __name__ == "__main__":
    results = [binary(i) for i in range(1, 5)]
    print("binary total", *map(sum, zip(*results)))
    spins()
    graphs()
