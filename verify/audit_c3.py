"""Cross-check every retained spherical polynomial using cosines as variables.

The calculation of each normalized eigenfunction and its mass uses
only the divergence-form generator in the polynomial variables.
Imports from check_c3 are used for case limits and comparison.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
from math import comb, isqrt, prod
from sys import argv
from flint import fmpq as Q


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def recover(m, ell, cut):
    """Yield costs and masses in the averaged cosine basis, independently."""
    # Matrix of twice the generator on permutation-averaged monomials.
    @lru_cache(None)
    def matrix(p):
        out = Counter()
        for i, a in enumerate(p):
            out[p] -= 2 * a * (a + ell)
            if a >= 2:
                u = list(p)
                u[i] -= 2
                out[tuple(sorted(u, reverse=True))] += 2 * a * (a - 1)
            for j in range(i + 1, 3):
                b = p[j]
                c = p[3 - i - j]
                # (x^u y^v - x^v y^u)/(x-y)
                for u, v, coef in (
                    (a - 1, b, a),
                    (a, b - 1, -b),
                    (a + 1, b, -a),
                    (a, b + 1, b),
                ):
                    if not coef:
                        continue
                    sign = 1 if u > v else -1
                    for k in range(min(u, v), max(u, v)):
                        index = tuple(sorted((k, u + v - 1 - k, c), reverse=True))
                        out[index] += m * sign * coef
        return out[p], [(a, g) for a, g in out.items() if g and a != p]

    @lru_cache(None)
    def mean(p):
        if p == (0, 0, 0):
            return Q(1)
        diag, smaller = matrix(p)
        return -sum((g * mean(a) for a, g in smaller), Q(0)) / diag

    @lru_cache(None)
    def powers(k):
        # cos(r)^k as a linear combination of cos(j r).
        return [
            (k - 2 * j, comb(k, j) * (1 if k == 2 * j else 2))
            for j in range(k // 2 + 1)
        ]

    @lru_cache(None)
    def expansion(p):
        vals = Counter()
        for triple in product(*(powers(x) for x in p)):
            a = tuple(sorted((x for x, w in triple), reverse=True))
            vals[a] += prod(w for x, w in triple)
        return [(a, Q(w, 2 ** sum(p))) for a, w in vals.items()]

    def compute(p):
        # Leading coefficient one. Equal-degree steps go down in
        # dominance order, hence lexicographically.
        diag = matrix(p)[0]
        b = defaultdict(Q)
        todo = {p}
        while todo:
            a = max(todo, key=lambda f: (sum(f), f))
            todo.remove(a)
            d, trans = matrix(a)
            b[a] = Q(1) if p == a else b[a] / (diag - d)
            for h, w in trans:
                todo.add(h)
                b[h] += b[a] * w
        # Norm squared equals the integral against the highest
        # monomial by orthogonality to lower terms.
        norm = Q(0)
        fourier = defaultdict(Q)
        for a, w in b.items():
            for x in permutations(a):
                norm += w * mean(
                    tuple(sorted((x[0] + p[0], x[1] + p[1], x[2] + p[2]), reverse=True))
                )
            for v, r in expansion(a):
                fourier[v] += w * r
        factor = 6 * sum(b.values()) / norm
        return {u: t * factor for u, t in fourier.items() if t}

    for i in range(1, isqrt(cut) + 1):
        for j in range(i + 1):
            for k in range((i + j) % 2, j + 1, 2):
                p = i, j, k
                cost = -matrix(p)[0]
                require(cost % 2 == 0, p, "integral cost")
                if cost <= 2 * cut:
                    yield p, cost // 2, compute(p)


def verify(m, ell, cut):
    from check_c3 import C3

    o = C3(m, ell)
    count = 0
    for p, cost, ref in recover(m, ell, cut):
        require(cost == o.cas(p), p, "eigenvalue")
        main = {v: Q(w.numerator, w.denominator) for v, w in o.data(p).items()}
        require(main == ref, p, "Fourier coefficients", ref, main)
        count += 1
    print(
        (m, ell),
        count,
        "spherical terms verified via polynomial integration",
        flush=True,
    )


if __name__ == "__main__":
    from check_c3 import cases

    for idx, (m, ell, left, early, cut) in enumerate(cases):
        if len(argv) == 1 or str(idx) in argv:
            verify(m, ell, cut)
