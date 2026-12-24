"""Exact stress tests of the reductions in Sections 7-10 of classification.tex.

Standard library, Python 3.9+. These finite tests supplement the general proofs.
"""
from fractions import Fraction as F
from itertools import combinations, product


def triangles():
    # Gram entries (1, c, L). Check the center against a finite box in
    # the actual rank-two lattice, independently of the separation bounds.
    runs = 0
    for L in (F(1), F(1001, 1000), F(7, 6), F(2), F(29, 4), F(100)):
        for c in map(F, ("1/1000", "1/8", "1/3", "49/100", "1/2")):
            a, b = L*(1-c)/(2*(L-c*c)), (L-c)/(2*(L-c*c))
            assert 0 < a <= b < F(1, 2)
            def dist(i, j):
                x, y = a - i, b - j
                return x*x + 2*c*x*y + L*y*y
            near = {(i, j) for i, j in product(range(-4, 5), repeat=2)
                    if dist(i, j) <= dist(0, 0)}
            assert near == {(0, 0), (1, 0), (0, 1)}
            assert (a == b == F(1, 3)) == (L == 1 and c == F(1, 2))
            assert (a+b-1)*L+(b-a)*(L-1) == a*(1-2*c)-b < 0
            runs += 1
    print(f"{runs} acute triangles: nearest points and centroid test OK")


def subspaces(n):
    # All binary row-reduced echelon matrices with n columns.
    for k in range(n+1):
        for pivots in combinations(range(n), k):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p+1, n) if j not in pivots]
            for entries in product((0, 1), repeat=len(free)):
                basis = [1 << p for p in pivots]
                for (i, j), e in zip(free, entries):
                    basis[i] += e << j
                span = {0}
                for v in basis:
                    span |= {u ^ v for u in span}
                yield span


def sphere_codes(n, scales):
    # Each bit is an antipodal flip. The scales are squared distances
    # between antipodes. Compare all lifts independently at x=xi+beta*u.
    bit = [1 << i for i in range(n)]
    cost = [sum(a for a, mask in zip(scales, bit) if v & mask)
            for v in range(1 << n)]
    generators = set(bit)
    generators.update(i+j for i, j in combinations(bit, 2) if cost[i] == cost[j])
    total = cases = multiple = 0
    for code in subspaces(n):
        total += 1
        h = {0}
        for v in code & generators:
            h |= {w ^ v for w in h}
        if code == h:
            continue
        smallest = min(cost[v] for v in code-h)
        for z in code-h:
            if cost[z] != smallest:
                continue
            active = [i for i in bit if z & i]
            A = min(cost[i] for i in active)
            assert smallest > 2*A
            beta = F(smallest-2*A, 2*(smallest-A))
            for chosen in active:
                if cost[chosen] != A:
                    continue
                # Numerators with common denominator den, no trig or heat series.
                den = beta.denominator
                x = [den if i == chosen else beta.numerator if z & i else 0
                     for i in bit]
                def distance(v):
                    return sum(a * (t - (den if v & i else 0))**2
                               for i, t, a in zip(bit, x, scales))
                best = distance(0)
                near = {v for v in code if distance(v) <= best}
                assert near - h == {z} and distance(z) == best
                for v in near & h:
                    assert distance(v) == best
                    # Any support overlap with u gives a different slope.
                    assert not (v & (z ^ chosen))
                cases += 1
                multiple += len(near) > 2
    return total, cases, multiple


def codes():
    counts = [0, 0, 0]
    for n, number in enumerate((0, 2, 5, 16, 67, 374, 2825)):
        if n == 0:
            continue
        spaces = list(map(frozenset, subspaces(n)))
        assert len(spaces) == len(set(spaces)) == number
        for weights in [(1,)*n, tuple(range(1, n+1)), (1, 1, 2, 2, 3, 3)[:n]]:
            tot, cases, multi = sphere_codes(n, weights)
            counts = [x+y for x, y in zip(counts, (tot, cases, multi))]
    print(f"{counts[0]} weighted binary spaces, {counts[1]} cut tests "
          f"({counts[2]} with extra nearest lifts) OK")
    # The even-flip three-sphere tie. Units of pi*sqrt(3)/8.
    n, m = 3, 2
    assert n*m == 2*(m+1)
    even = -4*n * F(m*(m+3), 2) * F(m+1, m)
    odd = 3 * (m+1)**n
    assert (even, odd, even+odd) == (-90, 81, -9)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so the assertions run.")
    triangles()
    codes()
