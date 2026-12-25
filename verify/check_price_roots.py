"""Exact degree-four tensors in the short-time four-point heat constant.

Test all classical root orbits separately through rank 12, and each
exceptional Weyl orbit. Integer representatives use the indicated scales.
"""
from itertools import combinations, combinations_with_replacement, product
from math import prod

from flint import arb, ctx

ctx.prec = 256


def e(n, i, a=1):
    return tuple(a*(j == i) for j in range(n))


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def pos(x):
    return next(v for v in x if v) > 0


def axes(n):
    return [e(n, i) for i in range(n)]


def sum_zero(n):
    return [plus(e(n, i), e(n, n-1, -1)) for i in range(n-1)]


def differences(n):
    return [plus(e(n, i), e(n, j, -1)) for i, j in combinations(range(n), 2)]


def pair_roots(n, scale=1):
    return [plus(e(n, i, scale), e(n, j, sign*scale))
            for i, j in combinations(range(n), 2) for sign in (-1, 1)]


def tensor(basis, roots, trace_part, coord_part, den=1):
    r = len(basis)
    forms = [[dot(a, v) for v in basis] for a in roots]
    rows = list(zip(*basis))
    g = [[dot(x, y) for y in basis] for x in basis]
    checks = 0
    for idx in combinations_with_replacement(range(r), 4):
        i, j, k, l = idx
        lhs = den*sum(a[i]*a[j]*a[k]*a[l] for a in forms)
        trace = g[i][j]*g[k][l]+g[i][k]*g[j][l]+g[i][l]*g[j][k]
        coord = sum(a[i]*a[j]*a[k]*a[l] for a in rows)
        assert lhs == trace_part * trace + coord_part*coord, (idx, lhs)
        checks += 1
    return checks


def exceptional(label, basis, roots, count):
    assert len(set(roots)) == len(roots) == count
    rank = len(basis)
    fourth = sum(dot(v, v)**2 for v in roots)
    n = tensor(basis, roots, fourth, 0, rank*(rank+2))
    print(label, count, "positive roots,", n, "tensor entries")
    return n


def run():
    total = 0
    for r in range(1, 13):
        n = r+1
        total += tensor(sum_zero(n), differences(n), 1, n)
        if n == 3:
            total += tensor(sum_zero(n), differences(n), 3, 0, 2)
        total += tensor(axes(r), axes(r), 0, 1)
        total += tensor(axes(r), [e(r, i, 2) for i in range(r)], 0, 16)
        if r > 1:
            total += tensor(axes(r), pair_roots(r), 2, 2*(r-4))
    print("Classical orbits, ranks 1 through 12:", total, "entries.")
    total += exceptional("G2 short", sum_zero(3), differences(3), 3)
    total += exceptional("G2 long", sum_zero(3),
                         [tuple(3*(i == j)-1 for i in range(3))
                          for j in range(3)], 3)
    # Double the usual coordinates for F and E to avoid fractions.
    short = ([e(4, i, 2) for i in range(4)] +
             [x for x in product((-1, 1), repeat=4) if pos(x)])
    total += exceptional("F4 short", axes(4), short, 12)
    total += exceptional("F4 long", axes(4), pair_roots(4, 2), 12)
    e8 = pair_roots(8, 2) + [x for x in product((-1, 1), repeat=8)
                             if pos(x) and prod(x) == 1]
    e7 = [x for x in e8 if x[6]+x[7] == 0]
    e6 = [x for x in e7 if x[5] == x[6]]
    total += exceptional("E6", axes(8)[:5]+[(0,)*5+(1, 1, -1)], e6, 36)
    total += exceptional("E7", axes(8)[:6]+[(0,)*6+(1, -1)], e7, 63)
    total += exceptional("E8", axes(8), e8, 120)

    # Check the resonance correction from its two unsimplified pieces.
    p = arb.pi()
    one = arb(1)
    for a in (one/4, one/2):
        g = sum(v**2 * (1/(v*p).sin()**2-1/(v*p)**2) for v in (a, 1-a))
        if a == one/4:
            assert g > one/3+p*p/15
            assert (g-5*one/4+2/(p*p)).contains(0)
        else:
            assert g < one/3
        print("Split", a.str(3), "resonant contribution", g.str(12))
    print("Total tensor entries:", total)


if __name__ == "__main__":
    run()
