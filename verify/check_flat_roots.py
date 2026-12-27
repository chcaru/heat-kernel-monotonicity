"""Exact checks of the one-time test for the exceptional root tori.

Python 3.10+, standard library. Complete squares over Q in simple-root
and fundamental-weight coordinates. No floating-point tests or time grid.
See flat-surfaces.tex for the reflection and tail arguments.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm

from check_classification import dot, inverse, mul, unit

# Edge i,j, fraction along its length, image step, sign and upper x bound.
DATA = {
    6: (1, 5, F(4, 5), F(2, 5), 1, F(1, 6)),
    7: (2, 6, F(1, 3), F(1, 3), -1, F(1, 4)),
    8: (1, 2, F(3, 4), F(1, 4), 1, F(1, 3)),
}
COUNTS = {6: (375, 10423), 7: (930, 26393), 8: (2596, 56881)}
IMAGE = {
    6: (1, -5, 10, -10, 0, 19, -30, 25, -15),
    7: (1, -3, 0, 10, -15, 0, 28, -30, 0, 30, -36),
    8: tuple(F(v, 6) for v in (3, -16, 28, 0, -70, 112, -84, 0, 163, -336,
                               288, 0, -336, 672, -724)),
}
# Leading exponent, grid step, variable bound and lower bound for constant term.
DUAL = {
    6: (F(4, 3), F(2, 3), F(1, 4), F(74, 100)),
    7: (F(3, 2), F(1, 2), F(17, 50), F(129, 100)),
    8: (F(2), F(2), F(1, 75), F(18, 100)),
}
LOSSES = {
    6: {1: F(9, 4), 3: F(7, 3), 6: 16, 7: 59, 12: 271, 13: 132},
    7: {1: F(13, 5), 4: F(21, 2), 9: 107, 16: 89, 17: 338},
    8: {1: F(7, 2), 3: 120},
}


def integers(gram, center, bound):
    """Yield (squared distance, vector) for the open ellipsoid."""
    n = len(gram)
    a = [list(map(F, row)) for row in gram]
    for i in range(n):
        assert a[i][i] > 0
        for j in range(i+1, n):
            for k in range(i+1, n):
                a[j][k] -= a[i][j] * a[i][k] / a[i][i]
    z = [0] * n

    def descend(i, budget):
        if i < 0:
            yield bound-budget, tuple(z)
            return
        mid = center[i] - sum(a[i][j]*(z[j]-center[j]) for j in range(i+1, n)) / a[i][i]
        p, q = mid.numerator, mid.denominator
        # (q*z_i - p)^2 < budget*q^2/a_ii. Strict upper endpoint.
        rad = budget * q**2 / a[i][i]
        span = isqrt((rad.numerator-1)//rad.denominator)
        for b in range(-((span-p)//q), (p+span)//q+1):
            z[i] = b
            yield from descend(i-1, budget - a[i][i]*F((q*b-p)**2, q**2))

    yield from descend(n-1, F(bound))


def geometry(n):
    links = {(1, 3), (2, 4)} | {(a, a+1) for a in range(3, n)}
    c = tuple(tuple(2 if a == b else -int(tuple(sorted((a, b))) in links)
                    for a in range(1, n+1)) for b in range(1, n+1))
    g = inverse(c)
    marks = g[{6: 2, 7: 1, 8: 8}[n]-1]
    i, j, h, delta, _, _ = DATA[n]
    v = tuple(x/marks[i-1] for x in unit(n, i))
    w = tuple(x/marks[j-1] for x in unit(n, j))
    d = tuple(y-x for x, y in zip(v, w))
    q = tuple(x+h*y for x, y in zip(v, d))
    r = dot(q, mul(g, q))
    assert r == {6: F(4, 5), 7: F(5, 6), 8: F(7, 8)}[n]
    assert dot(d, mul(g, q)) == 0 and r+delta <= F(6, 5)
    assert 0 < dot(d, mul(g, d)) < 1
    assert dot(q, marks) == 1 and dot(d, marks) == 0
    assert marks[i-1] and marks[j-1] and dot(marks, mul(c, marks)) == 2
    assert all(t.denominator == 1 for t in marks)
    roots = {z for e, z in integers(c, (0,)*n, 4) if e == 2}
    assert len(roots) == {6: 72, 7: 126, 8: 240}[n] and marks in roots
    for k in (-1, 1):
        a = tuple(x+F(k, 20)*y for x, y in zip(q, d))
        assert dot(a, mul(g, a)) < 1 and max(dot(a, z) for z in roots) == 1
    # Also verify covolumes by the determinant recurrence for integral matrices.
    a = [list(map(F, row)) for row in c]
    det = 1
    for t in range(n):
        det *= a[t][t]
        for row in a[t+1:]:
            scale = row[t]/a[t][t]
            for k in range(t, n):
                row[k] -= a[t][k]*scale
    assert det == 9-n
    return c, g, q, d, r


def exp_lower(x, terms=24):
    return sum(x**j/F(factorial(j)) for j in range(terms+1))


def tails():
    # Each lattice and its dual have minimum length at least one.
    # Use pi between 3.13 and 22/7, sqrt(3) < 7/4.
    assert F(313, 100)**2 / F(9, 2) > F(13, 6)
    e = exp_lower(F(18), 26)
    assert (F(44, 7)**4 * F(7, 4)) * (1 + F(4**8)/(e-16)) < 3000
    for cutoff, first, scale in [(5, F(6, 5), F(9, 2)), (11, 2, F(13, 6))]:
        assert scale*(cutoff-first)-F(cutoff, 2) >= 14
    assert exp_lower(F(14), 24) > 100*3000*F(10, 3)


def image(n, c, g, q, d, r):
    _, _, _, delta, sign, upper = DATA[n]
    assert exp_lower(F(9, 2)*delta) * upper > 1
    out = Counter()
    count = 0
    for norm, z in integers(c, mul(g, q), 5):
        e = (norm-r)/delta
        assert e.denominator == 1 and e >= 0
        count += 1
        out[int(e)-1] += sign*dot(d, z)
    assert count == COUNTS[n][0]
    assert {k: v for k, v in out.items() if v} == {
        k: v for k, v in enumerate(IMAGE[n]) if v}
    deg = len(IMAGE[n])-1
    lower = min(sum(out[j]*upper**j*F(comb(i, j), comb(deg, j))
                    for j in range(i+1)) for i in range(deg+1))
    assert lower > F(1, 25)
    print(f"E{n} image: {count} vectors, {deg+1} Bernstein coefficients, minimum {lower}")


def sqrtbounds(x):
    factor = 10**8
    y = isqrt(int(x*factor**2))
    return F(y, factor), F(y+1, factor)


def sinebounds(n):
    if n == 6:
        a, b = sqrtbounds(F(5))
        return {F(1, 5): (sqrtbounds((5+a)/8)[0], sqrtbounds((5+b)/8)[1]),
                F(2, 5): (sqrtbounds((5-b)/8)[0], sqrtbounds((5-a)/8)[1])}
    if n == 7:
        return dict.fromkeys((F(1, 6), F(1, 3)), sqrtbounds(F(3, 4)))
    return {F(1, 8): sqrtbounds(F(1, 2)), F(1, 4): (1, 1), F(3, 8): sqrtbounds(F(1, 2))}


def dual(n, g, q, d):
    first, step, upper, constant = DUAL[n]
    assert exp_lower(F(13, 6)*step)*upper > 1
    phase, slope = mul(g, q), mul(g, d)
    denom = lcm(*(x.denominator for x in phase+slope))
    p = [int(x*denom) for x in phase]
    a = [int(x*denom) for x in slope]
    out = defaultdict(Counter)
    count = 0
    for norm, z in integers(g, (0,)*n, 11):
        count += 1
        if not norm:
            continue
        assert norm >= 1
        k = (norm-first)/step
        assert k.denominator == 1 and k >= 0
        t = dot(p, z) % denom
        if t == 0 or 2*t == denom:
            continue
        s = -DATA[n][4]*dot(a, z)
        if 2*t > denom:
            s, t = -s, denom-t
        out[int(k)][F(t, denom)] += s
    assert count == COUNTS[n][1] and 0 in out
    sine = sinebounds(n)
    losses = LOSSES[n]
    for j, row in out.items():
        if not any(row.values()):
            continue
        b = sum(F(v, denom)*sine[t][int(v < 0)] for t, v in row.items())
        if j == 0:
            assert b > constant
        else:
            assert b >= -losses.get(j, 0), (j, b)
    lower = constant-sum(b*upper**j for j, b in losses.items())
    assert lower > F(1, 10)
    print(f"E{n} dual: {count} vectors, lower bound {lower} before tail")


def main():
    tails()
    print("Both normalized tails are less than 1/100.")
    for n in (6, 7, 8):
        c, g, q, d, r = geometry(n)
        image(n, c, g, q, d, r)
        dual(n, g, q, d)
    print("All six exceptional sign tests passed.")


if __name__ == "__main__":
    main()
