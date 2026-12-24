"""Exact finite checks for classification.tex. Python 3.9+, standard library.

This verifies the exceptional orbit tables and selected classical identities.
It is not a numerical heat-flow computation or a proof of the analytic lemmas.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb


def unit(n, i):
    """One-based fundamental weight labels."""
    return tuple(int(j == i) for j in range(1, n + 1))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def mul(matrix, a):
    return tuple(dot(row, a) for row in matrix)


def inverse(matrix):
    n = len(matrix)
    aug = [list(map(F, row + unit(n, i))) for i, row in enumerate(matrix, 1)]
    for k in range(n):
        pivot = aug[k][k]  # positive definite Cartan matrix
        assert pivot > 0
        aug[k] = [x / pivot for x in aug[k]]
        for i in range(n):
            if i != k:
                aug[i] = [x - aug[i][k] * y for x, y in zip(aug[i], aug[k])]
    return tuple(tuple(row[n:]) for row in aug)


def orbit(cartan, start):
    seen = {start}
    todo = [start]
    while todo:
        v = todo.pop()
        for i, coeff in enumerate(v):
            if coeff:
                w = tuple(x - coeff * a for x, a in zip(v, cartan[i]))
                if w not in seen:
                    todo.append(w)
                    seen.add(w)
    return seen


def sine_coeffs(weights, g, q, direction):
    """Coefficients of sin(2*pi*p) with 0 < p < 1/2, before the -2*pi."""
    phases = mul(g, q)
    slopes = mul(g, direction)
    out = Counter()
    for w in weights:
        p = dot(w, phases) % 1
        if 0 < p < F(1, 2):
            out[p] += dot(w, slopes)
        if p > F(1, 2):
            out[1 - p] -= dot(w, slopes)
    return {p: v for p, v in out.items() if v}


def exceptional(n):
    links = [(1, 3), (2, 4)] + [(i, i + 1) for i in range(3, n)]
    c = tuple(tuple(2 if i == j else -int((min(i, j), max(i, j)) in links)
                    for j in range(1, n + 1)) for i in range(1, n + 1))
    g = inverse(c)
    assert all(mul(c, g[i]) == unit(n, i + 1) for i in range(n))
    assert min(map(min, g)) > 0
    roots = orbit(c, c[0])
    assert len(roots) == {6: 72, 7: 126, 8: 240}[n]
    theta_id = {6: 2, 7: 1, 8: 8}[n]
    theta = unit(n, theta_id)
    assert [w for w in roots if min(w) >= 0] == [theta]
    marks = mul(g, theta)
    assert marks == {6: (1, 2, 2, 3, 2, 1), 7: (2, 2, 3, 4, 3, 2, 1),
                     8: (2, 3, 4, 6, 5, 4, 3, 2)}[n]
    costs = {i: (row[i - 1], sum(row)) for i, row in enumerate(g, 1)}
    lowest = {6: [1, 6], 7: [7], 8: [8]}[n]
    integral = [i for i, row in enumerate(g, 1) if all(v.denominator == 1 for v in row)]
    assert integral == {6: [2, 4], 7: [1, 3, 4, 6], 8: list(range(1, 9))}[n]
    for component in (0, 1):
        cost = {i: v[component] for i, v in costs.items()}
        assert [i for i in cost if cost[i] == min(cost.values())] == lowest
        assert all(cost[theta_id] < cost[i] for i in integral if i != theta_id)
        assert 2 * min(cost.values()) > cost[theta_id]

    i, j, h = {6: (1, 5, F(1, 5)), 7: (2, 6, F(2, 3)), 8: (1, 2, F(1, 4))}[n]
    start = tuple(x / marks[i - 1] for x in unit(n, i))
    end = tuple(x / marks[j - 1] for x in unit(n, j))
    d = tuple(y - x for x, y in zip(start, end))
    q = tuple(x + (1 - h) * dx for x, dx in zip(start, d))
    assert dot(q, marks) == 1 and min(q) >= 0 and dot(q, mul(g, d)) == 0
    waves = orbit(c, unit(n, lowest[0]))
    assert len(waves) == {6: 27, 7: 56, 8: 240}[n]
    expected = {
        6: {F(1, 5): F(5, 3), F(2, 5): F(-10, 3)},
        7: {F(1, 3): F(15, 2), F(1, 6): -6},
        8: {F(1, 4): F(56, 3), F(3, 8): F(-56, 3), F(1, 8): -8},
    }
    assert sine_coeffs(waves, g, q, d) == expected[n]
    assert 5 > 2**2 and 15 > 2 * 6 and 56**2 < 2 * 40**2
    print(f"E{n} coroot periods: {len(waves)} frequencies, edge and coefficients OK")
    # Short-time tests sum over roots with evaluation strictly between
    # zero and one. Both the long-time and short-time tests use this edge.
    vals = mul(g, q)
    derivatives = mul(g, d)
    ratios = [dot(w, derivatives) / dot(w, vals) for w in roots
              if 0 < dot(w, vals) < 1]
    assert sum(ratios) == {6: F(-125, 12), 7: F(351, 20), 8: F(-1312, 105)}[n]
    print(f"E{n} short-time rational part before multiplicity: {sum(ratios)}")
    if n == 8:
        return

    z, denom = ((1, 2, 0, 0, 0, 1), 6) if n == 6 else ((3, 0, 0, 0, 0, 0, 2), 8)
    q = tuple(F(x, denom) for x in z)
    assert dot(marks, q) == 1 and min(q) >= 0
    for k, mark in enumerate(marks):
        if mark == 1:
            assert 2 * dot(q, g[k]) == g[k][k]
    counts = Counter(dot(w, mul(g, q)) for w in roots)
    assert {p: v for p, v in counts.items() if p > 0} == {
        6: {F(1, 6): 8, F(1, 3): 7, F(1, 2): 8, F(2, 3): 6, 1: 1},
        7: {F(1, 4): 10, F(3, 8): 16, F(5, 8): 16, 1: 1},
    }[n]
    assert sine_coeffs(roots, g, q, q) == {
        6: {F(1, 6): F(8, 3), F(1, 3): F(-10, 3)},
        7: {F(1, 4): 5, F(3, 8): -8},
    }[n]
    assert 8 < 10 and 5**2 < 2 * 4**2
    print(f"E{n} full periods: {len(roots)} roots, all bisectors and radial sum OK")


def classical():
    # Sum for the order-three quotient, in units of sin(pi/3).
    v = (3, 1, 0, 0, -1, -3)
    assert sum(v) == 0 and max(v) - min(v) == 6
    assert sum(v[:2]) == sum(v[:4]) == 4
    sums = Counter(sum(t) for t in combinations(v, 3))
    assert sums == {k: 2 + 2 * (k == 0) for k in range(-4, 5)}
    sin = (0, 1, 1, 0, -1, -1)
    assert sum(F(k, 6) * sin[k % 6] * c for k, c in sums.items()) == F(-2, 3)
    # Full A quotient, small ranks before the exponential comparison.
    for n in range(4, 9):
        assert (n-1)**(n-1) > (n+1)**(n-2)
    # B3 edge derivative in units of pi*sqrt(3)/2.
    projection = 9 * 10 // 2 - 1
    plucker = comb(9, 3)
    assert projection * F(-3, 2) + plucker * F(3, 4) == -3
    # C4 common derivative at b=1/6 for T is zero. For 2e_1 it is not.
    b = F(1, 6)
    assert -1 + 2 * F(1, 2) == 0 and 2 * b == F(1, 3)
    print("A5 triple sums, B3 tie and C4 phases OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so the assertions run.")
    for rank in (6, 7, 8):
        exceptional(rank)
    classical()
