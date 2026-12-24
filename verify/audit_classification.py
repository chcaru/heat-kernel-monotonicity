"""E-type audit via the 240 standard Euclidean E8 roots.

No Weyl closure or Cartan inverse from check_classification.py is used.
Project E8 onto the nested spans of its first six and seven simple roots.
The E6 projection gives both conjugate orbits, so its real derivative doubles.
Also compute the B3 short-time coefficient symbolically from the root list.
Run with Python 3.9+ and SymPy.
"""
from collections import Counter
from itertools import combinations, product

from sympy import Matrix, Rational as Q, Symbol, cot, eye, pi, simplify, sin, sqrt


def e8():
    e = eye(8)
    roots = []
    for i, j in combinations(range(8), 2):
        for a, b in product([1, -1], repeat=2):
            roots.append(a * e.row(i) + b * e.row(j))
    for v in product([1, -1], repeat=8):
        if sum(v) % 4 == 0:
            roots.append(Matrix([v]) / 2)
    return Matrix.vstack(*roots)


def total(rows, q, d):
    groups = Counter()
    for phase, coeff in zip(rows * q, rows * d):
        groups[phase] += coeff
    return simplify(sum(v * sin(2 * pi * p) for p, v in groups.items()))


def check(n):
    e = eye(8)
    a = Matrix.vstack(Matrix([[1, -1, -1, -1, -1, -1, -1, 1]]) / 2,
                      e.row(0) + e.row(1),
                      *(e.row(i) - e.row(i - 1) for i in range(1, n - 1)))
    dual = a.pinv()
    assert a * dual == eye(n)
    roots = e8()
    projection = roots * dual * a
    norms = [sum(x*x for x in row) for row in projection.tolist()]
    shortest = min(set(norms) - {0})
    assert shortest == {6: Q(4, 3), 7: Q(3, 2), 8: 2}[n]
    waves = Matrix(sorted({tuple(projection.row(i)) for i, s in enumerate(norms)
                           if s == shortest}))
    assert waves.rows == {6: 54, 7: 56, 8: 240}[n]
    subsystem = Matrix([list(roots.row(i)) for i, s in enumerate(norms) if s == 2])
    assert subsystem.rows == {6: 72, 7: 126, 8: 240}[n]
    marks = [max(subsystem * v) for v in (dual.col(k) for k in range(n))]
    vertices = [dual.col(i) / h for i, h in enumerate(marks)]
    i, j = {6: (1, 5), 7: (2, 6), 8: (1, 2)}[n]
    u, v = vertices[i - 1], vertices[j - 1]
    d = v - u
    h = v.dot(d) / d.dot(d)
    assert h == {6: Q(1, 5), 7: Q(2, 3), 8: Q(1, 4)}[n]
    q = h * u + (1 - h) * v
    slope = total(waves, q, d)
    expected = {6: Q(10, 3) * (sin(2*pi/5) - 2*sin(4*pi/5)),
                7: 3*sqrt(3)/4, 8: (56 - 40*sqrt(2))/3}
    assert simplify(slope - expected[n]) == 0
    print(f"E{n} projection: {waves.rows} short vectors, edge sum {slope}")
    slopes = sum(t / y for t, y in zip(subsystem * d, subsystem * q) if 0 < y < 1)
    assert slopes == {6: Q(-125, 12), 7: Q(351, 20), 8: Q(-1312, 105)}[n]
    if n < 8:
        q = (dual * Matrix([1, 2, 0, 0, 0, 1]) / 6 if n == 6 else
             dual * Matrix([3, 0, 0, 0, 0, 0, 2]) / 8)
        assert max(subsystem * q) == 1 and min(a * q) >= 0
        for v, mark in zip(vertices, marks):
            if mark == 1:
                assert q.dot(q) == (q - v).dot(q - v)
        radial = total(subsystem, q, q)
        assert simplify(radial - {6: -sqrt(3)/3, 7: 5-4*sqrt(2)}[n]) == 0
        print(f"E{n} subsystem: {subsystem.rows} roots, radial sum {radial}")


def short_b3():
    """Compute the first two log-amplitude slopes directly from all roots."""
    e = eye(3)
    roots = [(e.row(i), 1) for i in range(3)]  # half multiplicities
    roots.extend((e.row(i) + sign*e.row(j), Q(1, 2))
                 for i, j in combinations(range(3), 2) for sign in (1, -1))
    q = Matrix([2, 1, 1]) / 3
    d = Matrix([-1, 1, 1])
    sigma = sum((2*k*r for r, k in roots if r.dot(q) == 1), Matrix([[0, 0, 0]]))
    assert sigma == Matrix([[2, 1, 1]])
    y = Symbol("y")
    g = pi*cot(pi*y)/y - 1/y**2
    first = correction = transport = 0
    for r, k in roots:
        val, slope = r.dot(q), r.dot(d)
        if val == 0 or val == 1:
            assert slope == 0
            continue
        assert 0 < val < 1
        first += k * slope * (1/val - pi*cot(pi*val))
        correction += k * slope * r.dot(sigma) / val**2
        transport += k * (k-1) * r.dot(r) * slope * g.diff(y).subs(y, val)
    assert simplify(first) == correction == 0
    assert simplify(transport - (Q(405, 4) - Q(27, 4)*sqrt(3)*pi - 6*pi**2)) == 0
    print(f"B3 short-time correction: {simplify(transport + correction)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so the assertions run.")
    for rank in (6, 7, 8):
        check(rank)
    short_b3()
