"""Reproduce the checks of cut-expansion.tex with Python 3.12.

Requires python-flint 0.9.0 and SymPy 1.14.0. The trace and determinant
series are compared in exact arithmetic. Full heat comparisons use Arb
including a tail bound for the omitted assignments.
"""

import sympy as sy
from collections import defaultdict
from functools import cache
from math import comb, factorial, prod

from flint import arb, arb_poly, ctx, fmpq, fmpq_poly, fmpz_mat, fmpz_poly


def direct(y):
    """Confluent determinants as polynomials in T, including all binary lifts of zero."""
    n = len(y)
    items = {(0, 0): fmpq_poly([1])}
    for i, b in enumerate(y):
        v = y[:i].count(b)
        row = {}
        for lift in range(1 + int(b == 0)):
            base = b + lift
            for a in range(n):
                p = fmpq_poly(
                    [
                        fmpq(comb(a, v - h) * (-2 * lift) ** h, factorial(h))
                        * base ** (a - v + h)
                        if 0 <= v - h <= a
                        else fmpq(0)
                        for h in range(v + 1)
                    ]
                )
                if p:
                    row[lift, a] = p * (-1) ** (lift * (n - 1))
        nxt = defaultdict(fmpq_poly)
        for (mask, j), coef in items.items():
            for (lift, a), p in row.items():
                if mask & (1 << a):
                    continue
                sgn = (-1) ** ((mask >> a).bit_count())
                nxt[mask | 1 << a, j + lift] += p * coef * sgn
        items = nxt
    result = {j: v for (_, j), v in items.items()}
    assert result[0].degree() == 0 and result[0][0] > 0
    return {j: v / result[0][0] for j, v in result.items()}


def powers(r, j, exterior, order):
    """Exponential of the trace series by weighted degree."""

    @cache
    def moment(parts):
        if not parts:
            return 1
        a, *tail = parts
        if not a:
            return j * moment(tuple(tail))
        value = r * moment(tuple([a - 1] + tail))
        for h in range(a):
            value -= moment(tuple(sorted([h, a - 1 - h] + tail)))
        for i, x in enumerate(tail):
            value -= x * moment(tuple(sorted([a - 1 + x] + tail[:i] + tail[i + 1 :])))
        return value

    vertices = []
    z = [fmpq(1)]
    p = [{(): fmpq(1)}]
    for d in range(1, order + 1):
        h = r + sum(((1 - a) ** (-d) - (-a) ** (-d) for a in exterior), fmpq(0))
        vs = [((d,), -h)]
        if d % 2 == 0:
            vs.extend(((i, d - i), (-1) ** i * comb(d, i)) for i in range(d + 1))
        vertices.append(vs)
        v = defaultdict(fmpq)
        for t, terms in enumerate(vertices):
            for a, c in terms:
                for rest, w in p[d - 1 - t].items():
                    v[tuple(sorted(a + rest))] += c * w
        layer = {a: c / d for a, c in v.items() if c}
        p.append(layer)
        z.append(sum((w * moment(parts) for parts, w in layer.items()), fmpq(0)))
    moment.cache_clear()
    return z


def compare():
    count = coeff = 0
    for n in range(2, 11):
        for r in range(1, n + 1):
            modes = [0] if n - r < 2 else [0, 1]
            for mode in modes:
                ext = (
                    [fmpq(2, 7)] * (n - r)
                    if mode == 0
                    else sorted(
                        (fmpq(1, 5), fmpq(3, 7), fmpq(3, 4))[i % 3]
                        for i in range(n - r)
                    )
                )
                det = direct([fmpq(0)] * r + ext)
                m = prod((1 - a) / a for a in ext)
                for j in range(r + 1):
                    k = r - j
                    b = j * k
                    assert det[j].degree() == b
                    scale = m**j * prod(
                        fmpq(factorial(i), factorial(k + i)) for i in range(j)
                    )
                    got = powers(r, j, ext, b + 1)
                    assert not got[-1]
                    for idx in range(b + 1):
                        assert got[idx] * scale * 2 ** (b - idx) == det[j][b - idx], (
                            n,
                            r,
                            j,
                            idx,
                            mode,
                        )
                    count += 1
                    coeff += b + 1
        print(
            "through degree", n, "polynomials", count, "coefficients", coeff, flush=True
        )
    return count, coeff


def numeric_column(m, j, X):
    """Direct determinant, polynomial in D at one value X = 2T.

    Use a common multiplier m! on columns of the shifted block.
    Extract the coefficient of the shift variable by a characteristic
    polynomial and a single row of the adjugate. Signs and m! factors
    independent of X,D cancel in the root equation.
    """
    jet = [factorial(m) // factorial(p) * (-X) ** p for p in range(m)]
    col = fmpz_mat([[comb(a, c) for c in range(m)] for a in range(m + 1)])
    mat = col * fmpz_mat(
        [[jet[idx - c] if idx >= c else 0 for idx in range(m)] for c in range(m)]
    )
    upper = fmpz_mat([[mat[a, c] for c in range(m)] for a in range(m)])
    last = fmpz_mat([[mat[m, c] for c in range(m)]])
    poly = upper.charpoly()
    d = [(-1) ** i * poly[m - i] for i in range(j + 1)]
    row = fmpz_mat(1, m)
    for i in range(j):
        row = d[i] * last - row * upper
    return fmpz_poly([-row[0, c] for c in range(m)] + [d[j]])


def analytic_root(m, delta):
    return fmpq_poly(
        [
            fmpq(1, 2),
            -delta,
            -delta * (m + 4),
            -delta * (delta**2 + m**2 + 8 * m + 28),
            fmpq(
                delta * (m**3 - 8 * m**2 - 190 * m - 640 - (11 * m + 40) * delta**2), 2
            ),
        ]
    )


def check_root(m, j):
    """Interpolate the determinant up to the sum of the j largest jet orders."""
    b = j * (m - j)
    cap = b + j * (j - 1) // 2
    diff = [numeric_column(m, j, a) for a in range(cap + 1)]
    z = [fmpq_poly() for _ in range(6)]
    basis = fmpq_poly([1])
    for h in range(cap + 1):
        if h > b:
            assert not diff[0]
        for d in range(6):
            if 0 <= b - d <= h:
                z[d] += basis[b - d] * fmpq_poly(diff[0])
        diff = [v - u for u, v in zip(diff, diff[1:])]
        basis *= fmpq_poly([-h, 1]) / (h + 1)

    D = analytic_root(m, m - 2 * j)
    q = fmpq_poly([0, 1])
    p = sum(c(D) * q**i for i, c in enumerate(z))
    pd = sum(c.derivative()(D) * q**i for i, c in enumerate(z))
    pq = sum(i * z[i](D) * q ** (i - 1) for i in range(1, 6))
    pqd = sum(i * z[i].derivative()(D) * q ** (i - 1) for i in range(1, 6))
    result = p * pqd - pd * pq
    assert p[0] and all(result[i] == 0 for i in range(5))
    assert (z[0] * z[1].derivative() - z[1] * z[0].derivative()).derivative()(D[0]) < 0
    print("degree", m + 1, "split", j, "fourth coefficient", D[4], flush=True)


j, k = sy.symbols("j k")
# The single-trace field is -h[d]/d.
h = sy.symbols("h0:10")


@cache
def expect(cols):
    if not cols:
        return sy.S.One
    a, *rest = cols
    if a == 0:
        return j * expect(tuple(rest))
    value = (j + k) * moment(a - 1, *rest)
    for i in range(a):
        value -= moment(i, a - 1 - i, *rest)
    for i, x in enumerate(rest):
        if x:
            value -= x * moment(a - 1 + x, *rest[:i], *rest[i + 1 :])
    return value.expand()


def moment(*cols):
    return expect(tuple(sorted(cols)))


def vertices(d):
    yield -h[d] / d, (d,)
    if d % 2 == 0:
        for i in range(d + 1):
            yield (-1) ** i * sy.binomial(d, i) / d, (i, d - i)


def logcoeff(order):
    products = [{(): sy.S.One}]
    z = [sy.S.One]
    a = [sy.S.Zero]
    for m in range(1, order + 1):
        v = {}
        for d in range(1, m + 1):
            for p, b in vertices(d):
                for cols, u in products[m - d].items():
                    edge = tuple(sorted(cols + b))
                    v[edge] = v.get(edge, 0) + d * p * u / m
        products.append(v)
        zm = sum(w * expect(cols) for cols, w in v.items())
        z.append(zm.expand())
        a.append((z[m] - sum(i * a[i] * z[m - i] for i in range(1, m)) / m).expand())
    return a


def symbolic():
    """Formal Taylor recursions for the logarithm, parity, and mixed zero."""
    m, x, q, delta = sy.symbols("m x q delta")
    a = logcoeff(6)
    assert sy.expand(a[1] + j * k * h[1]) == 0
    assert (
        sy.expand(2 * a[2] - j * k * (2 - 2 * j**2 - (k - j) * h[2] - h[1] ** 2)) == 0
    )
    assert (
        sy.expand(
            3 * a[3]
            + j
            * k
            * (
                h[1] ** 3
                + 3 * (k - j) * h[1] * h[2]
                + 6 * (j**2 - 1) * h[1]
                + (j**2 - 3 * j * k + k**2 + 1) * h[3]
            )
        )
        == 0
    )
    equation = sy.S.Zero

    def pole(p):
        return sum(
            2 ** (p + idx) * comb(p + idx - 1, idx) * (1 - (-1) ** (p + idx)) * x**idx
            for idx in range(6)
        )

    for d in range(1, len(a)):
        poly = sy.Poly(sy.cancel(a[d] / (j * k)), j, k, *h[1 : d + 1])
        assert all(
            sum(term) <= d and (sum(term) - d) % 2 == 0 for term in poly.monoms()
        )
        if d >= 6:
            continue
        vals = {h[i]: m + pole(i) for i in range(1, d + 1)}
        L = poly.as_expr().subs(vals).subs({j: (m - delta) / 2, k: (m + delta) / 2})
        dx = sy.expand(d * sy.diff(L, x))
        equation += sum(dx.coeff(x, i) * x**i for i in range(6 - d)) * q ** (d - 1)
    equation = equation.expand()
    assert equation.coeff(q, 0).coeff(x, 1) == -32
    root = (
        -delta * q
        - delta * (m + 4) * q**2
        - delta * (delta**2 + m**2 + 8 * m + 28) * q**3
        + (
            delta
            * (m**3 - 8 * m**2 - 190 * m - 640 - (11 * m + 40) * delta**2)
            * q**4
            / 2
        )
    )
    for d in range(5):
        coeff = sum(
            equation.coeff(q, d - r).coeff(x, i) * sy.expand(root**i).coeff(q, r)
            for r in range(d + 1)
            for i in range(r + 1)
        )
        assert sy.expand(coeff) == 0
    print(
        "Formal logarithm, parity through degree six and mixed root through degree four",
        flush=True,
    )


def exact_heat(y, j, scale, poly):
    """Enclose Phi, J/b and C/b using a Cauchy bound for nonprincipal lifts."""
    n, r = len(y), y.count(0)
    assert all(not b or min(b, 1 - b) >= fmpq(1, 5) for b in y)
    k = r - j
    b = j * k
    assert b > 0
    T = arb(scale * n)
    # In |T'-T| <= T/4, each omitted jet with absolute lift u >= 1
    # is bounded by [8(1+3T)]^n u^(2n) exp(-T u^2/4).
    # The binary principal jets cost just the first factor.
    assert 2 ** (2 * n) * (-3 * T / 4).exp() < arb(1) / 2
    assert 4 * (-T / 4).exp() < 1
    base = prod(y[idx] - y[a] for idx in range(n) for a in range(idx) if y[idx] != y[a])
    err = (
        factorial(n)
        * (8 * (1 + 3 * T)) ** (n * n)
        * 4
        * n
        * 3 ** (n - 1)
        * (-T / 4).exp()
        / arb(base)
    )
    assert err < arb(2) ** -256
    perturb = arb(0, err.upper())
    value = arb_poly(poly)(T) + perturb
    v = T * arb_poly(poly.derivative())(T) + 4 * perturb
    w = T**2 * arb_poly(poly.derivative().derivative())(T) + 32 * perturb
    assert value > 0
    return (
        (value / (arb(poly[b]) * T**b)).log() / b,
        v / value / b,
        ((v / value) ** 2 - w / value) / b,
    )


def replicas():
    ctx.prec = 256
    cases = (
        (2, 1, ()),
        (3, 1, ()),
        (2, 1, (1,)),
        (2, 1, (1, 3)),
        (3, 2, (2,)),
        (3, 1, (1, 2)),
        (5, 2, ()),
        (4, 2, (1, 3)),
        (2, 1, (1, 1, 2, 3)),
    )
    count = 0
    for r, j, others in cases:
        ext = [fmpq(i, 4) for i in others]
        n = r + len(ext)
        data = []
        for u in range(1, 12 // n + 1):
            y = [fmpq(0)] * (r * u) + sorted(ext * u)
            data.append((y, j * u, direct(y)[j * u]))
        for scale in (1024, 4096):
            z = arb(1) / (2 * scale)
            prev = None
            for y, i, poly in data:
                v = exact_heat(y, i, scale, poly)
                if prev:
                    diff = (arb(1) / (len(y) - n) ** 2 - arb(1) / len(y) ** 2) * z**2
                    assert prev[0] > v[0] and prev[1] < v[1] and prev[2] < v[2]
                    for a, c, w in zip(prev, v, (1, -2, -6)):
                        assert abs((a - c) / (w * diff) - 1) < arb(1) / 20
                    count += 1
                prev = v
    print("Replicated spectrum comparisons", count, flush=True)
    return count


if __name__ == "__main__":
    symbolic()
    assert compare() == (429, 2178)
    for m, j in [
        (3, 1),
        (5, 2),
        (8, 1),
        (8, 3),
        (11, 5),
        (19, 9),
        (21, 10),
        (23, 9),
        (23, 11),
    ]:
        check_root(m, j)
    assert replicas() == 38
