"""Numerical tests of the integral and tail identities in su-projections.tex.

Run with Python 3.12, python-flint 0.9.0 and mpmath 1.3.0. The exact winding
amplitudes and three leading polynomial coefficients are checked symbolically. The remaining comparisons use truncated
series and Gauss-Legendre quadrature. They are independent checks,
without bounds for truncation or quadrature errors.
"""

from flint import fmpz_poly, fmpq_poly, fmpq, arb_poly, arb, ctx
from math import comb, factorial, isqrt
from collections import defaultdict
from mpmath import mp
from check_su_feet_characters import spectrum


def lift_jet(i, c, k):
    # Actual row derivative order i, omitting a common quadratic.
    a = [0] * (i + 1)
    for v in range(min(i, c) + 1):
        a[i - v] = (
            comb(c, v)
            * factorial(i)
            // factorial(i - v)
            * k ** (c - v)
            * (-2 * k) ** (i - v)
        )
    return fmpz_poly(a)


def cofactors(n, top):
    """Expand in the first n-1 rows, keeping every lift through energy top."""
    # Accumulate the m by m cofactors as integer polynomials in T.
    # (used column mask, winding sum, sum k(k-1)/2).
    items = {(0, 0, 0): fmpz_poly([1])}
    lifts = [
        (k, k * (k - 1) // 2)
        for a in range(isqrt(2 * top) + 1)
        for k in (-a, 1 + a)
        if k * (k - 1) <= 2 * top
    ]
    for i in range(n - 1):
        layer = defaultdict(fmpz_poly)
        for k, delta in lifts:
            for c in range(n):
                p = lift_jet(i, c, k)
                if not p:
                    continue
                bit = 1 << c
                for (mask, j, h), q in items.items():
                    if h + delta > top or mask & bit:
                        continue
                    key = (mask + bit, j + k, h + delta)
                    val = p * q
                    layer[key] += -val if (mask >> c).bit_count() % 2 else val
        items = layer
    out = defaultdict(lambda: [fmpz_poly() for _ in range(n)])
    for (mask, j, h), p in items.items():
        c = ((1 << n) - 1 - mask).bit_length() - 1
        out[j, h][c] = p * (-1) ** (c + n - 1)
    return out


def lifts(n, j, H, top):
    """Yield (h, mark, c) for exp(-2T(h+mark*D)) sum c[i](mark+D)^i.

    After removing the shortest exponential, the energy is the sum
    of k(k-1)/2 over all rows plus mark*D. When mark is negative, the
    mark's entire contribution is still nonnegative for 0 <= D <= 1.
    """
    for (r, u), coeff in H.items():
        mark = j - r
        h = u + mark * (mark - 1) // 2
        if h + min(0, mark) <= top:
            yield h, mark, [z * (-1) ** (j * (n - 1)) for z in coeff]


def amplitude(n):
    """Compare every leading coefficient with the two factorial blocks."""
    H = cofactors(n, 0)
    m = n - 1
    D = fmpz_poly([0, 1])
    C = [1]
    for i in range(m):
        C.append(C[-1] * factorial(i))
    for j in range(m + 1):
        d = m - j
        rank = d * j
        row = H[j, 0]
        assert max(a.degree() for a in row) == rank
        leader = fmpz_poly([a[rank] for a in row]) * (-1) ** (j * m)
        assert leader == 2**rank * C[d] * C[j] * D**d * (1 - D)**j
    print(n, "winding amplitudes", n, flush=True)


def shortest(n):
    """Check exact identities of polynomials in D on every inner edge."""
    H = cofactors(n, 0)
    m = n - 1
    D = fmpz_poly([0, 1])
    V = D * (1 - D)
    C = m * V + 1
    for j in range(1, m):
        rank = j * (m - j)
        delta = m - 2 * j
        c = H[j, 0]
        assert max(a.degree() for a in c) == rank

        def coeff(r):
            return fmpz_poly([a[r] for a in c]) * (-1) ** (j * m)

        L = coeff(rank)
        M = coeff(rank - 1)
        N = coeff(rank - 2)
        assert L[m - j] > 0
        assert L == L[m - j] * D ** (m - j) * (1 - D) ** j
        assert 2 * M * V == -rank * L * C
        # Check both the coefficient and its log correction.
        assert 8 * N * V**2 == rank * L * (
            (rank - 1) * (C**2 - 2 * V**2) - delta * (delta * V**2 + 2 * D - 1)
        )
        assert 4 * (2 * N * L - M**2) * V**2 == -rank * L**2 * (
            C**2 + (2 * (rank - 1) + delta**2) * V**2 + delta * (2 * D - 1)
        )

        # The derivative at D=1/2 after taking the logarithm.
        def mid(p):
            return fmpq_poly(p)(fmpq(1, 2))

        assert 2 * mid(M.derivative() * L - M * L.derivative()) == 0
        assert (
            mid(N.derivative() * L - N * L.derivative())
            == -4 * rank * delta * mid(L) ** 2
        )
    print(n, "top three powers on every inner edge", m - 1, flush=True)


def make_series(n, j, D, H, top):
    out = []
    for h, mark, c in lifts(n, j, H, top):
        v = D + mark
        p = sum(fmpq_poly(a) * v**i for i, a in enumerate(c))
        q = sum(fmpq_poly(a) * i * v ** (i - 1) for i, a in enumerate(c) if i)
        if not h and not mark:
            # Two top powers for the shortest lifts in Appendix A.
            m = n - 1
            rank = j * (m - j)
            assert p.degree() == rank and p[rank] > 0
            assert q[rank] / p[rank] == (m - j) / D - j / (1 - D)
            assert 2 * p[rank - 1] / p[rank] == -rank * (m + 1 / (D * (1 - D)))
            assert (
                2 * (q[rank - 1] * p[rank] - q[rank] * p[rank - 1]) / p[rank] ** 2
                == rank * (1 - 2 * D) / (D * (1 - D)) ** 2
            )
        if p or q:
            out.append(
                (
                    arb(h + D * mark),
                    arb(mark),
                    arb_poly(p),
                    arb_poly(q),
                    arb_poly(p.derivative()),
                    arb_poly(q.derivative()),
                )
            )
    return out


def profile(T, F):
    """Return W_D/W and the winding deficit for the retained lift series."""
    W = WD = WT = WDT = arb(0)
    for e, mark, P, Q, U, V in F:
        a = (-2 * T * e).exp()
        w = P(T) * a
        wd = Q(T) * a - 2 * T * mark * w
        wt = U(T) * a - 2 * e * w
        wdt = V(T) * a - 2 * mark * (w + T * U(T) * a) - 2 * e * wd
        W += w
        WD += wd
        WT += wt
        WDT += wdt
    assert W > 0, W
    return WD / W, (WD * WT / W - WDT) / (2 * W)


def spectral(n, j, d, table):
    """Return corrected log slope and deficit by differentiating characters.

    Factor out the common (2 sin(pi D))^(-m) and retain its log derivative.
    """
    z = arb(d)
    cache = {}
    energy = defaultdict(lambda: (arb(0), arb(0)))
    for (e, mark), coeff in table.items():
        if not coeff:
            continue
        if mark not in cache:
            angle = (2 * arb(j) + 2 * z) * mark / n + (n - 1) * (arb(1) / 2 + z)
            cache[mark] = (
                angle.cos_pi(),
                -arb.pi() * (2 * arb(mark) / n + n - 1) * angle.sin_pi(),
            )
        w, h = cache[mark]
        f, fd = energy[e]
        energy[e] = f + coeff * w, fd + coeff * h
    items = [(arb.pi() ** 2 * e / n, f, fd) for e, (f, fd) in energy.items()]
    motion = (arb(n - 1) * z - j) / n

    def call(T):
        A = B = C = E = arb(0)
        for k, w, h in items:
            p = (-k / T).exp()
            A += w * p
            B += h * p
            C += k * w * p
            E += k * h * p
        assert A > 0
        return B / A - (n - 1) * arb.pi() * z.cos_pi() / z.sin_pi() + 2 * T * motion, (
            B * C / A - E
        ) / (2 * A * T * T) - motion

    return call


def rule(nodes):
    grid, weights = mp.gauss_quadrature(nodes, "legendre")
    return [(arb(str((x + 1) / 2)), arb(str(w / 2))) for x, w in zip(grid, weights)]


def check(n, top, L, cases, rules):
    table = spectrum(n, L)
    H = cofactors(n, top)
    for j, v in cases:
        D = fmpq(j, v * (n - 1))
        d = arb(D)
        cot = arb.pi() * d.cos_pi() / d.sin_pi()
        e = spectral(n, j, D, table)
        F = make_series(n, j, D, H, top)
        a, b = e(arb(n))
        u, w = profile(arb(n), F)
        diff = max(abs(a - u + (n - 1) * cot), abs(b - w))
        mass = ((n - 1) * cot - (n - 1 - j) / d + j / (1 - d)) / 2
        assert diff < arb("1e-29")
        assert mass > 0
        err = []
        for r in rules:
            # Parameterize 0<T<n by T=nx and n<T by T=n/x.
            u = sum((e(n * x)[1] + profile(n / x, F)[1] / x**2) * n * w for x, w in r)
            err.append(float(abs(u - mass)))
        R = arb(10) ** 10
        asym = j * (n - 1 - j) * (1 - 2 * d) / (4 * d**2 * (1 - d) ** 2)
        shift = abs(R**2 * profile(R, F)[1] / asym - 1)
        assert shift < arb("1e-8")
        assert err[0] < 2e-12 and err[1] < 2e-18
        print(
            n,
            j,
            D,
            "slope and mean",
            float(diff),
            "mass",
            float(mass),
            "errors",
            *err,
            "tail",
            float(shift),
            flush=True,
        )


if __name__ == "__main__":
    ctx.prec = 310
    mp.dps = 69
    for n in range(2, 13):
        amplitude(n)
        if n >= 4:
            shortest(n)
    rules = [rule(k) for k in (36, 72)]
    for n, top, L in [(4, 13, 12), (5, 12, 12), (6, 11, 12), (7, 10, 12), (8, 9, 11)]:
        check(
            n,
            top,
            L,
            [(j, v) for j in range(1, (n - 2) // 2 + 1) for v in (1, 2)],
            rules,
        )
