"""Independent Taylor checks of the shape derivative and escaping zeros.

Each sum and its shape derivative use the same fixed total shape. The
remainder is bounded directly by the tail of the exponential series.
The last two checks bracket roots by direct Kummer evaluations.
Python 3.12, python-flint 0.9.0.
"""

from flint import arb, ctx
from check_beta_schwarz_plot import data


def taylor(a, b, s, N=640):
    # Raw integrals E[V^j exp(-sV)] and their shape derivatives, j<=4.
    n = a + b
    z = abs(s)
    r = z / (N + 1)
    assert r < 1 and a > 0 and b > 0
    vals = [arb(0) for _ in range(5)]
    derivatives = [arb(0) for _ in range(5)]
    coeff = arb(1)
    prod = arb(1)
    logder = arb(0)
    for k in range(N + 4):
        # prod=(a)_k/(n)_k, logder=sum_{i<k} 1/(a+i).
        if k == 0:
            parts = [coeff]
        else:
            prod *= (a + k - 1) / (n + k - 1)
            logder += 1 / (a + k - 1)
            coeff *= (-s) / k
            parts = [coeff] + parts[:4]
        for j, t in enumerate(parts):
            if k - j < N:
                value = prod * t
                vals[j] += value
                derivatives[j] += value * logder
    # For k=N+i the coefficient of |s|^k/k! has derivative at most
    # (N+i+j)/a. The omitted factorial series has ratio at most r.
    first = z**N / arb.fac_ui(N)
    for j in range(5):
        vals[j] += arb(0, first / (1 - r))
        derivatives[j] += arb(0, first * ((N + j) / (1 - r) + r / (1 - r) ** 2) / a)
    M = vals[0]
    assert M > 0
    m = [v / M for v in vals]
    dm = [(v - t * derivatives[0]) / M for v, t in zip(derivatives, m)]
    mu = m[1]
    var = m[2] - mu**2
    skew = m[3] - 3 * mu * m[2] + 2 * mu**3
    fourth = m[4] - 4 * m[3] * mu - 3 * m[2] ** 2 + 12 * m[2] * mu**2 - 6 * mu**4
    dvar = dm[2] - 2 * mu * dm[1]
    dskew = dm[3] - 3 * (dm[1] * m[2] + dm[2] * mu) + 6 * mu**2 * dm[1]
    p = mu - s * var
    first = -2 * var + s * skew
    second = 3 * skew - s * fourth
    dp = dm[1] - s * dvar
    dfirst = -2 * dvar + s * dskew
    return p, first, second, dp, (dfirst * p - first * dp)


def signs(vals):
    assert all(v > 0 or v < 0 for v in vals)
    out = []
    for v in vals:
        sig = int(v > 0) * 2 - 1
        if not out or sig != out[-1]:
            out.append(sig)
    return out


def grid_check():
    ctx.prec = 720
    # Values in eighths. Cover both boundaries, both sides of each,
    # and pairs with distance exactly one.
    grid = [1, 4, 8, 9, 12, 16, 17, 22, 24, 32, 39, 48]
    nodes = [0, 1, 2, 4, 6, 8, 10, 12, 15, 20, 25, 32, 45, 68, 90, 120]
    tests = 0
    long = 0
    local = 0
    for ai in grid:
        for bi in grid:
            a = arb(ai) / 8
            b = arb(bi) / 8
            for sign in [-1, 1]:
                q = []
                val = []
                slope = []
                for x in nodes:
                    s = arb(sign * x)
                    p, u, v, dp, num = taylor(a, b, s)
                    for v1, v2 in zip((p, u, v), data(a, b, s)):
                        assert v1.overlaps(v2) and v1.rad() < arb(2) ** (-180)
                    q.append(3 * u * u / 2 - p * v)
                    if ai > 8 and bi > 8:
                        assert p > 0 and u < 0
                        val.append(dp)
                        slope.append(num)
                        local += 1
                    tests += 1
                change = (bi < 16 and bi != 8) if sign > 0 else ai < 8
                assert signs(q) == ([1, -1] if change else [1]), (
                    ai,
                    bi,
                    sign,
                    signs(q),
                )
                if val:
                    expect = ai > bi - 8 if sign > 0 else ai < bi + 8
                    # A crossing can be far out when a-b is near one of the
                    # boundary values. Use a separate positive series there.
                    # Reflection gives P_a(x)=1-P_b(-x), so its shape
                    # derivative at x equals the reflected derivative at -x.
                    left, right = (b, a) if sign > 0 else (a, b)
                    p, u, _, dp, num = taylor(left, right, arb(-2048), 4096)
                    val.append(dp)
                    slope.append(-((1 - p) * num + u * dp) / p if sign > 0 else num)
                    long += 1
                    assert signs(val) == ([1, -1] if expect else [1]), (
                        ai,
                        bi,
                        sign,
                        signs(val),
                    )
                    assert signs(slope) == ([1, -1] if sign > 0 or expect else [1]), (
                        ai,
                        bi,
                        sign,
                        signs(slope),
                    )
    print("Taylor comparisons", 3 * tests)
    print("shape tests", local + long)


def check_sch(a, L):
    eps = (-L).exp()
    cases = [
        (a, 1 + eps, 2, 2 * (a + 1).gamma(), "Q", 1),
        (a, 1 - eps, 2, (a + 1).gamma(), "p", 1),
        (a, 1 - eps, 3, 2 * (a + 1).gamma(), "dp", 1),
        (1 - eps, a, 4, 6 * (a + 1).gamma(), "Q", -1),
        (a, 2 - eps, 5, 6 * (a + 2).gamma(), "Q", 1),
        (a, 1 - eps, 6, 6 * (a + 2).gamma(), "Q", 1),
    ]
    for shape, b, j, c, mode, sign in cases:
        center = L + (a + j) * L.log() - c.log()
        delta = 2 * (a + j) ** 2 * L.log() / L

        def fn(t):
            p, u, v = data(shape, b, sign * t)
            if mode == "p":
                return p
            if mode == "dp":
                return -u
            return 3 * u**2 / 2 - p * v

        lo, hi = center - delta, center + delta

        assert fn(lo) > 0 and fn(hi) < 0, (a, L, j, mode, fn(lo).str(6), fn(hi).str(6))
    return len(cases)


def check_ratio(a, c, eps):
    n = 1 + a + c - eps
    crossing = 4 * a * c / eps + arb(5) / 2 - 2 * (a + c)
    minimum = 6 * a * c / eps + 3 - 3 * (a + c)

    def vals(s):
        p, u, _ = data(a, n - a, s)
        q, v, _ = data(c, n - c, s)
        return q - p, (1 - p) * v - (1 - q) * u, (p - q) / (1 - q)

    width = 20 * eps
    assert vals(crossing - width)[0] > 0 and vals(crossing + width)[0] < 0
    assert vals(minimum - width)[1] < 0 and vals(minimum + width)[1] > 0
    depth = (c - a) * eps**3 / (108 * (a * c) ** 2)
    assert abs(vals(minimum)[2] / depth - 1) < 10 * eps
    return 2


def main():
    grid_check()
    ctx.prec = 1152
    print(
        "Schwarzian and stationary brackets",
        sum(
            check_sch(arb(a) / 4, arb(L))
            for a in [1, 4, 6, 8, 20]
            for L in [96, 240, 480]
        ),
    )
    print(
        "ratio brackets",
        sum(
            check_ratio(arb(a) / 4, arb(c) / 4, arb(1) / N)
            for a, c in [(4, 5), (4, 8), (7, 18), (15, 16), (16, 28)]
            for N in [64, 256, 2048]
        ),
    )


if __name__ == "__main__":
    main()
