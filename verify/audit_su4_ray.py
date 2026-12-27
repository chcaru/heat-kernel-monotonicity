"""Second check on the full rational SU(4) ray in short-rises.

Compute characters by Jacobi-Trudi. Use the radius in turns directly,
translate polynomials locally in z and bound the trigonometric series
by Taylor on each radius interval. For early times, take an antisymmetric
perturbation at the repeated pair, interpolate the Vandermonde and use
Horner bounds.
"""

from collections import defaultdict
from itertools import combinations, product
from math import comb, factorial, prod

from flint import arb, arb_poly, ctx, fmpq as Q, fmpq_poly as Poly
from audit_su4_interval import rows


CROSSINGS = (793675495827, 1211212990849, 1534821781936)
LIMIT = 380
WIDTH = 14
N = 14
NS = 40


def spectral_tail(T):
    # Allow 13*m rather than 5*m, bounding tableau size by 3m.
    def bound(m):
        return (
            20
            * (m + 1) ** 14
            * (4 * m * (m + 4) + 48)
            * (13 * m) ** 2
            * (-T * m * (m + 6) / 2).exp()
        )

    assert bound(WIDTH + 1) < bound(WIDTH) / 2
    return 2 * bound(WIDTH)


def weights(data, kind):
    # Records in (angular frequency, derivative type, exponent of z).
    out = defaultdict(lambda: defaultdict(arb))
    for p, row in data.items():
        if kind == "first" and p != 15:
            continue
        w = (-arb(p) / 8).exp()
        if kind == "mixed":
            terms = [(p - 20, p - 15), (p + 28, (p + 33) * 16)]
        elif kind == "second":
            terms = [(p - 15, -1)]
        else:
            terms = [(0, 1)]
        for degree, c in terms:
            if not c:
                continue
            assert degree >= 0
            for k, a in row.items():
                out[k][degree] += c * a * w
    return out


def panel(table, kind, center, h, tail):
    # Taylor for mixed and first uses sin(freq*s), for second uses cos(freq*s).
    # Near the origin omit the exact zero, dividing by s.
    zero = center == 0
    power = 2 if kind == "second" else 1
    error = tail * (1 if zero or power == 2 else center + h)
    polys = [defaultdict(arb) for _ in range(N)]
    for k, row in table.items():
        omega = arb.pi() * k / 8
        factor = omega**power
        rot = [((center * k) / 8 + arb(i) / 2).cos_pi() for i in range(4)]
        error += (
            sum(abs(x) for x in row.values())
            * factor
            * (h * omega) ** N
            / factorial(N)
            / (h if zero else 1)
        )
        for j in range(N):
            val = factor * rot[(power + j + 2) % 4]
            for degree, m in row.items():
                polys[j][degree] += val * m
            factor *= omega / (j + 1)
    if zero:
        assert all(x == 0 for x in polys.pop(0).values())
    values = [arb_poly([p[i] for i in range(max(p) + 1)]) for p in polys]
    assert error < (arb(1) / 100 if kind != "first" else arb("1e-4"))
    return values, error


def test(table, kind, tail):
    # Interval Taylor in z, retaining every coefficient.
    count = 0
    minimum = arb(100)
    for i in range(NS):
        start = arb(i) / NS
        end = arb(i + 1) / NS
        if kind == "first" and i >= 39:
            continue
        if kind == "second" and i < 32:
            continue
        center = end if i else arb(0)
        h = end - start
        polys, err = panel(table, kind, center, h, tail)
        pending = [(arb(0), arb(1))]
        while pending:
            a, b = pending.pop()
            z = (a + b) / 2
            r = arb(0, ((b - a) / 2).upper())
            X = arb_poly([z, 1])
            lo = hi = arb(0)
            for p in reversed(polys):
                val = p(X)(r)
                bot, top = (-hi, -lo) if i else (lo, hi)
                lo = val.lower() + h * bot.min(arb(0))
                hi = val.upper() + h * top.max(arb(0))
            total = lo
            if total > err:
                minimum = minimum.min(total - err)
                count += 1
            else:
                assert b - a > arb(1) / 2048, (kind, i, z, total, err)
                pending.extend([(a, z), (z, b)])
    print(kind, count, "rectangles, margin", minimum.lower().str(6), flush=True)


def spectral():
    allrows = rows(WIDTH)
    data = {p: v for p, v in allrows.items() if p <= LIMIT}
    q = arb(1) / 2
    err = spectral_tail(q)
    for p, row in allrows.items():
        if p > LIMIT:
            err += (
                20
                * (p + 48)
                * (-arb(p) / 8).exp()
                * sum((arb.pi() * k / 8) ** 2 * m for k, m in row.items())
            )
    assert err < arb("0.0001")
    for kind in ("first", "second", "mixed"):
        table = weights(data, kind)
        test(table, kind, err)
    tail = spectral_tail(arb(79) / 100)
    for j, lo in enumerate(CROSSINGS):
        for i, sign in ((0, -1), (1, 1)):
            t = arb(lo + i) / 10**12
            assert t > arb(79) / 100
            total = arb(0)
            for p, row in allrows.items():
                values = arb(0)
                for k, m in row.items():
                    k8 = arb(k) / 8
                    left = k8 * 143 / 144
                    if j == 1:
                        values += m * (k8.cos_pi() - left.cos_pi())
                    else:
                        values -= (
                            m * (arb.pi() * k8) * (k8 if j == 0 else left).sin_pi()
                        )
                total += values * (-t * p / 4).exp()
            assert sign * total > tail + arb("1e-17")
            print(lo + i, total.str(9))


W = [Q(k, 16) for k in (5, 5, 1, -11)]
U = [Q(1, 2), Q(-1, 2), Q(0), Q(0)]
C = Q(4, 5)
Q0 = sum(x * x for x in W)
S = Q(39, 2)
X = Poly([0, 1])
G = Q(1, 5)
ORDER = 16
A = list(combinations(range(4), 2))


def image_table():
    # Differentiate along (1,-1,0,0)/2 by exact interpolation of
    # the degree-six alternant in the perturbation parameter.
    result = {}
    for k in product(range(-3, 4), repeat=4):
        if sum(k):
            continue
        y = [x * X + z for x, z in zip(W, k, strict=True)]

        def alt(j):
            return prod(y[a] - y[b] + (U[a] - U[b]) * j for a, b in A)

        value = alt(0)
        deriv = (
            sum(
                c * alt(j)
                for c, j in zip(
                    (-1, 9, -45, 45, -9, 1), (-3, -2, -1, 1, 2, 3), strict=True
                )
            )
            / 60
        )
        b = 2 * sum(x * z for x, z in zip(k, W, strict=True))
        key = (sum(a * a for a in k), b)
        acc = result.setdefault(key, [Poly([0]), Poly([0])])
        acc[0] += deriv
        acc[1] -= (k[0] - k[1]) * value
    assert result[0, 0] == [3 * X**5 / 64, 0]
    return result


def dyads(q, a, b):
    # Upper bound from the sum of absolute Taylor terms at midpoint.
    return sum(abs(v) for v in q(Poly([(a + b) / 2, (b - a) / 2])).coeffs())


def interior(data):
    for j in range(0, 16):
        if 0 < j < 5:
            continue
        a, b = Q(j, 20), Q(j + 1 if j else 5, 20)
        u = [arb(0), arb(0)]
        for (d, rate), p in data.items():
            if not d:
                continue
            D = d + min(rate * a, rate * b)
            assert S * D > 8 if not j else S * D > 2
            f = (-arb(D) * S).exp()
            for i, r in enumerate((0, 1) if j else (5, 7)):
                for n, y in enumerate(p):
                    it = y
                    for m in range(r + 1):
                        u[i] += (
                            f
                            * S ** (n + r - m)
                            * abs(rate) ** (r - m)
                            * dyads(it, a, b)
                            / factorial(r - m)
                        )
                        it = it.derivative() / (m + 1)
        err = u[0] / a**5 if j else u[0]
        diff = u[1] / a**6 + 5 * u[0] / a**7 if j else 2 * u[1]
        assert err < arb("0.01") and diff < arb("0.23"), (j, err, diff)
    print("12 interior bounds using symmetric perturbations.")


def wall_polynomials(data, J):
    g = {}
    h = X
    u = 1 - X
    for (d, rate), pol in data.items():
        f = [y(u) for y in pol]
        # Ordinary first and second h derivatives of the full exponential term.
        df = [f[0].derivative(), f[1].derivative() + rate * f[0], rate * f[1]]
        ddf = [
            df[0].derivative(),
            df[1].derivative() + rate * df[0],
            df[2].derivative() + rate * df[1],
            rate * df[2],
        ]
        result = [Poly([0]) for _ in range(J)]
        v0 = -C * h
        v1 = 2 * Q0 * u * h
        if J == 3:
            for j, x in enumerate(df):
                result[j] += h * x
            for j, x in enumerate(f):
                result[j] += (v0 - 2) * x
                result[j + 1] += v1 * x
        else:
            for j, x in enumerate(ddf):
                result[j] += h * h * x
            for j, x in enumerate(df):
                result[j] += (2 * v0 - 4) * h * x
                result[j + 1] += 2 * v1 * h * x
            for j, x in enumerate(f):
                result[j] += (6 - 4 * v0 + v0 * v0) * x
                result[j + 1] += (-4 * v1 + 2 * v0 * v1 - 2 * Q0 * h * h) * x
                result[j + 2] += v1 * v1 * x
        g[d + rate, -rate - 2] = result
    return g


def remainder(data, J):
    rem = arb(0)
    for (d, rate), row in data.items():
        if not d:
            continue
        D = d + min(0, rate * G)
        assert D * S > 2 * J - 1
        for j, p in enumerate(row):
            for r in range(J + 1):
                v = dyads(p, Q(0), G)
                rem += (
                    (-arb(D) * S).exp()
                    * abs(rate) ** (J - r)
                    * S ** (j + J - r)
                    * v
                    / factorial(J - r)
                )
                p = p.derivative() / (r + 1)
    print(J, "wall error", rem.str(5))
    assert rem < (arb("0.3") if J == 3 else arb(10))


def positive(p):
    if not p:
        return
    while p[0] == 0:
        p = p.right_shift(1)
    for i in range(32):
        # Horner on a nonnegative interval, taking only a lower bound.
        left = i * G / 32
        c = p(X + left).coeffs()
        y = Q(0)
        for a in c[::-1]:
            y = a + min(0, y) * G / 32
        assert y > 0, (i, y)


def leading(rows, J):
    f, g = rows[0, -2], rows[0, 0]
    assert {k for k in rows if k[0] == 0} == {(0, -2), (0, 0)}
    assert not f[-1]
    for j, p in enumerate(f):
        assert all(p[r] == 0 for r in range(j))

    def term(m):
        return sum(
            Q(factorial(m), factorial(m - i) * 2**i) * v.right_shift(i)
            for i, v in enumerate(f)
            if m >= i
        )

    # All finite differences at the start of the unused series are positive.
    levels = [term(m) for m in range(ORDER + 1, ORDER + J)]
    while levels:
        positive(levels[0])
        levels = [b - a for a, b in zip(levels, levels[1:])]
    a = [Poly([0]) for _ in range(ORDER + 1)]
    for i in range(ORDER + 1):
        z = term(i) * (2 * X) ** i / factorial(i)
        if i < J:
            z += g[i]
        assert all(z[m] == 0 for m in range(J))
        for m in range(i + 1):
            a[m] += z.right_shift(J) * comb(i, m) * S ** (i - m)
    a[0] -= Q(1, 2) if J == 3 else 200
    for p in a:
        positive(p)
    print("Direct wall test with", J, "powers removed.")


def early():
    pi = arb.pi()
    assert 2 * pi**2 > S and pi / 4 < C and 2 * Q0 * S - 17 > 8
    v = [(W[i] - W[j]) * (1 - G) for i, j in A if W[i] != W[j]]
    assert sum(1 - pi * x * (pi * x).cot() for x in v) < 17 * (1 - G) ** 2
    # Same absolute shell bound as in the proof, now starting at m=4.
    # The antisymmetric direction is an average of two signed coordinate
    # derivatives, so the common majorant still applies.
    assert (arb(6) / 5) ** 17 * (-8 * arb(S)).exp() < arb(1) / 2
    assert 2 * 10**5 * 10**17 * S**8 * (-arb(S) * (12 - 2 * G)).exp() < arb("1e-50")
    # Reinsert even after the worst extra factor from dividing by s.
    assert arb("0.23") + 10 * 4**7 * arb("1e-50") < 8 * (arb(3) / 64 - arb("0.01"))
    data = image_table()
    interior(data)
    for J in [3, 4]:
        table = wall_polynomials(data, J)
        remainder(table, J)
        leading(table, J)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 384
    early()
    spectral()
