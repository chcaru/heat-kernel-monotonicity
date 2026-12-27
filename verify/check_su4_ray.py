"""The SU(4) ray with turns (5,5,1,-11)/16 for every radius and time.

Run python verify/check_su4_ray.py. The calculation uses integers and
rational intervals. It covers 0<s<=1 including the two collision limits.
The Gaussian and character arguments overlap at t=1/2. The same
polynomial tests cover every pair of radii, without listing the pair.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial

from check_su4_onset import Ball, PI, UNIT, decay, shell, trig

W = tuple(Q(x, 16) for x in (5, 5, 1, -11))
SQUARE = sum(x * x for x in W)
PAIRS = tuple(combinations(range(4), 2))
SHIFTS = [k for k in product(range(-2, 3), repeat=4) if sum(k) == 0 and any(k)]
L = 19
H = Q(1, 5)
C = Q(11, 14)
HEAD = 12
WIDTH = 14
ORDER = 90
CUT = 320
DEGREE = 350
CROSSINGS = (793675495827, 1211212990849, 1534821781936)
DEN = 10**12


def mul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def add(*args):
    c = [Q(0)] * max(map(len, args))
    for a in args:
        for i, x in enumerate(a):
            c[i] += x
    return c


def bern(a):
    """Exact coefficients in the Bernstein basis on [0,1]."""
    d = len(a) - 1
    return [
        sum(Q(comb(n, i), comb(d, i)) * a[i] for i in range(n + 1))
        for n in range(d + 1)
    ]


def on(a, c, x):
    """Power coefficients of a(c+x*u) in u."""
    return [
        sum(comb(i, j) * c ** (i - j) * x**j * v for i, v in enumerate(a) if i >= j)
        for j in range(len(a))
    ]


def linear(k):
    """F_k as a polynomial in T, with coefficients in h=1-s."""
    z = [x + y for x, y in zip(W, k, strict=True)]
    v, b = [1], [0]
    for i, j in PAIRS:
        a = [z[i] - z[j], W[j] - W[i]]
        b = add(mul(b, a), v if i == 0 else [0])
        v = mul(v, a)
    return b, mul([-2 * z[0], 2 * W[0]], v)


def shell_tail():
    # This same bound covers all the derivatives used below,
    # before dividing by a power of s on intervals away from 0.
    first = 10**5 * 8**17 * L**8 * decay((6 - 2 * H) * L)
    ratio = Q(10, 8) ** 17 * decay(6 * L)
    assert ratio < Q(1, 2) and 2 * first < Q("1e-15")
    return 2 * first


def interior_term(k, lo, u, r):
    """Bound |(d/ds)^r of one term|/r!, exponent and amplitude together."""
    b = 2 * sum(a * x for a, x in zip(k, W, strict=True))
    h = sum(a * a for a in k) + min(lo * b, u * b)
    assert h * L > r + 1
    val = 0
    for j, row in enumerate(linear(k)):
        for i in range(min(len(row) - 1, r) + 1):
            p = [comb(n, i) * x for n, x in enumerate(row) if n >= i]
            upper = max(map(abs, bern(on(p, 1 - lo, lo - u))))
            val += upper * abs(b) ** (r - i) * L ** (j + r - i) / factorial(r - i)
    return val * decay(L * h)


def interior():
    # The sine contribution per unit s increases by partial fractions.
    weights = [W[i] - W[j] for i, j in PAIRS if W[i] != W[j]]
    end = 1 - H
    assert all(0 < x <= 1 for x in weights)
    b = sum(1 - PI * (x * end) * trig(x * end, True) / trig(x * end) for x in weights)
    assert b < 17 * end**2
    assert 2 * L * SQUARE - 17 > 8
    knots = [0, Q(2, 5), Q(3, 5), Q(7, 10), end]
    for lo, u in zip(knots, knots[1:]):

        def bound(r):
            return shell_tail() + sum(interior_term(k, lo, u, r) for k in SHIFTS)

        if not lo:
            # E=O(s^5) and E is odd. Taylor with integral remainder
            # gives |E/s^5| and |(E/s^5)'/s| from orders 5 and 7.
            err, diff = bound(5), 2 * bound(7)
        else:
            err = bound(0) / (lo**5)
            diff = bound(1) / (lo**6) + 5 * err / (lo * lo)
        assert err < Q(1, 250) and diff < Q(27, 100)
    assert 8 * (Q(3, 64) - Q(1, 250)) > Q(27, 100)
    print("Four intervals to s=4/5. Error < 1/250, derivative/s < 27/100.")


def step(p, b, r):
    """Apply h*d/dh + 2hT*(1-h)*|w|^2 - (11/14)h - r, including the exponential."""
    out = []
    for i in range(len(p) + 1):
        a = p[i] if i < len(p) else [0]
        c = p[i - 1] if i else [0]
        out.append(
            add(
                [(j - r) * x for j, x in enumerate(a)],
                mul([0, -C], a),
                mul([0, 2 * SQUARE - b, -2 * SQUARE], c),
            )
        )
    return out


def coefficient(k, J):
    d = sum(a * a + 2 * x * a for a, x in zip(k, W, strict=True))
    b = -2 * sum(a * x for a, x in zip(k, W, strict=True))
    p = linear(k)
    for r in range(2, J):
        p = step(p, b, r)
    return d, b, p


def wall_error(k, J):
    d, b, rows = coefficient(k, J)
    if not d:
        assert k in ((-1, 0, 0, 1), (0, -1, 0, 1))
        return Ball(0, 0)
    b -= 2
    w = d + min(0, b * H)
    assert w * L > 2 * J - 1
    # In the sum, derivatives of orders below J vanish at h=0.
    val = sum(
        Q(comb(i, r), factorial(J - r))
        * abs(c)
        * H ** (i - r)
        * abs(b) ** (J - r)
        * L ** (j + J - r)
        for j, row in enumerate(rows)
        for i, c in enumerate(row)
        for r in range(min(i, J) + 1)
    )
    return val * decay(w * L)


def wall_head(J):
    # Terms of zero energy at the wall. Multiply by exp(2Th).
    d, b, f = coefficient((0, 0, 0, 0), J)
    assert d == b == 0 and not any(f[-1])
    d, b, g = coefficient((-1, 0, 0, 1), J)
    assert d == 0 and b == 2
    d, b, z = coefficient((0, -1, 0, 1), J)
    assert d == 0 and b == 2
    p = []
    for j in range(HEAD + 1):
        c = add(
            *(
                mul([0] * (j - r) + [Q(2 ** (j - r), factorial(j - r))], f[r])
                for r in range(min(j + 1, len(f)))
            )
        )
        if j < J:
            c = add(c, g[j], z[j])
        assert not any(c[:J])
        p.append(c[J:])
    # Coefficients in T-L, then Bernstein on 0<=h<=1/5.
    for j in range(HEAD + 1):
        c = add(*(mul([comb(i, j) * L ** (i - j)], p[i]) for i in range(j, HEAD + 1)))
        low = min(bern(on(c, 0, H)))
        assert low >= 0
        if not j:
            assert low > (Q(7, 10) if J == 3 else 288)
    # For j>HEAD divide the jth coefficient by (2h)^j/j!.
    # The result is a polynomial in j of degree <= J-2.
    assert all(not any(a[:i]) for i, a in enumerate(f))
    rows = [
        add(
            *(mul([Q(comb(j, r) * factorial(r), 2**r)], f[r][r:]) for r in range(J - 1))
        )
        for j in range(HEAD + 1, HEAD + J)
    ]
    while rows:
        assert min(bern(on(rows[0], 0, H))) > 0
        rows = [add(b, [-x for x in a]) for a, b in zip(rows, rows[1:])]


def early():
    assert PI * PI > L * Q(1, 2) and PI < 4 * C
    assert SQUARE == Q(43, 64)
    interior()
    for J in (3, 4):
        wall_head(J)
        error = shell_tail() + sum(wall_error(k, J) for k in SHIFTS)
        assert error < (Q(1, 5) if J == 3 else 6)
    print("On 4/5 <= s <= 1 the two lower bounds are 7/10-1/5 and 288-6.")
    print(
        "Strict decrease on the whole ray and strict convexity on its final fifth for T >= 19."
    )


def spectral_data():
    table = defaultdict(Counter)
    for m in range(1, WIDTH):
        for p, row in shell(m).items():
            assert 2 * m * (m + 6) <= p <= 4 * m * (m + 4)
            for k, v in row.items():
                if k:
                    table[p][abs(k)] += v
    assert sorted(table)[:2] == [15, 20] and 11 * PI < 40
    return table


def tail(m, a):
    # Dominates all three spatial tests, with at most 5m frequency.
    return (
        (m + 1) ** 14
        * (5 * m) ** 2
        * 17
        * (4 * m * (m + 4) + 33)
        * decay(a * m * (m + 6) / 2)
    )


def remainders(table):
    # Ratios decrease in every factor of the bound, for a>=1/2.
    assert tail(WIDTH + 1, Q(1, 2)) < tail(WIDTH, Q(1, 2)) / 2
    far = 2 * tail(WIDTH, Q(1, 2))
    discarded = sum(
        17
        * (p + 33)
        * decay(Q(p, 8))
        * sum(Q(2 * k, 5) ** 2 * v for k, v in row.items())
        for p, row in table.items()
        if p > CUT
    )
    assert 5 * PI < 16
    # For |cos| and |sin(x)/x| use the same Taylor majorant.
    taylor = sum(
        tail(m, Q(1, 2)) * Q((5 * m) ** (2 * ORDER), factorial(2 * ORDER))
        for m in range(1, WIDTH)
    )
    assert far < Q("3e-6") and discarded < Q("2e-4") and taylor < Q("2e-6")
    print("Spatial and time polynomial errors below 0.001 including spectral tails.")


def jets(table):
    # D_p(s) = -A'_p(s)/s, x=s^2.
    out = {}
    for p, row in table.items():
        if p > CUT:
            continue
        temp = []
        wt = decay(Q(p, 8))
        for k, v in row.items():
            w = PI * k / 8
            temp.append((v, w * w, w * w))
        cells = []
        for j in range(ORDER):
            cells.append(wt * sum(v * y for v, w, y in temp))
            temp = [(v, w, -w * y / ((2 * j + 2) * (2 * j + 3))) for v, w, y in temp]
        out[p] = cells
    return out


def bern1(values):
    # Lower integer Bernstein coefficients on [0,1] at the given degree.
    n = len(values) - 1
    return [
        sum(a * comb(i, k) // comb(n, k) for k, a in enumerate(values[: i + 1]))
        for i in range(n + 1)
    ]


def right(B, a, b):
    # Bernstein coefficients on [a/b,1] via de Casteljau.
    C = []
    while B:
        C.append(B[-1])
        B = [((b - a) * x + a * y) // b for x, y in zip(B, B[1:])]
    return C[::-1]


def left(B, a, b):
    return right(B[::-1], b - a, b)[::-1]


def bern2(table, deg):
    # Lower Bernstein coefficients for sparse rows.
    indices = sorted(table)
    assert max(indices) <= deg
    rows = [[0] * ORDER for _ in range(deg + 1)]
    for p in indices:
        ratio = comb(deg, p)
        vals = table[p]
        for i in range(p, deg + 1):
            c = comb(i, p)
            v = rows[i]
            for j, a in enumerate(vals):
                v[j] += a * c // ratio
    return rows


def pol(jets):
    p1 = {}
    p2 = {}
    for p, V in jets.items():
        B = bern1([x.low for x in V])
        if p == 15:
            assert min(left(B, 39**2, 40**2)) > UNIT // 16
        for j, k in ((p - 20, p - 15), (p + 28, 16 * (p + 33))):
            if k > 0:
                old = p1.get(j, [0] * ORDER)
                p1[j] = [a + k * b for a, b in zip(old, B)]
        p2[p - 15] = right(
            bern1([-(2 * i + 1) * x.high for i, x in enumerate(V)]), 4**2, 5**2
        )
    return p1, p2


def spectral(table):
    remainders(table)
    mixed, second = pol(jets(table))
    assert min(map(min, bern2(mixed, DEGREE))) > Q(13, 20) * UNIT
    assert min(map(min, bern2(second, DEGREE))) > 4 * UNIT
    print("Bernstein bidegree (89,350). Mixed test above 0.65, curvature above 4.")
    print("Leading sign above 1/16 for s <= 39/40.")


def brackets(table):
    r = Q(143, 144)
    terms = [defaultdict(lambda: Ball(0, 0)) for _ in CROSSINGS]
    for p, row in table.items():
        for k, v in row.items():
            a = Q(k, 8)
            terms[0][p] -= v * PI * a * trig(a)
            terms[1][p] += v * (trig(a, True) - trig(r * a, True))
            terms[2][p] -= v * PI * a * trig(r * a)
    for j, (n, data) in enumerate(zip(CROSSINGS, terms, strict=True)):
        bound = 2 * tail(WIDTH, Q(n, DEN))
        assert Q(n, DEN) > Q(1, 2) and bound < Q("1e-19")
        for i, sign in enumerate((-1, 1)):
            t = Q(n + i, DEN)
            value = sum(c * decay(p * t / 4) for p, c in data.items())
            assert sign * value > bound + Q("1e-17")
        print(n, "< 10^12 times threshold", j + 1, "<", n + 1)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    early()
    table = spectral_data()
    spectral(table)
    brackets(table)


if __name__ == "__main__":
    main()
