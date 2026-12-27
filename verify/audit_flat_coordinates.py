"""Independent coordinate-reflection checks in flat-surfaces.tex.

The first calculation covers the full middle region via the Fourier
series and monotonicity of xQ(x) and P(x). It does not use either
constant from a printed row. The other checks compare signed derivatives
at particular radii and times, using the Gaussian and Fourier series.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod

from flint import arb, ctx


def ball(v):
    return arb(v.numerator)/v.denominator


def fourier_equator(t):
    # f, d_t f, d_t^2 f, -d_r f, -d_t d_r f at pi/2.
    # Every omitted summand has magnitude <= 2*n^4 exp(-t*n^2).
    m = 96
    assert t > arb("0.049") and 2*(-t*(2*m+1)).exp() < arb(1)/2
    err = arb(0, (4*m**4*(-t*m*m).exp()).abs_upper())
    f, g, h, d, e = 1+err, err, err, err, err
    for n in range(1, m):
        z = (-1)**(n//2)*2*(-n*n*t).exp()
        if n % 2:
            d += n*z
            e -= n**3*z
        else:
            f += z
            g -= n**2*z
            h += n**4*z
    assert f > 0 and g > 0 and d > 0
    return d/f, g/d, t*(g/f-e/d), t*(e/d-h/g)


def compact():
    # At x=0 use the nonnegative limit of 1/P. On the whole x
    # interval use the right endpoint for N and the left for 1/P.
    grid = [0] + list(range(5, 401))
    values = {i: fourier_equator(arb(i)/100)[:2] for i in grid[1:]}
    X = [(b*values[b][1]/100, 1/values[a][0] if a else 0)
         for a, b in zip(grid, grid[1:])]
    count = 0
    low = arb(2)
    for j in range(1000, 4000):
        y = arb(2*j+1, 1)/2000
        p, q, alpha, gamma = fourier_equator(y)
        C = alpha/(y*p)
        H = 2*(alpha-1)*p+(gamma-1)*q
        assert C > 0 and H > 0
        for n, ip in X:
            v = C*n+H*ip
            assert v > 1, (j, v)
            low = min(low, v.lower())
            count += 1
    print(f"Direct Fourier derivative: {count} boxes, minimum exceeds "
          f"{int((10000*low).floor().unique_fmpz())}/10000")


@cache
def circle(a, r, gaussian):
    # Period 2, exponent a, first two ordinary derivatives in a half-turn.
    assert -1 <= r <= 1 and F(1, 2) <= a <= 64
    u, v = ball(a), ball(r)
    pi = arb.pi()
    f = g = h = arb(0)
    if gaussian:
        m = 24
        # Omitted terms with |k| >= m have distance in [|k|,3|k|].
        # 1 + 6*a*k + 2*a + 36*a^2*k^2 < 200000*k^2.
        assert 2*(-u*(2*m+1)).exp() < arb(1)/2
        tail = 800000*m*m*(-u*m*m).exp()
        for k in range(-m+1, m):
            z = v-2*k
            d = -2*u*z
            w = (-u*z*z).exp()
            f += w
            g += d*w
            h += (d*d-2*u)*w
        c = (u/pi).sqrt()*2
    else:
        m = 96
        x = pi*pi/(4*u)
        assert 2*(-x*(2*m+1)).exp() < arb(1)/2
        tail = 4*pi*pi*m*m*(-x*m*m).exp()
        f = arb(1)
        for k in range(1, m):
            w = 2*(-x*k*k).exp()
            d = pi*k
            z = w*(k*v).cos_pi()
            f += z
            g -= d*w*(k*v).sin_pi()
            h -= d*d*z
        c = arb(1)
    err = arb(0, tail.abs_upper())
    assert err.abs_upper() < arb("1e-108")
    return tuple((entry+err)*c for entry in (f, g, h))


def jets(a, r, code, gaussian):
    # Gradient and Hessian in half-turn coordinates.
    n = len(a)
    g = [arb(0) for _ in a]
    h = [[arb(0) for _ in a] for _ in a]
    for word in code:
        p, dp, ddp = zip(*(circle(w, t-bit, gaussian)
                           for w, t, bit in zip(a, r, word)))
        q = prod(p)
        for i in range(n):
            g[i] += q*dp[i]/p[i]
            for j in range(n):
                z = ddp[i] if j == i else dp[i]*dp[j]/p[j]
                h[i][j] += q*z/p[i]
    return g, h


def test(a, r, code, free, sign, pair=None):
    values = []
    for gaussian in (True, False):
        g, h = jets(a, r, code, gaussian)
        if pair is None:
            values.append(sum(g[i] for i in free))
            assert all(v.contains(0) for i, v in enumerate(g) if i not in free)
        else:
            i, j = pair
            assert all(v.contains(0) for v in g)
            values.append(sum(h[k][i]/ball(a[i])-h[k][j]/ball(a[j]) for k in free))
    assert values[0].overlaps(values[1]), (a, r, values)
    if sign:
        assert all(z*sign > 0 for z in values), (a, r, values)
    elif sign == 0:
        assert all(z.contains(0) for z in values)
    return values[0]


def repetition(n):
    return ((0,)*n, (1,)*n)


def odd(n):
    return [word for word in product(range(2), repeat=n) if sum(word) % 2]


def triples():
    # Choose the representative with free angle <= pi/2.
    count = 0
    for scale in (F(1, 2), F(1), F(5)):
        for c, b, a in combinations_with_replacement(range(1, 10), 3):
            A, B, C = a*scale, b*scale, c*scale
            if a == c or a == 2*b == 2*c:
                continue
            if a <= b+c:
                if b == c:
                    A, B, C = C, A, B
                assert B > C and A > B-C
                test((A, B, C), ((1-(B-C)/A)/2, 1, 0), repetition(3), [0], 1)
            elif a <= 3*b:
                # The two complementary imbalances cannot both be zeros.
                vals = [test((A, B, C), ((1-(B+s*C)/A)/2, 1, (1+s)//2),
                             repetition(3), [0], None) for s in (1, -1)]
                assert any(v > 0 for v in vals)
                count += 1
            else:
                r = (1-C/(A+B))/2
                test((A, B, C), (r, r, 1), repetition(3), [0, 1], -1)
            count += 1
    print(f"Three unequal circle tests: {count} derivative comparisons")


def triangular_threshold():
    count = 0
    for base in (F(1, 2), F(1), F(3, 2), F(5, 3), F(2), F(4), F(6)):
        for ratio in (3, 3+F(1, 10**25), F(301, 100), 4, 6, 8):
            a = [base*ratio, base]
            half = F(1, 2)
            test(a, [half, half], repetition(2), range(2), int(ratio > 3), pair=(0, 1))
            # The same angle on an even code has a strict excess even at ratio 3.
            code = [word for word in product(range(2), repeat=4) if not sum(word) % 2]
            test(a+[base]*2, [half, half, 0, 0], code, [0, 1], 1, pair=(0, 1))
            count += 2
    print(f"Two-coordinate ratio at and beyond three: {count} comparisons")


def other_rows():
    count = 0
    for scale in (F(1, 2), F(2), F(6)):
        for n in range(4, 8):
            for k in range(2, 7):
                a = [scale*k] + [scale]*(n-1)
                mid = [F(1, 2)]*n
                test(a, mid, repetition(n), range(n), 1, pair=(0, n-1))
                code = [word for word in product(range(2), repeat=n) if not sum(word) % 2]
                test(a, mid[:2]+[0]*(n-2), code, [0, 1], 1, pair=(0, 1))
                a[1] = scale*k
                test(a, mid, repetition(n), range(n), 1, pair=(1, 2))
                test(a, [mid[0], 0, mid[2]]+[0]*(n-3), code, [0, 2], 1, pair=(0, 2))
                count += 4
            # Parity identity with three equal largest coordinates.
            angle = [F(1, 3)]*3 + [0]*(n-3)
            test([scale]*n, angle, odd(n), range(3), 0 if n == 4 else -1)
            test([2*scale]*3+[scale]*(n-3), angle, odd(n), range(3), -1)
            count += 2
        # A triangle joined to two further coordinates via an even relation.
        code = [word[:1]+word for word in product(range(2), repeat=3)
                if not sum(word) % 2]
        test([3*scale, scale, scale, scale], [F(1, 3), 1, F(1, 2), 0],
             code, [2], -1)
        # Two four-circuits meeting once. Complement the first bit.
        common = [w for w in product(range(2), repeat=7)
                  if sum(w[:4]) % 2 and not sum(w[3:]) % 2]
        test([scale]*7, [F(1, 3)]*3+[0]*4, common, range(3), 1)
        count += 2
    print(f"Equatorial, triple and coupled-block tests: {count} comparisons")


if __name__ == "__main__":
    ctx.prec = 384
    compact()
    triples()
    triangular_threshold()
    other_rows()
