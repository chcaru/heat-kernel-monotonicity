"""Exact sign cover for the simultaneous antipodal quotient in Section 6.

Run from the repository root with Python 3.10+. Standard library only.
All interval endpoints are integers in units 1/Q, or exact Fractions.
The monotonicity used for the cover is analytic, not inferred from samples.
"""
from fractions import Fraction as Rat
from functools import lru_cache
from math import comb, isqrt

U = Rat(3, 4)
LEFT, RIGHT = Rat(72302358, 10**9), Rat(72302359, 10**9)


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, k):
    return (a[0]*k, a[1]*k) if k >= 0 else (a[1]*k, a[0]*k)


def div(a, d):
    require(d > 0, "nonpositive divisor")
    return a[0]//d, -((-a[1])//d)


def mul(a, b, Q):
    if a[0] >= 0 and b[0] >= 0:
        return a[0]*b[0]//Q, -((-a[1]*b[1])//Q)
    v = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(v)//Q, -((-max(v))//Q)


def exp_base(t, Q):
    """Enclose exp(-t) from the alternating series at t/4."""
    t = t/4
    require(0 < t <= 1, "series argument")
    a, b = t.numerator, t.denominator
    term = total = (Q, Q)
    for k in range(1, 1025):
        term = div(scale(term, a), k*b)
        total = add(total, scale(term, (-1)**k))
        if term[1] <= 2:
            total = add(total, (-2, 2))
            for _ in range(2):
                total = mul(total, total, Q)
            require(0 < total[0] <= total[1] < Q, "base")
            return total
    raise ArithmeticError("Taylor cutoff")


def spectral(t, stop, j, N, Q):
    """Yield exp(-s n(n+j-1)) for s in [t, stop] and n=0,...,N-1."""
    q = exp_base(t, Q)
    if stop != t:
        q = exp_base(stop, Q)[0], q[1]
    q2 = mul(q, q, Q)
    step = q2 if j == 2 else mul(q2, q2, Q)
    require(j in (2, 4), "dimension")
    value = (Q, Q)
    for _ in range(N):
        yield value
        value = mul(value, step, Q)
        step = mul(step, q2, Q)


def tail(t, N, Q):
    require(N >= 64 and t*N >= 1, "tail hypothesis")
    # Coefficients bounded by 2(n+1)^4. Ratio of successive
    # majorants below 1/2. Round the first exponential upwards.
    b = (t*N*N).__floor__()
    size = (4*(N+1)**4*Q + (1 << b)-1) >> b
    return -size, size


def sqrt_i(a, Q):
    return isqrt(a[0]*Q), isqrt(a[1]*Q)+1


@lru_cache(None)
def dim4(N, Q):
    """Coefficients (2n+3) C_n^(3/2)(cos(pi/8)) / 3."""
    c = sqrt_i(div(add((2*Q, 2*Q), sqrt_i((2*Q, 2*Q), Q)), 4), Q)
    a, b = (0, 0), (Q, Q)
    out = []
    for n in range(N):
        out.append(div(scale(b, 2*n+3), 3))
        a, b = b, div(add(scale(mul(c, b, Q), 2*n+3), scale(a, -n-2)), n+1)
    return out


def ratio(num, den):
    require(0 < num[0] <= num[1] and 0 < den[0] <= den[1], "sign of density")
    return Rat(num[0], den[1]), Rat(num[1], den[0])


@lru_cache(None)
def endpoints(t):
    if t < Rat(1, 128):
        bits, N = 1000, 512
    elif t < Rat(1, 64):
        bits, N = 580, 288
    elif t < Rat(1, 32):
        bits, N = 340, 160
    elif t < Rat(1, 16):
        bits, N = 230, 100
    else:
        bits, N = 186, 72
    Q = 1 << bits
    ap = am = bp = bm = tail(t, N, Q)
    for n, w in enumerate(spectral(t/U, t/U, 2, N, Q)):
        term = scale(w, 2*n+1)
        ap = add(ap, term)
        am = add(am, scale(term, (-1)**n))
    coeffs = dim4(N, Q)
    for n, w in enumerate(spectral(t, t, 4, N, Q)):
        term = mul(coeffs[n], w, Q)
        bp = add(bp, term)
        bm = add(bm, scale(term, (-1)**n))
    return ratio(am, ap), ratio(bm, bp)


def cover(lo, hi, sign):
    """At every leaf compare a lower bound on one increasing ratio
    at the left endpoint with an upper bound on the other at the right."""
    stack = [(lo, hi, 0)]
    count = depth = 0
    while stack:
        a, b, d = stack.pop()
        left, right = endpoints(a), endpoints(b)
        if (left[0][0] > right[1][1] if sign == 1 else left[1][0] > right[0][1]):
            count += 1
            depth = max(d, depth)
            continue
        require(d < 60, ("unresolved interval", a, b, sign))
        m = (a+b)/2
        stack.extend(((a, m, d+1), (m, b, d+1)))
    print("sign", sign, "intervals", count, "maximum depth", depth)


def equator(t, stop, Q):
    """Value and first two angular derivatives from Legendre values at zero."""
    N = 72
    f = g = h = tail(t, N, Q)
    a, b = (0, 0), (Q, Q)
    for n, w in enumerate(spectral(t, stop, 2, N, Q)):
        base = scale(w, 2*n+1)
        term = mul(base, b, Q)
        f = add(f, term)
        g = add(g, scale(mul(base, a, Q), -n))
        h = add(h, scale(term, -n*(n+1)))
        a, b = b, div(scale(a, -n), n+1)
    return f, g, h


def jets(t, stop, j, Q):
    """Values of the two densities and derivatives in time through order three."""
    N = 96
    a = U if j == 2 else Rat(1)
    # For n>=96 the eigenvalue in t is at most 2(n+1)^2.
    # Use the common majorant 16(n+1)^10 exp(-t n^2) for orders 0-3.
    require(t*N >= 1, "jet tail")
    size = (32*(N+1)**10*Q >> (t*N*N).__floor__())+1
    minus, plus = [(-size, size)]*4, [(-size, size)]*4
    coeffs = dim4(N, Q) if j == 4 else None
    for n, w in enumerate(spectral(t/a, stop/a, j, N, Q)):
        term = scale(w, 2*n+1) if j == 2 else mul(w, coeffs[n], Q)
        for k in range(4):
            plus[k] = add(plus[k], term)
            minus[k] = add(minus[k], scale(term, (-1)**n))
            term = div(scale(term, -n*(n+j-1)*a.denominator), a.numerator)
    return minus, plus


def determinant(t, stop, Q):
    x, y = jets(t, stop, 2, Q)
    a, b = jets(t, stop, 4, Q)
    out = []
    for k in range(4):
        total = (0, 0)
        for i in range(k+1):
            term = add(mul(x[i], b[k-i], Q), scale(mul(y[i], a[k-i], Q), -1))
            total = add(total, scale(term, comb(k, i)))
        out.append(total)
    return out


def central():
    Q = 1 << 186
    x, y, z = equator(LEFT/U, RIGHT/U, Q)
    a, b, c = equator(LEFT, RIGHT, Q)
    F = div(add(add(scale(mul(z, a, Q), 4), mul(y, b, Q)),
                scale(mul(x, c, Q), -3)), 4)
    print("equatorial derivative factor in units 1e-9", div(scale(F, 10**9), Q))
    require(F[1]*10000 < -Q, "equatorial sign")
    for t, sign in ((LEFT, 1), (RIGHT, -1)):
        A, B = endpoints(t)
        require(A[0] > B[1] if sign > 0 else B[0] > A[1], "bracket")
    mid, h = (LEFT+RIGHT)/2, (RIGHT-LEFT)/2
    d = determinant(mid, mid, Q)
    third = determinant(LEFT, RIGHT, Q)[3]
    upper = d[1][1] + h*max(map(abs, d[2])) + h*h*max(map(abs, third))/2
    print("upper bound for D' in units 1e-12", -((-upper * 10**12)//Q))
    require(upper*10**7 < -Q, "simple zero")


if __name__ == "__main__":
    central()
    cover(Rat(1, 256), LEFT, 1)
    cover(RIGHT, Rat(2), -1)
    print("Endpoint evaluations", endpoints.cache_info().currsize)
