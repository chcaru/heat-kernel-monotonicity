"""Standard-library audit of the antipodal code estimates in isolated.tex.

Compute integer bounds, in units of 2^-352. Use the angular Fourier
expansion of the zonal functions, direct cosine derivatives at the
equator, and subdivision in reciprocal time. No tables are imported.
"""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial

BITS = 352
S = 1 << BITS
N = 112
ONE = (S, S)
ZERO = (0, 0)


def demand(test, *why):
    if not test:
        raise ArithmeticError(why)


def scalar(x):
    a = x.numerator*S
    b = x.denominator
    return a//b, -((-a)//b)


def mul(x, y):
    a, b = x
    c, d = y
    terms = a*c, a*d, b*c, b*d
    return min(terms) >> BITS, -((-max(terms)) >> BITS)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, n):
    return (x[0]*n, x[1]*n) if n >= 0 else (x[1]*n, x[0]*n)


def divide(x, n):
    return x[0]//n, -((-x[1])//n)


def pi():
    def arctan(n):
        a = sum((F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(90)), F(0))
        return scalar(a)[0], scalar(a+F(1, 181*n**181))[1]
    return plus(times(arctan(5), 16), times(arctan(239), -4))


@cache
def cosines(v):
    # Angle r=pi*(1-v)/2. Start with sin(pi*v/2) using alternating bounds.
    demand(0 < v <= F(2, 5))
    t = mul(pi(), scalar(v/2))
    demand(t[1] < S and factorial(101) > S)
    c = term = t
    h = mul(t, t)
    for j in range(2, 101, 2):
        term = divide(times(mul(term, h), -1), j*(j+1))
        c = plus(c, term)
    seq = [ONE, (c[0]-1, c[1]+1)]
    while len(seq) < N:
        seq.append(plus(times(mul(seq[1], seq[-1]), 2), times(seq[-2], -1)))
    return seq


@cache
def fourier(m):
    if m == 1:
        return [[scalar(1)]]+[[scalar(2)] for _ in range(1, N)]
    a = [F(1)]
    for j in range(1, N):
        a.append(a[-1]*F(m+2*j-3, 2*j))
    def term(j, k):
        return (1 if j == 2*k else 2)*F(2*j+m-1, m-1)*a[k]*a[j-k]
    rows = []
    for j in range(N):
        coeff = [term(j, k) for k in range(j//2+1)]
        demand(sum(coeff) == comb(m+j, m)-comb(m+j-2, m))
        rows.append(list(map(scalar, coeff)))
    return rows


@cache
def wave(m, v):
    # For v=0 use cosine derivatives on the odd terms and values on the even.
    table = cosines(v) if v else None
    row = []
    for j, terms in enumerate(fourier(m)):
        total = ZERO
        for k, t in enumerate(terms):
            freq = j-2*k
            if v:
                total = plus(total, mul(t, table[freq]))
            else:
                total = plus(total, times(t, (-1)**(freq//2)*(freq if freq % 2 else 1)))
        row.append(total)
    return row


def exp_minus(t):
    # Taylor at t/4 <= 1 followed by two squarings.
    demand(0 < t <= 4 and factorial(101) > S)
    a, b = t.numerator, 4*t.denominator
    lo = hi = S
    for k in range(100, 0, -1):
        lo, hi = S+(-a*hi)//(k*b), S-a*lo//(k*b)
    u = (lo-1, hi)
    z = mul(u, u)
    return mul(z, z)


@cache
def tails(m):
    # t >= 1/24 implies exp(-t) <= 24/25. Allow one angular derivative.
    e = N*(N+m-1)
    demand(1 <= m <= 49 and N >= 2*m)
    demand(6*(N+1)*24**(2*N+m) < N*25**(2*N+m))
    demand(S*2*N*comb(N+m, m)*24**e < 25**e)
    return -1, 1


def ratios(m, t, coords):
    demand(t >= F(1, 24))
    q = exp_minus(t)
    q2 = mul(q, q)
    delta = ONE
    for _ in range(m):
        delta = mul(delta, q)
    w = ONE
    weights = []
    for j in range(N):
        weights.append(w)
        w, delta = mul(w, delta), mul(delta, q2)

    def value(v):
        z = [tails(m), tails(m)]
        for j, (h, p) in enumerate(zip(wave(m, v), weights)):
            z[j % 2] = plus(z[j % 2], mul(h, p))
        (a, b), (c, d) = z
        demand(a > 0 and c > 0 and (not v or d < a))
        return c*S//b, -((-d*S)//a)

    return [value(v) for v in coords]


def circle():
    def row(t):
        return [ratios(j, t, (0,))[0] for j in range(1, 5)]
    left = row(F(2, 5))
    n = 113
    for i in range(1, n+1):
        right = row(F(2, 5)+F(i, 5*n))
        p, q = left[1][1], left[3][1]
        a, r, b = [z[0] for z in right[:3]]
        h = exp_minus(F(2*r, S))[1]
        demand((S+h)*(p*(p+q)-a*b) < (S-h)*a*r)
        left = right
    print("Equator by cosine differentiation:", n, "intervals")


def signs(v, lo, hi):
    if hi[0][1][0]*S <= lo[0][0][1]**2:
        return False
    for i in range(1, len(v)):
        B = lo[i][0][1]
        U = hi[i][1][0]
        if U*(S**4+B**4) > 2*S**2*B**3:
            continue
        c = cosines(v[i-1])[1][1]
        d = cosines(v[i])[1][0]
        t = hi[i-1][0][0]
        a = v[i-1]
        if (a.denominator*c*(B-U)*(S*S+t*t)
                >= 2*a.numerator*d*t*(S*S-B*U)):
            return False
    return True


def proof(m):
    n = 7 if m == 2 else 2
    v = tuple(F(1, 3)+F(i, 15*n) for i in range(n+1))

    def sample(s):
        return list(zip(ratios(m, s/m, v), ratios(m+2, s/m, v)))

    a = max(F(1, 2), F(m, 24))
    if a > F(1, 2):
        # e^{-2(m+1)e^{-a}} < 1/160 via the first ten terms of e^x.
        lower = 2*(m+1)*F(exp_minus(a)[0], S)
        demand(sum(lower**j/factorial(j) for j in range(10)) > 160)
    b = F(5)
    stack = [(a, b, sample(a), sample(b), 0)]
    num = depth = 0
    while stack:
        a, b, lo, hi, k = stack.pop()
        if signs(v, lo, hi):
            num += 1
            depth = max(depth, k)
            continue
        demand(k < 22, m, a, b)
        mid = 2*a*b/(a+b)
        z = sample(mid)
        stack.extend(((a, mid, lo, z, k+1), (mid, b, z, hi, k+1)))
    return num, depth


if __name__ == "__main__":
    circle()
    counts, depths = zip(*(proof(m) for m in range(2, 48)))
    print("Integer Fourier checks by dimension:", *counts)
    print("Verified", sum(counts), "reciprocal intervals, maximum depth", max(depths))
