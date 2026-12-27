"""Independent time-axis audit for Sections 5-7 of isolated.tex.

Python 3.10+, standard library only. No primary verification code or
bracket data. Use outward integer arithmetic and reciprocal-time splits
at early times. At late times multiply the complete truncated products
in Q(sqrt(2)) before testing the resulting polynomials in exp(-2t).
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm


def check(cond, *data):
    if not cond:
        raise ArithmeticError(data)


def exp_minus(t, p):
    """Bounds for 2^p exp(-t), via alternating terms at t/16."""
    check(0 <= t <= 16)
    n, d = t.numerator, 16*t.denominator
    lo = hi = low_term = high_term = 1 << p
    for k in range(1, p+2):
        low_term = low_term*n//(d*k)
        high_term = -((-high_term*n)//(d*k))
        if k % 2:
            lo -= high_term
            hi -= low_term
        else:
            lo += low_term
            hi += high_term
        if high_term <= 1:
            lo, hi = lo-1, hi+1
            break
    else:
        raise ArithmeticError("exponential series")
    for _ in range(4):
        check(lo > 0)
        lo, hi = lo*lo >> p, -(-hi*hi >> p)
    return lo, hi


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def pm(a, b, tail):
    return ((a[0]+b[0]-tail, a[1]+b[1]+tail),
            (a[0]-b[1]-tail, a[1]-b[0]+tail))


def scale(a, num, den):
    lo, hi = a if num >= 0 else a[::-1]
    return (lo*num)//den, -((-hi*num)//den)


def against_positive(a, b, p):
    """Interval product when b >= 0, in units of 2^-p."""
    return (a[0]*b[a[0] < 0] >> p, -(-a[1]*b[a[1] >= 0] >> p))


COEFFICIENTS = defaultdict(list)


def coefficient(m, r, j):
    """Compute d_j P_j(1/sqrt(r)), omitting a factor sqrt(r) at odd j.

    Multiply the coefficient of h^j in (1-2h/sqrt(r)+h^2)^(-(m-1)/2)
    by j! sqrt(r)^j to get an integer with a two-term recurrence.
    """
    entries = COEFFICIENTS[m, r]
    while len(entries) <= j:
        k = len(entries)
        if k == 0:
            value = 1
        elif k == 1:
            value = m-1
        else:
            value = ((2*k+m-3)*entries[-1][0] -
                     r*(k-1)*(k+m-3)*entries[-2][0])
        c = F((2*k+m-1)*value, (m-1)*factorial(k)*r**((k+1)//2))
        entries.append((value, c))
    return entries[j][1]


@lru_cache(maxsize=None)
def weights(m, j):
    # Use B_j = binom(j+m,m)*exp(-j(j+m-1)t) as the evolving weight.
    top = comb(j+m, m)
    a = F(top-comb(j+m-2, m), top)
    b = coefficient(m, 2, j)/top
    return (a.numerator, a.denominator), (b.numerator, b.denominator)


def samples(m, t, q2, p):
    """Both poles and both quarter angles, scaled by 2^p."""
    unit = 1 << p
    b = (unit, unit)
    step = exp_minus(t*m, p)
    at_one = [(0, 0), (0, 0)]
    at_c = [(0, 0), (0, 0)]
    for j in range(4096):
        # The upper bound for B_(j+1)/B_j decreases. Bound the whole
        # tail at j by 2 B_j using |P_j| <= 1 and d_j <= binom(j+m,m).
        if b[1] < 128 and 2*step[1]*(j+m+1) < unit*(j+1):
            break
        a, c = weights(m, j)
        h = j % 2
        at_one[h] = add(at_one[h], scale(b, *a))
        at_c[h] = add(at_c[h], scale(b, *c))
        b = (b[0]*step[0]*(j+m+1)//(j+1) >> p,
             -(-b[1]*step[1]*(j+m+1)//(j+1) >> p))
        step = against_positive(step, q2, p)
    else:
        raise ArithmeticError(("cutoff", m, t))
    root = isqrt(2*unit*unit)
    odd = against_positive(at_c[1], (root, root+1), p)
    return (*pm(*at_one, 2*b[1]), *pm(at_c[0], odd, 2*b[1]))


def endpoint(m, t):
    p = 96 + (4*t.denominator)//t.numerator + m
    for _ in range(4):
        q2 = exp_minus(2*t, p)
        top, bot, a, b = samples(m, t, q2, p)
        _, _, c, d = samples(m+2, t, q2, p)
        if all(lo > 0 and (hi-lo) << 64 < lo for lo, hi in (top, bot, a, b, c, d)):
            # Upper bound for exp(H) and lower for exp(z_m + z_(m+2)).
            return (top[1], bot[0]), (a[0]*c[0], b[1]*d[1])
        p *= 2
    raise ArithmeticError(("precision", m, t))


def early(m):
    if m < 25:
        k, factor = (512, F(13, 10)) if m == 2 else (256, F(5, 4))
        # Squared early estimate using exp(0.04) < 25/24.
        check(factor**2*k*F(k, m)**(m-2) > 3**(4*(m//2)+2)*F(25, 24), m)
        a, b = F(1, k), F(2, 5)
    else:
        a, b = F(1, m), F(10, m)
    stack = [(a, b, endpoint(m, a), endpoint(m, b), 0)]
    count = depth = 0
    while stack:
        a, b, u, v, level = stack.pop()
        if u[0][0]*v[1][1] < u[0][1]*v[1][0]:
            count += 1
            depth = max(depth, level)
            continue
        check(level < 48, m, a, b)
        t = 2*a*b/(a+b)
        w = endpoint(m, t)
        stack.extend([(a, t, u, w, level+1), (t, b, w, v, level+1)])
    COEFFICIENTS.clear()
    weights.cache_clear()
    return count, depth


DEG = 22
BITS = 144
S = 1 << BITS
R = F(17, 25)


def tails():
    # For an omitted product, assign the entire q^(-m-2) loss and
    # the derivative cost q^(-2) to one omitted factor. Bound the
    # exponent multiplier by the product of (1 + exponent_i).
    def bound(j):
        return 27**j*(j+26)**2*R**(j*j-5)
    check(bound(DEG+1)*2 < bound(DEG))
    total = sum(bound(j)*R**5 for j in range(DEG)) + 2*bound(DEG)
    check(8*total**3*bound(DEG) < F(1, 10**24))


def log_upper(x):
    """Reduce to 1 <= x <= 2. Bound the odd series by a geometric tail."""
    def small(v):
        z = (v-1)/(v+1)
        check(0 <= z <= F(1, 3))
        return 2*(sum(z**k/k for k in range(1, 26, 2)) + z**27/(27*(1-z*z)))
    x = F(x)
    check(x >= 1)
    n = 0
    while x > 2:
        x /= 2
        n += 1
    return small(x)+n*small(F(2))


def uniform():
    """Seven middle ranges and the scalar bounds in the dimension estimates."""
    def down(t):
        return F(exp_minus(F(t), BITS)[0], S)

    def up(t):
        return F(exp_minus(F(t), BITS)[1], S)

    root = F(1414213, 10**6)
    hi = root + F(1, 10**6)
    check(root**2 < 2 < hi**2)
    # A standard upper bound for pi suffices. The loss increases in all
    # three inputs, so round r, R, U and sqrt(2) upwards on each interval.
    pi = F(22, 7)
    ends = [F(v, 4) for v in (12, 13, 14, 16, 20, 24, 32, 64)]
    for a, b in zip(ends, ends[1:]):
        v = 257*up(a)
        r = (1/down(a/64)-1)*v/(2*(1-v/128))
        ratio = (1/down(b/64)-1)/2
        u = pi*pi/(4*b*b*down(b))
        z = hi*r
        check(0 < z < 1 and u > 1)
        loss = r*log_upper(1+(u-1)/(2*r))
        cost = ratio*log_upper((1+z)/(1-z))/r
        check(2*root-2-loss-cost > F(1, 50), a, b)
    for num in (25*F(38, 100)**2, F(26**2, 25)*F(4, 5)**2*down(F(8, 5))):
        check(num > (pi**2/4+F(1, 2))*log_upper(3))
    check(256*9*down(6) > (pi**2/4+F(3, 2))*log_upper(3))
    eta = F(14, 1000)
    check(max(258*up(10), 259*up(16)) < eta)
    x, y = F(435, 1000), F(416, 1000)
    check(hi-1+44*eta**2 < x and 200*25*28**2*x**25 < F(1, 100))
    check(hi-1+44*28**2*x**25 < y and 120*28**2*y**25 < F(1, 27*28))
    check(50*(28*R**24)**2 < F(1, 2))
    print("Seven uniform intervals and scalar estimates passed")


def polynomial(m, L):
    """Form T_2 or T_3/q². The odd part selects the signed difference."""
    r = 2 if L == 2 else 4
    # Keys are exponent of q, parity of total degree, exponent of sqrt(2).
    terms = {(0, 0, 0): 1}
    den = m+1
    for pos, dim in enumerate([m]*L+[m+2]):
        if pos == 0:
            c = [F((-1)**j*(comb(j+dim, dim)-comb(j+dim-2, dim))) for j in range(DEG)]
        else:
            c = [coefficient(dim, r, j)*(2 if r == 4 and j % 2 else 1) for j in range(DEG)]
        common = lcm(*(z.denominator for z in c))
        den *= common
        nxt = defaultdict(int)
        for j, z in enumerate(c):
            mult = z.numerator*(common//z.denominator)
            e = j*(j+dim-1)
            bit = j % 2 if pos and r == 2 else 0
            for (k, parity, b), v in terms.items():
                nxt[k+e, (parity+j) % 2, b ^ bit] += v*mult*(1+(b & bit))
        terms = nxt
    root = isqrt(2*S*S)
    poly = defaultdict(lambda: (0, 0))
    for (k, parity, b), v in terms.items():
        if parity == 0 or v == 0:
            continue
        power = k-m-(2 if L == 3 else 0)
        check(power >= 0 and power % 2 == 0, m, L, k)
        term = scale((root, root+1) if b else (S, S), v, den)
        poly[power//2] = add(poly[power//2], term)
    return [poly[i] for i in range(max(poly)+1)]


def evaluate(poly, y):
    value = (0, 0)
    for c in reversed(poly):
        value = add(c, against_positive(value, y, BITS))
    e = S//10**24 + 1
    return add(value, (-e, e))


def late(m, L):
    poly = polynomial(m, L)
    deriv = [scale(c, i, 1) for i, c in enumerate(poly) if i]
    # 0 <= y <= R². Round the polynomial domain outwards, with the
    # tail estimate used only on its intersection with [0,R²].
    stack = [(0, -((-S*R.numerator**2)//R.denominator**2), 0)]
    count = depth = 0
    while stack:
        a, b, level = stack.pop()
        u, v = evaluate(poly, (a, b))
        if u > 0 or (L == 2 and (v < 0 or evaluate(deriv, (a, b))[0] > 0)):
            count += 1
            depth = max(depth, level)
            continue
        check(level < 48, m, L, level)
        h = (a+b)//2
        stack.extend([(a, h, level+1), (h, b, level+1)])
    if L == 2:
        # Recover the consecutive 10^-12 bracket without using a table.
        def sign(tick):
            y = exp_minus(F(2*tick, 10**12), BITS)
            u, v = evaluate(poly, y)
            check(u > 0 or v < 0, m, tick)
            return u > 0
        lo, hi = 4*10**11, 6*10**11
        check(sign(lo) and not sign(hi), m)
        while hi-lo > 1:
            h = (lo+hi)//2
            if sign(h):
                lo = h
            else:
                hi = h
        print(f"dimension {m:2d} lower tick {lo}, upper tick {hi}")
    return count, depth


def main():
    tails()
    uniform()
    check(exp_minus(F(2, 5), BITS)[1]*25 < 17*S)
    for L in (2, 3):
        tests = [late(m, L) for m in range(2, 25)]
        print(f"Late L={L}", sum(n for n, _ in tests), "intervals, depth", max(k for _, k in tests))
    total = depth = 0
    for m in range(2, 256):
        count, level = early(m)
        total += count
        depth = max(depth, level)
        if m in (2, 24, 64, 128, 192, 255):
            print("Early through dimension", m, total, "intervals, depth", depth, flush=True)


if __name__ == "__main__":
    main()
