"""Equator test with arbitrary radii. Requires python-flint 0.9.0.

Subdivide in normalized time s=m*u, where u=t/R^2.
The only spectral data used are densities at cos(r)=0.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from flint import arb, ctx

ctx.prec = 288
PI = arb.pi()
ZERO = arb(0)
ONE = arb(1)


def insist(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def ball(r):
    return arb(r.numerator)/r.denominator


@lru_cache(None)
def coefficients(dim):
    # d_j P_j(0) with j even, via the Gegenbauer generating function.
    c = F(1)
    row = []
    for k in range(80):
        a = c * F(4*k+dim-1, dim-1)
        row.append(ball(a))
        c *= -F(2*k+dim-1, 2*k+2)
    return row


def equator(dim, q):
    # Evaluate only the even degrees. Omitted tail bounded using
    # |P_j|<=1 and successive dimension ratio <=3 from j>=2*dim.
    n = 160
    step, factor = q**(2*(dim+1)), q**8
    power, density = ONE, ZERO
    for a in coefficients(dim):
        density += a*power
        power *= step
        step *= factor
    insist(n >= 2*dim and 3*q**(2*n+dim) < ONE/2, "ratio")
    error = 2*comb(n+dim,dim)*power
    density += arb(0, error.abs_upper())
    insist(density > 0, "positivity", dim, q)
    return density


@lru_cache(None)
def data(m, s):
    u = ball(s)/m
    q = (-u).exp()
    f = [equator(d, q) for d in range(m,m+9,2)]
    w = [(m+2*i+1)*q**(m+2*i)*f[i+1]/f[i] for i in range(4)]
    return u, *w


def lower(m, lo, hi):
    # Lower bounds on -u P'/P and -u Q'/Q over [lo,hi] in s.
    a, p, q, r, v = data(m, lo)
    b, P, Q, R, V = data(m, hi)
    alpha = a*(m+Q*(P-r))
    beta = a*(m+2+R*(Q-v))
    # These estimates are used only when both differences are positive.
    if not (P > r and Q > v and alpha > 1 and beta > 1):
        return None
    return alpha, beta, (a, p, q), (b, P, Q)


def panel(m, start, end, check):
    todo = [(start,end,0)]
    count = depth = 0
    while todo:
        lo, hi, level = todo.pop()
        z = lower(m, lo, hi)
        if z is not None and check(hi, *z):
            count += 1
            depth = max(level, depth)
            continue
        insist(level < 36, m, lo, hi, z)
        mid = (lo+hi)/2
        todo.extend(((lo,mid,level+1), (mid,hi,level+1)))
    return count, depth


def scalar_checks():
    # Constants in the analytic estimates, including the narrow margins
    # at s=9/4 and k=3.
    x = (-10*PI**2/2).exp()
    insist(PI/4-PI*x/(1-x)**2 > arb(78)/100, "circle")
    insist(arb(78)/100-2/(5*PI) > 2/PI, "s<=1/5")
    insist(arb(7)/3*(arb(78)/100-2/(3*PI)) > 2/PI, "m>=6")
    for s in (ONE/2, arb(3)/2):
        insist(arb(7)/2*s*(-4*s/3).exp() > 2/PI, "middle")
    for v in (arb(3)/2, arb(3)):
        insist(9*(v-1)*(-v).exp() > 2/PI, "last early range")
    insist(1-arb(36)/5*(-arb(4)).exp() > (arb(93)/100)**2, "small dimensions")
    for m in range(2,6):
        for k in (2,3):
            bound = (arb(93)/100*(m+3)/(k*(m+1)) *
                     (2*(1-arb(m+2)/(m*k))).exp())
            insist(bound > (arb(77)/100 if k == 2 else ONE), "large k", m,k)
    insist(1-arb(7)/3*(-arb(9)/4).exp() > arb(3)/4, "large dimensions")
    insist(arb(3)/4*9/14*(arb(3)/4).exp() > 1, "k>=2")
    insist(2/PI*(1-2*(-arb(9)/4).exp()) > ONE/2, "h<=1/2")
    insist(arb(77)/100*(1-3*(-arb(16)/5).exp()) > 2*ONE/3, "h<=2/3")
    insist(arb(3)/2*(1-2*(-arb(2)).exp()) > arb(39)/64*(ONE/2).exp(),
           "large w")
    insist(arb(3)/2*(arb(8)/3*(1-(-arb(3)/2).exp())-1) > ONE.exp()/2,
           "small w")
    print("Scalar checks passed")


def verify(m):
    tenth = F(1,10)
    # For s_x<1/10 and s_y>=4/5 we have N(x)>L(y).
    a, _, q, _, _ = data(m, tenth)
    b, p, _, _, _ = data(m, F(4,5))
    insist(a*q > b*p, m, "separation")

    def early(hi, alpha, beta, left, right):
        return (beta-1)*right[2] > 2/PI
    small = panel(m, F(1,5), F(4,5), early)

    # Partition s_x. N is decreasing and 1/P is increasing.
    bins = []
    lo = tenth
    while lo < 2:
        hi = min(lo*F(11,10), F(2))
        x, _, q, _, _ = data(m, hi)
        bins.append((lo, x*q, ONE/data(m,lo)[1]))
        lo = hi

    def slope(hi, alpha, beta, left, right):
        # Lower bound on dE/dk at a fixed x and y=k*x.
        a, p, _ = left
        _, P, Q = right
        u = alpha/(a*p)
        v = (beta-1)*Q
        for start, n, invp in bins:
            if start > hi:
                break
            if not n*u+v*invp > 1:
                return False
        return True
    middle = panel(m, tenth, F(2), slope)
    print("m", m, "small", small, "middle", middle, "x bins", len(bins), flush=True)
    data.cache_clear()
    return small[0], middle[0]


if __name__ == "__main__":
    scalar_checks()
    totals = [verify(m) for m in range(2,6)]
    print("Accepted counts", [sum(col) for col in zip(*totals)])
