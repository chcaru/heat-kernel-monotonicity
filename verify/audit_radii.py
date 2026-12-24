"""Separate standard-library verification of Section 11 of isolated.tex.

Use direct temporal and cosine derivatives at the equator. Bounds
use integers in units 2^-320 and reciprocal-time subdivision. No code
or precomputed coefficients are imported from the main verification.
"""
from fractions import Fraction as Rat
from functools import lru_cache
from math import comb, factorial


BITS = 320
S = 1 << BITS
DEG = 128


def require(value, *data):
    if not value:
        raise ArithmeticError(data)


def scaled(a, b):
    return a*S//b, -((-a*S)//b)


def product(p, q):
    # Used only for nonnegative powers.
    return (p[0]*q[0]) >> BITS, -((-p[1]*q[1]) >> BITS)


def quotient(a, b):
    require(b[0] > 0)
    return (a[0]*S//(b[1] if a[0] >= 0 else b[0]),
            -((-a[1]*S)//(b[0] if a[1] >= 0 else b[1])))


def exponential(u):
    # Evaluate the degree-96 Taylor polynomial at -u by Horner.
    a, b = u.numerator, u.denominator
    require(0 < a <= b and factorial(97) > S)
    lo, hi = S, S
    for j in range(96, 0, -1):
        lo, hi = S+(-a*hi)//(j*b), S-(a*lo)//(j*b)
    return lo-1, hi


@lru_cache(None)
def coefficients(l):
    # P_{j+1}(0)=-j P_{j-1}(0)/(j+l-1), P'_j(0)=j P_{j-1}(0).
    p = Rat(1)
    values = []
    for j in range(DEG):
        d = comb(j+l,l)-comb(j+l-2,l)
        c = d*p*(j if j%2 else 1)
        values.append((c.numerator, c.denominator, j*(j+l-1)))
        if j%2:
            p *= Rat(-j,j+l-1)
    # q <= 50/51 since u >= 1/50. First omitted degree is DEG.
    # Both derivatives cost at most j^4 altogether, since j is
    # either zero or large here and l<=7. Majorant ratio <1/2.
    n = DEG
    e = n*(n+l-1)
    require(3*(n+1)**4*50**(2*n+l) < n**4*51**(2*n+l))
    require(S*2*comb(n+l,l)*n**4*50**e < 51**e)
    return values


def traces(l, q):
    # Pair f and f_z with their time derivatives.
    row = [[-1,1,-1,1], [-1,1,-1,1]]
    step = S,S
    for _ in range(l):
        step = product(step,q)
    base, q2 = (S,S), product(q,q)
    for j,(num,den,lam) in enumerate(coefficients(l)):
        a,b = base if num >= 0 else base[::-1]
        p = num*a//den
        r = -((-num*b)//den)
        u = row[j%2]
        u[0] += p
        u[1] += r
        u[2] -= lam*r
        u[3] -= lam*p
        base = product(base,step)
        step = product(step,q2)
    f,g = row
    require(f[0]>0 and g[0]>0, "lost density", l)
    return (quotient(g,f), quotient(f[2:],f), quotient(g[2:],g))


@lru_cache(None)
def sample(m,s):
    u = s/m
    require(Rat(1,50) <= u <= 1)
    q = exponential(u)
    return u,traces(m,q),traces(m+2,q)


def panel(m, start, end, check):
    todo = [(start,end,0)]
    count = depth = 0
    while todo:
        a,b,k = todo.pop()
        lo,p,q = sample(m,a)
        _,P,Q = sample(m,b)
        # f_t/f and (f_z)_t/f_z are both decreasing by the
        # dimension shift and monotonicity of the individual slopes.
        def rate(u, v):
            return lo.numerator*(v[1][0]-u[2][1])//lo.denominator
        alpha = rate(p,P)
        gamma = rate(q,Q)
        if gamma>S and alpha>S and check(lo,b,p[0][1],Q[0][0],alpha,gamma):
            count += 1
            depth = max(k,depth)
            continue
        require(k < 25, m,a,b,k)
        mid = 2*a*b/(a+b)
        todo.extend(((a,mid,k+1), (mid,b,k+1)))
    return count,depth


def verify(m):
    a,b = Rat(1,10), Rat(4,5)
    u,_,q = sample(m,a)
    v,p,_ = sample(m,b)
    require(u*q[0][0] > v*p[0][1], "separation")
    def early(_,end,ph,ql,alpha,gamma):
        # 637/1000 > 2/pi.
        return 1000*(gamma-S)*ql > 637*S*S
    small = panel(m,Rat(1,5),b,early)
    bins = []
    left = a
    while left < 2:
        right = min(2*Rat(1), left*Rat(21,20))
        _,p,_ = sample(m,left)
        u,_,q = sample(m,right)
        bins.append((left, (u.numerator*q[0][0])//u.denominator, p[0][1]))
        left = right

    def triangle(lo,end,ph,ql,alpha,gamma):
        # Use integer cross products for the sum of the two
        # quotients in (21). L(y) <= lo*ph/S.
        num = alpha*lo.denominator
        den = lo.numerator*ph
        for x,n,px in bins:
            if x > end:
                break
            if num*n*px+(gamma-S)*ql*den <= S*den*px:
                return False
        return True
    middle = panel(m,a,Rat(2),triangle)
    print(m, small, middle, len(bins), flush=True)
    sample.cache_clear()
    return small[0],middle[0]


if __name__ == "__main__":
    counts = [verify(m) for m in range(2,6)]
    print("Accepted counts", [sum(c) for c in zip(*counts)])
