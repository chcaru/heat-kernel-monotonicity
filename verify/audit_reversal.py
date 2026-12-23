"""Optional independent numerical enclosure of Section 6, using python-flint 0.9.

The primary sign computation is check_reversal.py, which has no dependencies.
This program uses Arb balls, direct special functions, inverse-time subdivision,
and dimensions four and six for the two equatorial angular derivatives.
The analytic monotonicity and spherical expansion are shared inputs.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from flint import arb, ctx


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def real(t):
    return arb(t.numerator)/t.denominator


@lru_cache(None)
def projections(dim, N, bits, equator):
    # Evaluate the normalized zonal polynomials directly in Arb.
    c = arb(0) if equator else (arb.pi()/8).cos() if dim == 4 else arb(1)
    return [(2*n+dim-1)*c.gegenbauer_c(n, arb(dim-1)/2)/(dim-1)
            for n in range(N)]


def sums(t, dim, N, order=0, equator=False):
    factor = arb(4)/3 if dim == 2 else arb(1)
    q = (-factor*t).exp()
    result = [[arb(0), arb(0)] for _ in range(order+1)]
    for n, c in enumerate(projections(dim, N, ctx.prec, equator)):
        k = n*(n+dim-1)
        v = c*q**k
        for j in range(order+1):
            result[j][0] += v
            result[j][1] += -v if n%2 else v
            if order:
                v *= -factor*k
    # For n>=70 the dimension 2, 4 and 6 projection bounds are <=(n+1)^5.
    # Include powers of the eigenvalue up to three. Subsequent terms in
    # the majorant have ratio < 1/2 for t*N>=1.
    check(N>=70 and t*N>=1 and order<=3, "tail conditions")
    tail = arb(0, 16*(arb(N)+1)**11*(-t*N*N).exp().upper())
    return [(x+tail, y+tail) for x,y in result]


@lru_cache(None)
def ratios(t):
    ctx.prec, N = ((1100, 475) if t < Q(1, 64) else
                   (490, 185) if t < Q(1, 16) else (255, 82))
    (a,b), = sums(real(t), 2, N)
    (c,d), = sums(real(t), 4, N)
    check(min(a,b,c,d)>0, "positive densities")
    return b/a, d/c


def cover(a, b, i):
    todo = [(a,b,0)]
    count = 0
    while todo:
        s,t,depth = todo.pop()
        left, right = ratios(s)[i], ratios(t)[1-i]
        if left > right:
            count += 1
            continue
        check(depth<70, "failed to separate ratios")
        h = 2*s*t/(s+t)
        todo.extend(((s,h,depth+1),(h,t,depth+1)))
    print("Arb cover", a, b, count, "intervals")


def det(t, j):
    f = sums(t, 2, 93, j)
    g = sums(t, 4, 93, j)
    return sum(comb(j,k)*(f[k][1]*g[j-k][0]-f[k][0]*g[j-k][1])
               for k in range(j+1))


def at_equator(t, first):
    s = 4*t/3 if first else t
    # sums() expects the original t on the smaller sphere only for dim 2.
    def pole(d):
        return sums(3*s/4 if d==2 else s, d, 100, equator=True)[0][0]
    return pole(2), -3*(-2*s).exp()*pole(4), 15*(-6*s).exp()*pole(6)


if __name__ == "__main__":
    L, R = Q("0.072302358"), Q("0.072302359")
    ctx.prec = 270
    c, h = real((L+R)/2), real((R-L)/2)
    interval = c + arb(0, h.upper())
    deriv = det(c,1) + arb(0,h.upper())*det(c,2) + arb(0,(h*h/2).upper())*det(interval,3)
    f,fd,fdd = at_equator(interval, True)
    g,gd,gdd = at_equator(interval, False)
    F = fdd*g+fd*gd/4-3*f*gdd/4
    print("Arb D' and F", deriv, F)
    check(deriv < -arb(1)/10**7 and F < -arb(1)/10**4, "central interval")
    cover(Q(1,256), L, 0)
    cover(R, Q(2), 1)
