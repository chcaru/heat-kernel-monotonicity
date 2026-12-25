"""Spectral checks of the pole coefficients in price-short.tex.

Compute the degree-two and degree-four Taylor coefficients at the identity
from the SU(n) character expansion for the metric -tr(XY). The tail estimate
includes every omitted representation. Requires python-flint.
"""
from itertools import combinations_with_replacement
from math import prod

from flint import arb, ctx

ctx.prec = 384
ZERO = arb(0)
ONE = arb(1)


def spectrum(n, t):
    """Four spectral sums with multipliers 1, p2, p2^2 and p4.

    For width L, the number of partitions is <= (L+1)^(n-2), and each
    dimension is <= (L+1)^(n(n-1)/2). The centered square norm of the
    partition is >= L^2/2. The sum of pairwise differences is >= (n-1)L.
    Every centered shifted coordinate is bounded in absolute value by L+n.
    """
    for L in range(2, 300):
        a = n*n - 2
        term = n*n*(L+n)**4 * (L+1)**a * (-t*(arb(L*L)/2 + (n-1)*L)).exp()
        ratio = ((arb(L+n+1)/(L+n))**4 * (arb(L+2)/(L+1))**a
                 * (-t*(L+n-ONE/2)).exp())
        if ratio < 1 and term/(1-ratio) < arb("1e-35"):
            break
    else:
        raise ArithmeticError("spectral cutoff")
    tail = term/(1-ratio)

    # Pool the dimensions and the fourth-power numerator at equal cost.
    rho2 = [n-1-2*i for i in range(n)]
    ij = [(i, j) for i in range(n) for j in range(i+1, n)]
    weyl = prod(j-i for i, j in ij)
    groups = {}
    total = 0
    for seg in combinations_with_replacement(range(L), n-1):
        p = seg[::-1] + (0,)
        s = sum(p)
        cost = n*sum(u*(u+r) for u, r in zip(p, rho2)) - s*s
        dim, rem = divmod(prod(p[i]-p[j]+j-i for i, j in ij), weyl)
        assert rem == 0
        fourth = sum((n*(2*u+r)-2*s)**4 for u, r in zip(p, rho2))
        row = groups.setdefault(cost, [0, 0])
        row[0] += dim**2
        row[1] += dim**2 * fourth
        total += 1
    vals = [ZERO]*4
    base2 = arb(sum(r*r for r in rho2))/4
    base4 = arb(sum(r**4 for r in rho2))/16
    for cost, (a, b) in groups.items():
        v = arb(cost)/n
        w = (-t*v).exp()
        s2 = v+base2
        for j, value in enumerate((a, a*s2, a*s2*s2, arb(b)/(2*n)**4)):
            vals[j] += w*value
    v0, v2, v22, v4 = (v+arb(0, tail) for v in vals)
    return ((v2/v0, v22/v0, v4/v0), (base2, base2**2, base4),
            total, tail)


def schur4(p22, p4):
    # Schur functions for (4), (31), (22), (211), (1111) at p1=0.
    return [p22/8+p4/4, -p22/8-p4/4, p22/4,
            -p22/8+p4/4, p22/8-p4/4]


def log_terms(n, data, u):
    """Log of the averaged normalized alternant.

    Cauchy--Binet on det exp(i z u_i l_j), after removing both
    Vandermondes, gives for partition b the term
      (i z)^|b| s_b(u) s_b(l) / prod_{(i,j) in b}(n+j-i).
    The normalized character divides by the alternant at l=rho.
    Only degrees 2 and 4 matter since the linear term is zero.
    """
    p2, p22, p4 = data
    assert sum(u) == 0
    v2, v4 = arb(sum(x*x for x in u)), arb(sum(x**4 for x in u))
    a2 = -v2*p2/(2*(n*n-1))
    a4 = ZERO
    shapes = [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
    for shape, su, sl in zip(shapes, schur4(v2*v2, v4), schur4(p22, p4)):
        if len(shape) <= n:
            denom = prod(n+j-i for i, k in enumerate(shape) for j in range(k))
            a4 += su*sl / denom
    return a2, a4 - a2*a2/2


def compare(n, t):
    top, bot, total, tail = spectrum(n, t)
    u = [1, -1] + [0]*(n-2)
    if n == 2:
        v = u.copy()
        target = ONE/120
    elif n == 3:
        v = [1, 1, -2]
        target = ONE/320
    else:
        v = [0, 0, 1, -1] + [0]*(n-4)
        target = ONE/480

    def terms(x):
        a = log_terms(n, top, x)
        b = log_terms(n, bot, x)
        return a[0]-b[0], a[1]-b[1]

    def mixed(x, y):
        plus = terms([a+b for a, b in zip(x, y)])[1]
        minus = terms([a-b for a, b in zip(x, y)])[1]
        return ((plus+minus)/2 - terms(x)[1] - terms(y)[1]) / (
            sum(a*a for a in x)*sum(b*b for b in y))

    b = mixed(u, v)
    other = mixed(u, u)
    # Ric = n/2 g, hence lambda = 1/(2t) - n/12 up to winding terms.
    lam = -terms(u)[0]
    dh = abs(lam-(1/(2*t)-arb(n)/12))
    db = abs(b-target)
    assert b > 0 and other > 0
    if n >= 3:
        assert other > b
    print(f"SU({n}) t={t.str(5)} {total} terms tail < {float(tail.upper()):.2g}",
          f"mixed {b.str(14)} diagonal {other.str(11)}",
          f"absolute errors {float(db.upper()):.3g}, {float(dh.upper()):.3g}",
          flush=True)
    return total, db, dh


def main():
    count = 0
    for n in range(2, 7):
        for t in [ONE/2, ONE/4]:
            total, db, dh = compare(n, t)
            count += total
            if t < ONE/3:
                assert db < arb("1e-14") and dh < arb("1e-14")
    print("Total representations:", count)


if __name__ == "__main__":
    main()
