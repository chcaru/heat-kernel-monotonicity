"""Interval proof for the simultaneous quotient of three unit m-spheres.

Python 3.10+ and python-flint 0.9.0. All analytic signs use real Arb
balls. A failed enclosure leads only to subdivision or a failed run.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

from flint import arb, ctx

ctx.prec = 128
PI = arb.pi()
A0 = (arb(2).sqrt() - 1)/2
ZERO = arb(0)
ONE = arb(1)
TICKS = 10**12
LEFT = (432396381318, 544680797389, 565815516546, 564471167659,
        556742222305, 547610657015, 538768568561, 530758754414,
        523691003407, 517512903856, 512119305162, 507397115288,
        503242538231, 499566342187, 496294096286, 493364523849,
        490727369991, 488341359928, 486172445855, 484192375320,
        482377550070, 480708125899, 479167304504)
EPS = ONE/1000000
ORDER = 3
CUT = 13


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def span(a, b):
    return arb(a).union(arb(b))


def symmetric(radius):
    return arb(0, radius.abs_upper())


def small(m, t):
    # The Fourier series of E=(even-1)/b^2 and O=odd/b.
    q = (-t).exp()
    b = (m+1)*q**m
    require(0 < b < 2 and q < ONE*2/3, ("envelope", m, t))
    lam = arb(m-1)/2
    coef = [ONE]
    for j in range(1, CUT):
        coef.append(coef[-1]*(lam+j-1)/j)
    E, O = [ZERO]*CUT, [ZERO]*CUT
    for j in range(1, CUT):
        row = O if j % 2 else E
        amp = (1+j/lam)*q**(j*(j+m-1)) / (b if j % 2 else b*b)
        for k in range(j+1):
            row[abs(j-2*k)] += amp*coef[k]*coef[j-k]
    # d_j <= (m+1)^j and the majorant ratio is < 1/2 for j>=CUT.
    err = 2 * 2**(CUT-1) * (2*ONE/3)**(CUT*(CUT-1)) * CUT**ORDER
    return b*b, E, O, [symmetric(err)]*(ORDER+1), [symmetric(err)]*(ORDER+1)


def large(a):
    # All m>=25 at a=(m+3)/(2(m+1))*exp(-2t) near A0.
    q = 65*ONE/100
    require(2*a < q*q, "large q")
    b = 26*q**25
    require(b < ONE/50, "large b")
    E = [a/2-a*span(0, ONE/26), ZERO, a/2]
    O = [ZERO, ONE]
    def error(n):
        return [symmetric(2*b*b*q**(n*(n-1))*n**k) for k in range(ORDER+1)]
    return span(0, b*b), E, O, error(4), error(3)


def functions(data):
    b2, E, O, etail, otail = data

    @lru_cache(None)
    def jet(lo, hi):
        x = span(arb(lo)/DEN, arb(hi)/DEN)
        ev, od = list(etail), list(otail)
        for n in range(max(len(E), len(O))):
            s, c = (n*x).sin_cos_pi()
            deriv = (c, -n*s, -n*n*c, n**3*s)
            if n < len(E):
                ev = [u + E[n]*v for u, v in zip(ev, deriv)]
            if n < len(O):
                od = [u + O[n]*v for u, v in zip(od, deriv)]
        whole = [v*b2 for v in ev]
        whole[0] += 1
        return x, ev, od, whole

    def evaluate(bounds, order):
        rows = [jet(*b) for b in bounds]
        x = [r[0] for r in rows]
        def p(i, j, k):
            # At least one derivative is taken. Differentiate the
            # three even factors and the three two-odd products.
            a, b, c = rows
            term = a[1][i]*b[3][j]*c[3][k] if i else (
                a[3][i]*b[1][j]*c[3][k] if j else a[3][i]*b[3][j]*c[1][k])
            return (term + a[2][i]*b[2][j]*c[3][k]
                    + a[2][i]*b[3][j]*c[2][k] + a[3][i]*b[2][j]*c[2][k])
        def deriv(indices):
            a, b, c = [indices.count(i) for i in range(3)]
            r = (x[0]*p(a+1, b, c)+x[1]*p(a, b+1, c)+x[2]*p(a, b, c+1))
            if indices:
                r += len(indices)*p(a, b, c)/PI
            return -r
        if order == 2:
            return [deriv(ij) for ij in PAIRS]
        return deriv(()), [deriv((i,)) for i in range(3)]
    return evaluate


PAIRS = list(combinations_with_replacement(range(3), 2))
EDGES = list(combinations(range(4), 2))
DEN = 1 << 25
J = DEN//4
A, B, C, D, E, F = [(x*J, y*J, z*J) for x, y, z in
                    [(0,0,0), (4,0,0), (4,2,0), (3,3,0), (4,1,1), (2,2,2)]]
VERTICES = {A, B, C, D, E, F}
INITIAL = [(A, B, C, E), (A, C, D, E), (A, D, E, F)]


def sign(data):
    return functions(data)([(v, v) for v in E], 0)[0]


def check_bracket(m):
    if m <= 24:
        low = arb(LEFT[m-2])/TICKS
        high = arb(LEFT[m-2]+1)/TICKS
        require(sign(small(m, low)) > 0 > sign(small(m, high)), ("bracket", m))
        return small(m, span(low, high))
    require(sign(large(A0+EPS)) > 0 > sign(large(A0-EPS)), "large bracket")
    return large(A0+symmetric(EPS))


def diff(v, a):
    return tuple(x-y for x, y in zip(v, a))


def tangent(a, h):
    # These identities hold throughout the bracket, including off the root.
    if a == A:
        return True
    if a == B:
        return h[0] == 0
    if a == D:
        return h[0]+h[1] == h[2] == 0
    if a == E:
        return h[0] == h[1]+h[2] == 0
    if a == F:
        return sum(h) == 0
    return False


def cover(m, data):
    return cover_tetrahedra(m if m < 25 else ">=25", functions(data))


def cover_tetrahedra(label, evaluate):
    """Verify the vertex bound for a symmetric radial test.

    The caller supplies the angular value and derivatives, in the
    units used by functions() above, and proves the identities in
    tangent(). The same polytope occurs for the adjoint C3 group.
    """
    @lru_cache(None)
    def vertex(v):
        d, g = evaluate([(x, x) for x in v], 0)
        if v in VERTICES:
            require(d.contains(0), ("bad zero", v, d))
            return ZERO, g  # test D(x)-D(v) over the entire bracket here
        return d, g

    def test(simplex):
        bounds = [(min(v), max(v)) for v in zip(*simplex)]
        # This floating-point comparison selects a Taylor center only.
        base = min(simplex, key=lambda v: float(vertex(v)[0].mid()))
        if any(v in VERTICES for v in simplex):
            base = next(v for v in simplex if v in VERTICES)
        value, grad = vertex(base)
        if base not in VERTICES and not value > 0:
            base = min(sorted(VERTICES), key=lambda v: sum(x*x for x in diff(v, base)))
            bounds = [(min(v), max(v)) for v in zip(*simplex, base)]
            value, grad = vertex(base)
        delta = [diff(v, base) for v in simplex if v != base]
        slopes = []
        for u in delta:
            slope = (PI/DEN)*sum(k*g for k, g in zip(u, grad))
            if tangent(base, u):
                require(slope.contains(0), ("tangent", base, u, slope))
                slope = ZERO
            if not 2*value+slope >= 0:
                return False
            slopes.append(slope)
        H = evaluate(bounds, 2)
        for i, j in combinations_with_replacement(range(len(delta)), 2):
            u, v = delta[i], delta[j]
            uv = (u[0]*v[0], u[0]*v[1]+u[1]*v[0], u[0]*v[2]+u[2]*v[0],
                  u[1]*v[1], u[1]*v[2]+u[2]*v[1], u[2]*v[2])
            hess = (PI/DEN)**2*sum(k*h for k, h in zip(uv, H))
            if not 2*value+slopes[i]+slopes[j]+hess > 0:
                return False
        return True

    stack = [(s, 0) for s in INITIAL]
    leaves = depth = 0
    while stack:
        simplex, level = stack.pop()
        if test(simplex):
            leaves += 1
            depth = max(level, depth)
            continue
        require(level < 55, ("depth", label, simplex, [vertex(v)[0] for v in simplex]))
        i, j = max(EDGES, key=lambda ij: sum(x*x for x in diff(simplex[ij[0]], simplex[ij[1]])))
        w = tuple(u+v for u, v in zip(simplex[i], simplex[j]))
        require(all(not x%2 for x in w), "midpoint")
        mid = tuple(x//2 for x in w)
        for a in (i, j):
            stack.append((simplex[:a]+(mid,)+simplex[a+1:], level+1))
    vertex.cache_clear()
    print("m", label, "leaves", leaves, "depth", depth, flush=True)
    return leaves, depth


if __name__ == "__main__":
    total = 0
    for dimension in range(2, 26):
        count, _ = cover(dimension, check_bracket(dimension))
        total += count
    require(all(a+1 < b for a,b in zip(LEFT[:2], LEFT[1:3])), "increasing")
    require(all(a > b+1 for a,b in zip(LEFT[2:], LEFT[3:])), "decreasing")
    require(arb(LEFT[-1])/TICKS > ((arb(28)/26)/(2*(A0-EPS))).log()/2,
            "dimension 24 vs 25")
    print("Full spatial cover:", total, "tetrahedra")
