"""Second spatial calculation for isolated.tex, using only stdlib.

Import no code from the main verifier. Integers enclose intervals in
units 2^-88. Use power polynomials, half-angle square roots, a different
triangulation and a cubic Bernstein test. See the note in results/.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as multisets
from math import factorial, isqrt
from sys import argv


S = 1 << 88
GRID = 1 << 32
Z, ONE = (0, 0), (S, S)


def demand(test, *data):
    if not test:
        raise ArithmeticError(data)


def scalar(n, d=1):
    return n*S//d, -((-n*S)//d)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(x, n):
    return (x[0]*n, x[1]*n) if n >= 0 else (x[1]*n, x[0]*n)


def divide(x, n):
    return x[0]//n, -((-x[1])//n)


def mul(x, y):
    a, b = x
    c, d = y
    l, p, q, r = a*c, a*d, b*c, b*d
    return min(l,p,q,r) >> 88, -((-max(l,p,q,r)) >> 88)


def power(x, n):
    demand(n >= 0)
    result = ONE
    while n:
        if n & 1:
            result = mul(result, x)
        n >>= 1
        x = mul(x, x)
    return result


def root(x):
    demand(x[0] >= 0, x)
    return isqrt(x[0]*S), 1+isqrt(x[1]*S)


def arctan_inv(n):
    total = Z
    for k in range(32):
        total = plus(total, scalar((-1)**k, (2*k+1)*n**(2*k+1)))
    return total[0], total[1]+scalar(1, 65*n**65)[1]


PI = plus(scale(arctan_inv(5), 16), scale(arctan_inv(239), -4))
HALF = GRID//2


@lru_cache(None)
def cosine(x):
    if x > HALF:
        return scale(cosine(GRID-x), -1)
    if x == 0:
        return ONE
    if x == HALF:
        return Z
    return root(divide(plus(ONE, cosine(2*x)), 2))


def exponential(t):
    # Sum exp(-t) to degree 29 with the alternating remainder.
    demand(0 < t[0] <= t[1] < S)
    term = result = ONE
    for j in range(1, 30):
        term = divide(mul(term, scale(t, -1)), j)
        result = plus(result, term)
    return result[0], result[1]+divide(mul(scale(term, -1), t), 30)[1]


LEFT = (432396381318, 544680797389, 565815516546, 564471167659,
        556742222305, 547610657015, 538768568561, 530758754414,
        523691003407, 517512903856, 512119305162, 507397115288,
        503242538231, 499566342187, 496294096286, 493364523849,
        490727369991, 488341359928, 486172445855, 484192375320,
        482377550070, 480708125899, 479167304504)


def parameters(m, side):
    # side 0 gives the whole bracket. Signs -1,+1 select earlier/later.
    if m == 25:
        a = divide(plus(root(scalar(2)), scalar(-1)), 2)
        e = scalar(1, 10**6)
        a = plus(a, scale(e, -side) if side else (-e[1], e[1]))
        # Verify a loose common envelope, then use only constants.
        demand(2*a[1] < scalar(65**2, 100**2)[0])
        demand(26*65**25*5000 < 3*100**25)
        # Tail per derivative h <= 3 after the leading term, using
        # b <= 3/5000 and q <= 13/20.
        def error(n):
            return [scalar(18*n**h*13**(n*(n-1)), 5000**2*20**(n*(n-1)))[1]
                    for h in range(4)]
        return ((0, scalar(9,5000**2)[1]),
                [(mul(a, (scalar(-1,26)[0], 0)), Z, a), (Z, ONE)],
                [error(4), error(3)])
    l = LEFT[m-2]
    t = (scalar(l+int(side == 1), 10**12)[0],
         scalar(l+int(side != -1), 10**12)[1])
    q = exponential(t)
    b2 = scale(power(q, 2*m), (m+1)**2)
    demand(3*q[1] < 2*S and b2[1] < 4*S)
    poly = [[Z]*14 for _ in range(2)]
    for j in range(1, 14):
        i = 2-j%2
        row = poly[j%2]
        u = power(q, j*(j+m-1)-i*m)
        for k in range(j//2+1):
            v = Fraction((m-1+2*j)*(-1)**k * 2**(j-2*k),
                         (m-1)*(m+1)**i*factorial(k)*factorial(j-2*k))
            for h in range(j-k):
                v *= Fraction(m-1+2*h, 2)
            row[j-2*k] = plus(row[j-2*k], mul(u, scalar(v.numerator, v.denominator)))
    err = scalar(2**14*14**3*2**182, 3**182)[1]
    return b2, poly, [[err]*4]*2


def angular(row, err, c, s):
    # Differentiate the polynomial in the cosine variable by Horner.
    y, u, v, w = Z, Z, Z, Z
    for a in reversed(row):
        w = plus(mul(w, c), scale(v, 3))
        v = plus(mul(v, c), scale(u, 2))
        u = plus(mul(u, c), y)
        y = plus(mul(y, c), a)
    s2 = mul(s, s)
    vals = (y, scale(mul(u, s), -1),
            plus(mul(s2, v), scale(mul(c, u), -1)),
            mul(s, plus(plus(u, scale(mul(c, v), 3)), scale(mul(s2, w), -1))))
    return [(a-e, b+e) for (a,b), e in zip(vals, err)]


def kernel(m, side):
    b2, poly, tails = parameters(m, side)

    @lru_cache(None)
    def functions(lo, hi):
        c = (cosine(hi)[0], cosine(lo)[1])
        d, e = abs(lo-HALF), abs(hi-HALF)
        s = (cosine(max(d,e))[0],
             S if lo <= HALF <= hi else cosine(min(d,e))[1])
        angle = mul(PI, (lo*(S//GRID), hi*(S//GRID)))
        E, O = [angular(row, r, c, s) for row, r in zip(poly, tails)]
        W = [mul(z, b2) for z in E]
        W[0] = plus(W[0], ONE)

        def radial(f):
            # Jets of -r f'(r) through order two
            return [scale(plus(mul(angle, f[k+1]), scale(f[k], k)), -1)
                    for k in range(3)]
        return W, O, radial(E), radial(O), [mul(b2,x) for x in radial(E)]

    def calc(box, orders):
        x, y, z = [functions(l, h) for l, h in box]
        def joint(a, b, c, i, j, k):
            # Contributions when the radial derivative hits a.
            same = plus(mul(a[2][i], mul(b[0][j], c[0][k])),
                        mul(a[4][i], mul(b[1][j], c[1][k])))
            other = plus(mul(b[0][j], c[1][k]), mul(b[1][j], c[0][k]))
            return plus(same, mul(a[3][i], other))
        return [plus(plus(joint(x,y,z,i,j,k), joint(y,z,x,j,k,i)),
                     joint(z,x,y,k,i,j)) for i,j,k in orders]
    return calc

def vector(a, b):
    return tuple(x-y for x,y in zip(a,b))


def norm(x):
    return sum(t*t for t in x)


def rectangle(vertices):
    return tuple((min(a), max(a)) for a in zip(*vertices))


A, B, C, D, E, F = [tuple(i*(GRID//4) for i in v) for v in
                    ((0,0,0), (4,0,0), (4,2,0), (3,3,0), (4,1,1), (2,2,2))]
NODES = A, B, C, D, E, F
FIRST = [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]
CROSS = list(multisets(range(3), 2))
SECOND = [tuple(int(i == k)+int(j == k) for k in range(3)) for i,j in CROSS]
PAIRS = list(multisets(range(4), 2))
CUBES = list(multisets(range(4), 3))


def stationary(y, v):
    x1, x2, x3 = v
    return (y == A or y == B and not x1 or
            y == D and not x3 and x1 == -x2 or
            y == E and not x1 and x2 == -x3 or
            y == F and not sum(v))


def verify(m):
    for s in (-1, 1):
        a, b = kernel(m, s)(rectangle([E]), FIRST[:1])[0]
        demand(a > 0 if s == -1 else b < 0, m, s, a, b)
    return integer_cover(m if m < 25 else ">=25", kernel(m, 0))


def integer_cover(label, calc):
    """Apply the cubic test in the common ordered angular domain."""

    @lru_cache(None)
    def point(y):
        a, *gr = calc(rectangle([y]), FIRST)
        if y in NODES:
            demand(a[0] <= 0 <= a[1], "node", y)
            a = Z  # subtract the exact value at this center
        return a[0], gr

    def certify(cell):
        base = min(cell, key=lambda p: point(p)[0])
        if point(base)[0] <= 0 and base not in NODES:
            base = min(NODES, key=lambda p: norm(vector(p, base)))
        initial, grad = point(base)
        demand(initial >= 0)
        vec = [vector(x, base) for x in cell]
        slope = []
        for v in vec:
            total = Z
            for a, h in zip(grad, v):
                total = plus(total, scale(a, h))
            if stationary(base, v):
                demand(total[0] <= 0 <= total[1], "tangent", base, v)
                total = Z
            slope.append(divide(mul(PI, total), GRID)[0])

        # Taylor's second-order lower polynomial in barycentric coordinates.
        H = calc(rectangle(cell+(base,)), SECOND)
        coeff = {}
        for i,j in PAIRS:
            u, v = vec[i], vec[j]
            total = Z
            for h, (l,r) in zip(H, CROSS):
                factor = u[l]*v[r] + (u[r]*v[l] if l != r else 0)
                total = plus(total, scale(h, factor))
            rem = divide(mul(mul(PI, PI), total), GRID**2)[0]
            coeff[i,j] = 2*initial+slope[i]+slope[j]+rem
            if i == j and cell[i] != base and coeff[i,j] <= 0:
                return False
        # Elevate to degree three and allow zero cross coefficients.
        return all(coeff[i,j]+coeff[i,k]+coeff[j,k] >= 0 for i,j,k in CUBES)

    # Cone from F to the two faces x3=0 and x1=1.
    pending = [((A,B,D,F), 0), ((B,C,D,F), 0), ((B,C,E,F), 0)]
    leaves = deepest = 0
    while pending:
        cell, level = pending.pop()
        if certify(cell):
            leaves += 1
            deepest = max(deepest, level)
            continue
        demand(level < 65, label, level, cell)
        _, i, j = max((norm(vector(cell[i],cell[j])), i, j)
                      for i,j in combinations(range(4), 2))
        midpoint = []
        for a, b in zip(cell[i], cell[j]):
            demand((a+b)%2 == 0, label, "grid")
            midpoint.append((a+b)//2)
        for k in (i,j):
            pending.append((cell[:k]+(tuple(midpoint),)+cell[k+1:], level+1))
    print("Dimension", label, "cells", leaves,
          "depth", deepest, flush=True)
    return leaves


if __name__ == "__main__":
    dims = list(map(int, argv[1:])) if len(argv) > 1 else range(2,26)
    demand(all(2 <= m <= 25 for m in dims), "use 25 for the uniform case")
    print("Cells verified", sum(verify(m) for m in dims))
