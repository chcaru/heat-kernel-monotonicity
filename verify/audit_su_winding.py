"""Finite checks for su-winding.tex. Python 3.12, mpmath 1.3.0.

No claim about omitted tails or unsampled parameters. None of these
calculations enters the proofs. Run from the repository root.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod

from mpmath import mp

mp.dps = 72


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def polynomial(x, y, T, cutoff=4):
    """Expand the unnormalized Laurent determinant by permutations.

    Repeated positions use derivatives in their order of occurrence.
    Sine and confluent normalization constants cancel in the ratios.
    """
    n = len(x)

    def entry(i, j):
        a, b = x[:j].count(x[j]), y[:i].count(y[i])
        d = y[i] - x[j]
        return {k: (-1)**(a + (n-1)*k) * (-mp.sqrt(T))**(a+b)
                * mp.hermite(a+b, mp.sqrt(T)*(d+k)) * mp.exp(-T*(d+k)**2)
                for k in range(-cutoff, cutoff+1)}

    rows = [[entry(i, j) for j in range(n)] for i in range(n)]
    c = {}
    for p in permutations(range(n)):
        r = {0: (-1)**sum(a > b for a, b in combinations(p, 2))}
        for i, j in enumerate(p):
            h = {}
            for k, v in r.items():
                for l, w in rows[i][j].items():
                    h[k+l] = h.get(k+l, 0) + v*w
            r = h
        for k, v in r.items():
            c[k] = c.get(k, 0) + v
    return c


def zero_test():
    """Compute the two Jacobians, then compare via conditional bits."""
    T = mp.mpf(9)
    x = [mp.mpf(i)/100 for i in [3, 28, 68]]
    y = [mp.mpf(i)/100 for i in [14, 36, 74]]
    n = len(y)
    c = polynomial(x, y, T)

    def series(r, a=c, derivative=False):
        w = -mp.exp(2*T*r)
        return mp.fsum(v*w**j*(2*T*j if derivative else 1)
                       for j, v in a.items())

    grid = [mp.mpf(i)/300 for i in range(301)]
    brackets = [(l, r) for l, r in zip(grid, grid[1:])
                if series(l)*series(r) < 0]
    check(len(brackets) == n, "zero count")
    rho = [mp.findroot(lambda a: series(a), pair, solver="bisect", maxsteps=230,
                       tol=mp.mpf("1e-52")) for pair in brackets]
    check(abs(sum(rho)-sum(y)+sum(x)-mp.mpf(n)/2) < mp.mpf("1e-30"),
          "zero sum")
    rows = range(-1, 2)

    def bit(j, r):
        a = mp.exp(2*T*r)
        if a >= 1:
            return mp.fsum((-1)**(l-1)*c[j-l]/a**l
                           for l in range(1, j-min(c)+1))/c[j]
        return mp.fsum((-a)**l*c[j+l] for l in range(max(c)-j+1))/c[j]

    B = mp.matrix([[mp.fsum(bit(j+1, r+l)-bit(j, r+l)
                             for l in range(-6, 7))
                    for r in rho] for j in rows])
    error = 0
    for source in (False, True):
        J, R = mp.matrix(n), mp.matrix(n)
        for i in range(n):
            h = mp.mpf("1e-20")

            def varied(d):
                u, v = x.copy(), y.copy()
                if source:
                    u[i] -= d
                else:
                    v[i] += d
                return polynomial(u, v, T)

            plus, minus = varied(h), varied(-h)
            dc = {k: (plus[k]-minus[k])/(2*h) for k in c}
            for k, r in enumerate(rho):
                J[k, i] = -series(r, dc)/series(r, derivative=True)
            for k, j in enumerate(rows):
                R[k, i] = (dc[j]/c[j]-dc[j+1]/c[j+1])/(2*T)
        for A in [J, R, B]:
            check(min(A) > 0, "strict entry")
            for i in range(n):
                error = max(error, abs(sum(A[i, :])-1), abs(sum(A[:, i])-1))
        error = max(error, mp.norm(R-B*J))
    check(error < mp.mpf("1e-25"), "matrix residual", error)
    print("n=3, rho", [mp.nstr(r, 12) for r in rho],
          "matrix residual", mp.nstr(error, 3))


def character_edge(n, t, D, cutoff=13):
    """Confluent Weyl expansion over strictly decreasing integer labels.

    Return the n Fourier sums at distinct central translates, with a
    common factor omitted. Lowest label is zero. Rows are in ascending
    order, with the last eigenangle separated by -D turns.
    """
    m = n-1
    f = [mp.mpc(0)]*n
    for tail in combinations(range(1, cutoff+1), m):
        r = (0,) + tail
        v = prod(b-a for a, b in combinations(r, 2))
        l = sum(r)
        energy = sum(a*a for a in r)-mp.mpf(l*l)/n
        a = v*v*mp.exp(-t*energy)
        value = mp.fsum(mp.expjpi(-2*D*k)/prod(k-h for h in r if h != k)
                        for k in r)
        f[l % n] += a * value * mp.expjpi(2*D*l/n)
    return [mp.fsum(v*mp.expjpi(mp.mpf(2*i)*j/n)
                    for i, v in enumerate(f))
            * (-1)**(m*j) for j in range(n)]


def edge_test(n):
    T = mp.mpf(9)
    t = mp.pi**2/T
    m = n-1
    D = mp.mpf(1)/m
    x = [mp.mpf(0)]*n

    def lifted(d):
        c = polynomial(x, x[:-1]+[d], T)
        return [c[j]*mp.exp(T*(j+d)**2/n) for j in range(n)]

    def ratios(d):
        a = lifted(d)
        b = character_edge(n, t, d)
        return [h/a[0]-k/b[0] for h, k in zip(a, b)]

    h = mp.mpf("1e-12")
    residual = max(max(abs(v) for v in ratios(D)),
                   max(abs(a-b)/(2*h) for a, b in zip(ratios(D+h), ratios(D-h))))
    check(residual < mp.mpf("1e-25"), "character ratios", n, residual)

    def slope(d):
        def value(u):
            return mp.log(abs(lifted(u)[1])/mp.sinpi(u)**m)

        return (value(d+h)-value(d-h))/(2*h) + 2*T*(m*d-1)/n

    root = mp.findroot(slope, (D, D+mp.mpf("0.08")), tol=mp.mpf("1e-24"))
    check(D < root < mp.mpf("0.5"), "edge root", n, root)
    print("n=%d, ratio and derivative residual" % n, mp.nstr(residual, 3),
          "foot", mp.nstr(D, 12), "minimum", mp.nstr(root, 12))


def shortest_test(n, j):
    """Differentiate the dominant two-lift determinant at its limiting root.

    Expand the coalesced first cluster using the monomial basis at the
    source, without a sum of individual Vandermonde terms.
    """
    m = n-1
    p = mp.mpf(j)/m
    xi = mp.findroot(lambda d: 1-d-mp.pi*d*(1-d)*mp.cot(mp.pi*d)-p,
                     (p, mp.mpf("0.5")))
    H = m*(mp.pi/mp.sinpi(xi))**2-(m-j)/xi**2-j/(1-xi)**2
    speed = -j*(m-j)*(1-2*xi)/(2*mp.pi**2*xi**2*(1-xi)**2*H)

    def measured(T):
        def block(a, k):
            # [h^a](h+k)^r exp(-2Tkh), omitting exp(-Th^2).
            return [mp.fsum(comb(r, l)*k**(r-l)*(-2*T*k)**(a-l)/factorial(a-l)
                            for l in range(min(a, r)+1)) for r in range(n)]

        rows = [[block(a, k) for k in (0, 1)] for a in range(m)]
        total = slope = 0
        last = [xi**r for r in range(n)]
        prime = [r*xi**(r-1) for r in range(n)]
        for chosen in combinations(range(m), j):
            mat = [row[int(a in chosen)] for a, row in enumerate(rows)]
            total += mp.det(mp.matrix(mat+[last]))
            slope += mp.det(mp.matrix(mat+[prime]))
        return -(slope/total-m*mp.pi*mp.cot(mp.pi*xi))*T/(H*mp.pi**2)

    # Eliminate the first error in the reciprocal-T expansion.
    T = mp.mpf("1e10")
    a = 2*measured(2*T)-measured(T)
    check(abs(a-speed) < mp.mpf("1e-14"), "initial speed", n, j, a, speed)
    print("n=%d, j=%d, short limit and initial velocity" % (n, j),
          mp.nstr(xi, 11), mp.nstr(speed, 11))


def projection_test():
    """Integer branching at labels with at most four columns."""
    count = 0
    for n in range(4, 9):
        m = n-1

        def dim(row):
            pairs = list(combinations(range(len(row)), 2))
            return prod(row[i]-row[j]+j-i for i, j in pairs)//prod(j-i for i, j in pairs)

        for width in range(1, 5):
            for cols in combinations_with_replacement(range(1, n), width):
                size = sum(cols)
                row = [sum(c > i for c in cols) for i in range(n)]
                counts = [0]*(width+1)
                for mu in product(*(range(a, b+1) for a, b in zip(row[1:], row))):
                    counts[size-sum(mu)] += dim(mu)
                check(sum(counts) == dim(row), "branching", n, cols)
                cas = n*sum(r*(r+n-1-2*i) for i, r in enumerate(row))-size**2
                weights = [0]*m
                signed = [0]*m
                b = 0
                for a, mult in enumerate(counts):
                    l = size-n*a
                    signed[l % m] += l*mult
                    b += l*mult
                    check(b >= 0, "positivity", cols, l)
                    weights[l % m] += b
                check(b == 0, "total moment", cols)
                for r in range(1, n):
                    v = weights[r % m]
                    check(signed[r % m] == v-weights[(r+1) % m], "fold", cols, r)
                    threshold = (n+1)*r*(n-r)
                    if v:
                        check(cas > threshold or (cols == (r,) and cas == threshold),
                              "leading term", n, cols, r)
                    if cols == (r,):
                        check(v == r*comb(m, r), "single column", n, cols)
                count += 1
    print(count, "individual projection and Casimir checks")


def exterior_test():
    count = 0
    for n in range(4, 33):
        m = n-1
        for j in range(1, (m+1)//2):
            theta = 2*mp.pi*j/m
            for s in (0, mp.mpf(1)/n**2, mp.mpf(1)/n, mp.mpf(1)):
                r = mp.fsum(mp.sin(k*theta)*mp.exp(-s*k*(n-k)*(n+1)/n)
                            for k in range(1, n))
                z = mp.expj(theta)
                a = 0
                for k in range(1, n):
                    v = z**k*(k*comb(m, k))-z**(k-n)*((n-k)*comb(m, k-1))
                    a += v.imag*mp.exp(-s*k*(n-k)*(n+1)/n)/(2*k*comb(m, k))
                check(abs(a-r) < mp.mpf("1e-64"), "exterior formula", n, j, s)
                check(r > 0 if s else abs(r) < mp.mpf("1e-64"),
                      "exterior sign", n, j, s)
                count += 1
    print(count, "exterior comparisons")


if __name__ == "__main__":
    zero_test()
    edge_test(4)
    edge_test(5)
    for n, j in [(4, 1), (6, 2), (7, 1), (8, 2), (9, 3)]:
        shortest_test(n, j)
    projection_test()
    exterior_test()
