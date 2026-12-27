"""Numerical cross-checks for su-central-order.tex.

Python 3.12, python-flint 0.9.0 and mpmath 1.3.0. This is not an
interval proof. We truncate the Gaussian lifts, use coefficient
periodicity for the tails, and use ordinary high precision numbers for
the zeros, forces and occupation sums.
"""
from collections import Counter
from itertools import groupby

from flint import acb, acb_mat, arb, ctx
from mpmath import mp

ctx.prec = 520
mp.dps = 85


def column_sets(n):
    """Differentiate determinants in T by shifting a column by two."""
    terms = Counter({tuple(range(n)): 1})
    yield terms
    for _ in range(2):
        following = Counter()
        for indices, coefficient in terms.items():
            for i, k in enumerate(indices):
                if k+2 in indices:
                    continue
                s = 1 if k+1 in indices else -1
                moved = list(indices)
                moved[i] += 2
                following[tuple(sorted(moved))] += coefficient*s
        terms = following
        yield terms


def coefficients(y, T):
    """DFT of the raw determinant with constant-in-T row factors omitted."""
    n = len(y)
    groups = [(arb(str(a)), len(list(g))) for a, g in groupby(y)]
    K = 8
    M = n*(K+1)
    t = arb(str(T))
    blocks = {}
    for k in range(-K, K+1):
        rows = []
        for a, count in groups:
            u = k+a
            v = [((-1)**(k*(n-1)))*(-t*u*u).exp()]
            # Taylor rows, removing exp(-t h^2) by triangular operations.
            for i in range(1, count):
                v.append(v[-1]*(-2*t*u)/i)
            columns = []
            for _ in range(n+4):
                columns.append(v)
                v = [u*b+c for b, c in zip(v, [0]+v)]
            rows += [list(row) for row in zip(*columns)]
        blocks[k] = acb_mat(rows)

    totals = [[arb(0) for _ in range(n)] for _ in range(3)]
    indices = list(column_sets(n))
    for r in range((M+1)//2):
        z = acb(arb(2*r+1)/M).exp_pi_i()
        matrix = blocks[0]
        for k in range(1, K+1):
            matrix = matrix+z**k*blocks[k]+z**(-k)*blocks[-k]
        rows = matrix.tolist()
        for terms, total in zip(indices, totals):
            value = sum(v*acb_mat([[row[b] for b in cols] for row in rows]).det()
                        for cols, v in terms.items())
            for j in range(n):
                total[j] += (value*z**(-j)).real*(1 if 2*r+1 == M else 2)
    return [[mp.mpf((v/M).mid().str(100, radius=False)) for v in t]
            for t in totals]


def working_array(y, T):
    """Compute log zeros and both velocities by implicit differentiation."""
    n = len(y)
    S = sum(y)
    base, first, second = coefficients(y, T)

    def extend(j):
        a = j % n
        c = ((j+S)**2-(a+S)**2)/n
        s = mp.exp(-T*c)
        return (base[a]*s, (first[a]-c*base[a])*s,
                (second[a]-2*c*first[a]+c*c*base[a])*s)

    coefficients_at = {j: extend(j) for j in range(-6*n, 7*n)}

    def evaluate(x, s=0, k=0):
        return mp.fsum(v[k]*(-1)**j*mp.exp(x*j)*j**s
                       for j, v in coefficients_at.items())

    # Check the root count and the indexing separately.
    steps = 24*n
    points = [2*T*(mp.mpf(i)/steps+mp.mpf("0.002"))
              for i in range(steps+1)]
    values = [evaluate(x) for x in points]
    roots = []
    for i in range(steps):
        if values[i]*values[i+1] < 0:
            a, b = points[i:i+2]
            # Contract the bracket before using Newton on a scaled sum.
            for _ in range(12):
                middle = (a+b)/2
                if values[i]*evaluate(middle) > 0:
                    a = middle
                else:
                    b = middle
            x = (a+b)/2
            for _ in range(8):
                x -= evaluate(x)/evaluate(x, 1)
            roots.append(x)
    assert len(roots) == n
    while sum(roots) < T*(n+2*S-1):
        roots = roots[1:]+[roots[0]+2*T]
    while sum(roots) > T*(n+2*S+1):
        roots = [roots[-1]-2*T]+roots[:-1]
    assert abs(sum(roots)-T*(n+2*S)) < mp.mpf("1e-44")
    velocity = []
    acceleration = []
    for x in roots:
        fz = evaluate(x, 1)
        v = -evaluate(x, 0, 1)/fz
        velocity.append(v)
        acceleration.append(-(evaluate(x, 0, 2)+2*v*evaluate(x, 1, 1)
                              + v*v*evaluate(x, 2))/fz)

    def X(i):
        return roots[i % n]+2*T*(i//n)

    def V(i):
        return velocity[i % n]+2*(i//n)

    def pressure(j):
        a, b, _ = extend(j)
        return -b/a

    def occupancy(j, i):
        # Taylor or exterior expansion of w/(w+exp(x_i)).
        if X(i) >= 0:
            return mp.fsum((-1)**(k+1)*mp.exp(-X(i)*k)*coefficients_at[j-k][0]
                           for k in range(1, 5*n+1))/extend(j)[0]
        return mp.fsum((-1)**k*mp.exp(X(i)*k)*coefficients_at[j+k][0]
                       for k in range(5*n+1))/extend(j)[0]

    return X, V, acceleration, pressure, occupancy


def test(points, time, central=False, quiet=False):
    y = list(map(mp.mpf, points))
    T = mp.mpf(time)
    n = len(y)
    X, V, acc, pressure, occupancy = working_array(y, T)
    terms = n*(int(57/T)+3)

    def force(d):
        return mp.cosh(d/2)/mp.sinh(d/2)**3

    residual = 0
    ratios = []
    for i in range(n):
        assert V(i+1) > V(i)
        newton = mp.fsum(force(X(i+r)-X(i))-force(X(i)-X(i-r))
                        for r in range(1, terms))
        residual = max(residual, abs(newton-acc[i]))
        curvature = pressure(i-1)-2*pressure(i)+pressure(i+1)
        assert 0 < curvature < 2
        if central and 2*i < n-1:
            assert V(i) > X(i)/T > mp.mpf(2*i+1)/n
            assert X(i)-X(i-1) > X(i+1)-X(i)
            ratios.append(pressure(i+1)-pressure(i)-mp.mpf(2*i+1)/n)
    assert min(ratios, default=1) > 0
    assert residual < mp.mpf("1e-38")

    potential = mp.fsum(mp.csch((X(i+r)-X(i))/2)**2/2
                        for i in range(n) for r in range(1, terms))

    def energy(k):
        return mp.fsum(((V(i)-1)/2)**2 for i in range(k, k+n))-potential

    j = 1
    indices = range(-terms, terms+1)
    probabilities = {i: occupancy(j, i) for i in range(-terms-1, terms+1)}
    weights = [probabilities[i-1]-probabilities[i] for i in indices]
    energies = [energy(i) for i in indices]
    assert min(weights) > -mp.mpf("1e-55")
    assert abs(mp.fsum(weights)-1) < mp.mpf("1e-40")
    assert abs(mp.fdot(weights, list(indices))-j) < mp.mpf("1e-40")
    error = abs(mp.fdot(weights, energies)-pressure(j))
    assert error < mp.mpf("1e-37")
    if not quiet:
        print("n", n, "T", time, "motion", mp.nstr(residual, 4),
              "energy", mp.nstr(error, 4),
              "ratio derivatives", [mp.nstr(v, 7) for v in ratios], flush=True)
    return weights, energies, pressure(j)


def foot(n, T):
    D = mp.mpf(1)/(n-1)
    h = mp.mpf("1e-11")

    def at(x):
        return test([0]*(n-1)+[x], T, quiet=True)

    a, b, c = at(D-h)
    u, v, w = at(D+h)
    weight = mp.fsum((k-i)*(l+j) for i, j, k, l in zip(a, b, u, v))/(8*h)
    kinetic = mp.fsum((k+i)*(l-j) for i, j, k, l in zip(a, b, u, v))/(8*h)-D
    direct = (w-c)/(4*h)-D
    assert abs(weight+kinetic-direct) < mp.mpf("1e-25")
    if n == 3:
        assert abs(direct) < mp.mpf("1e-21")
    else:
        assert direct > 0
    print("foot n", n, "T", T, "weight and energy terms", mp.nstr(weight, 9),
          mp.nstr(kinetic, 9), "sum", mp.nstr(direct, 9), flush=True)


if __name__ == "__main__":
    for degree, t in [(2, 4), (3, 5), (4, 10), (5, 4), (6, 14), (7, 10)]:
        test([0]*degree, t, central=True)
    test(["-0.25", "0.06", "0.18", "0.37"], 6)
    test(["-0.4", "-0.4", "0.2", "0.2", "0.2"], 9)
    for degree, t in [(3, 5), (4, 6), (5, 16), (6, 8)]:
        foot(degree, t)
