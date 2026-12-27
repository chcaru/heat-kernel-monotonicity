"""Gap estimates for the moving zeros in Sections 7–9 of su-projections.tex.

Use Python 3.12 with python-flint 0.9.0 and SymPy 1.14.0.
All numerical assertions use Arb. Newton iteration only proposes intervals.
The script uses the paper's zero count, translation rule and sum of zeros.
"""
from math import ceil, isqrt

from flint import arb, ctx
from sympy import Rational, expand, symbols

from edge_fourier import coefficient, tables


def algebra():
    """Check the algebra of the energy, series and allocation bounds."""
    p, u, r, z = symbols("p u r z")
    scaled = ((1 + 2*p)*(u + u**2/2) - 1)*(1 + p*u)**2 + 1 - u
    reduced = u**2*((1 + 2*p)*(1 + p*u)**2/2 + 2*p + 3*p**2 + (1 + 2*p)*p**2*u)
    assert expand(scaled - reduced) == 0
    assert expand((1 + 2*p) + (2*p + 3*p**2) - (1 + p)*(1 + 3*p)) == 0
    assert expand((1 - z) + z*(1 + z)**2 - (1 + 2*z**2 + z**3)) == 0
    assert expand((1 - z)*(1 + 2*z**2 + z**3) - (1 - z*(1 - z)**2 - z**4)) == 0
    diff = (r + 2)*(1 - z)**2 + z - z*((r + 3)*(1 - z)**2 + z)
    assert expand(diff - (1 - z)*(z**2 + (r + 2)*(1 - z)**2)) == 0
    poly = 4 - (1 + z)**2*(3*(1 - z)**2 + z)
    assert expand(poly - (1 - z)*(1 + 4*z**2 + 3*z**3)) == 0
    x = Rational(1, 9)
    assert 32*x/(1+2*x)*(1+x*(1+x)**2/(1-x))**2 < 4
    assert 9**2 < 4*22
    assert 17**2 < 5*8**2 and 8**2 < 16*5
    assert 6*13**2 < 16*8**2 and 27 < 16*2


def row(n, t, d):
    """Return the positions, velocities and regular parts in the first period."""
    tab = tables(n, t, qmax=1)
    jets = [coefficient(n, t, d, i, tab, order=1) for i in range(n)]
    # A_i exp(T i) after common scaling. In the zero equation x = X - T.
    a = [j[0, 0] for j in jets]
    at = [j[0, 1] for j in jets]
    # The first omitted absolute period index is m. For |x| < T, the
    # exponential with r + n h, divided by exp(r x), is <= exp[-n T
    # (h^2 - 2|h|)]. Derivatives cost at most n^2 (|h|+1)^2, apart
    # from the two base coefficients. Bound both tails with ratio < 1/2.
    m = 3 + isqrt(ceil(ctx.prec / float(n*t)))
    assert 2*(m + 2)**2 < (m + 1)**2*(n*t*(2*m - 1)).exp()
    tail = 4*n*n*(m + 1)**2*(-n*t*m*(m - 2)).exp()
    terms = []
    for r in range(n):
        for h in range(1-m, m):
            k = r + n*h
            c = h*(2*r + 2*d + n*(h-1))
            q = (-1)**(k % 2)*(-c*t).exp()
            terms.append((k, q*a[r], q*(at[r] - (k+c)*a[r])))

    def evaluate(x, full):
        powers = [arb(1)]
        step = x.exp()
        for _ in range(n*m):
            powers.append(powers[-1]*step)
        inv = [arb(1)]
        back = (-x).exp()
        for _ in range(n*m):
            inv.append(inv[-1]*back)
        w, wx, wxx, wt = (arb(0) for _ in range(4))
        for k, b, bt in terms:
            q = powers[k] if k >= 0 else inv[-k]
            v = q*b
            w += v
            wx += k*v
            if full:
                wxx += k*k*v
                wt += q*bt
        if not full:
            return w, wx
        assert abs(x) < t
        error = tail*sum((abs(a[r]) + abs(at[r]))*powers[r] for r in range(n))
        rad = arb(0, error.upper())
        return w+rad, wx+rad, wxx+rad, wt+rad

    def isolate(i):
        x = (a[i] / a[(i+1) % n]).log()
        if i == n-1:
            x += 2*t*d
        for _ in range(24):
            w, wx = evaluate(x.mid(), False)
            delta = (w/(wx - (i + arb(1)/2)*w)).mid()
            x = (x-delta).mid()
            if abs(delta) < arb(2)**-205:
                break
        rad = arb(2)**-195
        assert evaluate(x-rad, True)[0]*evaluate(x+rad, True)[0] < 0
        interval = arb(x, rad)
        _, wx, wxx, wt = evaluate(interval, True)
        assert abs(wx) > 0
        return t + interval, -wt/wx, wxx/(2*wx)

    xx, vv, gg = zip(*(isolate(i) for i in range(n)))
    assert 0 < xx[0] and xx[-1] < 2*t
    assert all(x < y for x, y in zip(xx, xx[1:]))
    # Moving the list by one label changes its sum by 2T.
    difference = sum(xx) - (n + 2*d)*t
    assert difference.contains(0) and abs(difference) < t
    return xx, vv, gg


def check(n, t, d):
    x, v, g = row(n, t, d)
    h = (n-2)//2
    e = n % 2
    gaps = [x[i] - x[i-1] + (2*t if i == 0 else 0) for i in range(n)]
    lo, hi = gaps[h+1], gaps[0]
    assert all(lo < gaps[i] < hi for i in range(1, n) if i != h+1)
    assert 3*lo + lo.sinh() > 8*t/n

    def potential(y):
        return 1/(4*(y/2).sinh()**2)

    speed = v[0] - v[-1] + 2
    remaining = sum(1 - v[i] for i in range(h+1))
    spread = potential(lo) - potential(hi)
    assert 0 < spread < remaining/(2*n) < arb(1)/8
    assert all(abs(g[i] - i - arb(1)/2) < spread for i in range(n))
    b = [n*v[i]/2 - g[i] - d for i in range(n)]
    for l in range(h+1):
        i = h-l
        distance = (x[h+1] - x[i])/(l+1)
        derivative = (v[h+1] - v[i])/(l+1)
        assert derivative > 0 and speed > 0
        assert 4*(potential(distance)/derivative - potential(hi)/speed) < remaining
        assert 0 < b[i] < l + arb(1+e)/2 - d + arb(1)/8
        assert b[i] < (l+1)/(8*potential(lo)) + arb(1)/8

    for s in range(1, h+1):
        right = gaps[h+e+s]
        skew = gaps[h-s+1] - right
        z = (-right).exp()
        nu = 3 if s == 1 and not e else 2
        weight = sum(b[h-s+1:h+e+s])/n
        assert skew > 0
        assert weight > (z*(1+2*z)/nu).sqrt()/(1-z)**2 * (-(-skew).expm1())
        allocated = b[h-s] + sum(
            b[h-s-r]*(1+z)**2*z**r for r in range(1, h-s+1)
        )
        assert 4*(nu*z/(1+2*z)).sqrt()*allocated < 2*h+2
    return n, h+1, h


def main():
    algebra()
    counts = [0, 0, 0]
    rows = 0
    for n in (4, 5, 6, 7, 8, 9, 12, 15):
        for p, q in ((1, 4), (1, 1), (2, 1), (6, 1)):
            ctx.prec = 750 + 2*n*n*p//q
            t = arb(n*p)/q
            for a, b in ((1, 50), ((n-2)//2, n-1), (49, 100)):
                outcome = check(n, t, arb(a)/b)
                rows += 1
                counts = [x+y for x, y in zip(counts, outcome)]
        print("degree", n, "passed", flush=True)
    print(f"{rows} rows, {counts[0]} zeros, {counts[1]} spans, {counts[2]} blocks")


if __name__ == "__main__":
    main()
