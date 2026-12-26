"""Reproduce the finite example and numerical checks in winding-averages.tex.

Run python verify/check_winding_averages.py from the repository root.
Needs python-flint and mpmath. Use --figure to emit the TikZ data instead.
"""
import argparse
from pathlib import Path
from itertools import product, permutations
from math import comb, factorial
from flint import arb, ctx, fmpq, fmpq_poly, fmpz_mat, fmpz_poly
from audit_su_projections import cofactors


def common_entry(a, c, k, t):
    """Column c in common derivative row a, and its derivative in T."""
    v = w = 0
    for i in range(min(a, c)+1):
        p = (comb(a, i) * factorial(c)//factorial(c-i)
             * k**(c-i) * (-2*k)**(a-i))
        v += p*t**(a-i)
        if i < a:
            w += p*(a-i)*t**(a-i-1)
    return v, w


def one_lift(k, t, d):
    """The two derivatives and mixed derivative before the Gaussian factor."""
    n = len(k)
    m = n-1
    entries = [[common_entry(i, c, k[i], t) for c in range(n)]
               for i in range(m)]
    f = g = u = v = fmpq(0)
    for p in permutations(range(n)):
        inversions = sum(a > b for i, a in enumerate(p) for b in p[i+1:])
        a, b = (-1)**(inversions + m*sum(k)), 0
        for i, c in enumerate(p[:-1]):
            x, y = entries[i][c]
            a, b = a*x, b*x+a*y
        c = p[-1]
        last = (k[-1]+d)**c
        deriv = c*(k[-1]+d)**(c-1) if c else 0
        f += a*last
        g += a*deriv
        u += b*last
        v += b*deriv
    return f, g, u, v


def partial(n, j, t, d):
    """Binary terms in the confluent lift sum, grouped before enclosure."""
    ans = {}
    for k in product((0, 1), repeat=n):
        if sum(k) != j:
            continue
        f, g, u, v = one_lift(k, t, d)
        e = 2*d*k[-1]
        de = 2*k[-1]
        key = k[-1]
        row = [f, g-t*de*f, u-e*f,
               v-t*de*u-e*g+(t*e-1)*de*f]
        ans[key] = [x+y for x, y in zip(row, ans.get(key, [0]*4))]
    return [sum(arb(ans[k][i]) * (-arb(2*t*d*k)).exp() for k in ans)
            for i in range(4)]


def finite():
    """Use inversion to evaluate j=1 at D=99/100 as j=2 at 1/100."""
    n, t, d = 5, 1000, fmpq(1, 100)
    # The paper bounds the sum of each omitted series by 2*10^71*exp(-333).
    tail = 2 * arb(10)**71 * arb(-333).exp()
    assert tail < arb(10)**(-65)

    def scores(j):
        f, g, u, v = [x+arb(0, tail) for x in partial(n, j, t, d)]
        assert f > 0
        return g/f, (v-u*g/f)/f
    p, q = scores(2)
    a, b = scores(3)
    mass = (p-a)/(2*t)
    rate = (q-b)/2
    assert arb("0.05211169016") < mass < arb("0.05211169017")
    assert arb("-0.00037784048") < rate < arb("-0.00037784047")
    print("n=5 T=1000, uniform and instantaneous", mass.str(14), rate.str(14))


def raw_beta(n, k, s):
    x = arb(s)
    end = (-x).exp()
    z = [(1 - end) / x]
    for i in range(1, n+1):
        z.append((i*z[-1]-end)/x)
    a, b, c = (sum((-1)**l * comb(n-k-1,l) * z[k-1+l+i] for l in range(n-k)) for i in range(3))
    h = b/a
    return h, c/a-h*h


def probe(n, r, s):
    h, v = raw_beta(n, n-r, s)
    g, w = raw_beta(n, n-r-1, s)
    return h-g, h-g+s*(w-v)


def kummer(n, r, v):
    # G_l = E(exp(sY)), Y ~ Beta(r+l,n-r-l). Two s derivatives.
    s = n*arb(v)
    def jets(k):
        u = s.hypgeom_1f1(k, n)
        d = s.hypgeom_1f1(k+1, n+1)*k/n
        h = s.hypgeom_1f1(k+2, n+2)*k*(k+1)/(n*(n+1))
        return u, d/u, h/u-(d/u)**2
    a, b, c = jets(r)
    x, y, z = jets(r+1)
    L = (x/a).log()
    p = y-b
    return L, p, p+s*(z-c)


def positive_series(n, r, v):
    """Certified log ratio and its first two Euler derivatives, v>0.

    For t_k = (r)_k s^k / ((n)_k k!), tilt r -> r+1 multiplies
    the term by 1+k/r. First three moments of k therefore suffice.
    """
    s = n*arb(v)
    assert s > 0 and 1 <= r < n-1
    z0, z1, z2, z3 = arb(1), arb(0), arb(0), arb(0)
    term = arb(1)
    tol = arb("1e-48")
    k = 0
    while True:
        term = term*s*(r+k)/((n+k)*(k+1))
        k += 1
        z0 += term
        z1 += term*k
        z2 += term*(k*k)
        z3 += term*(k**3)
        if k >= 12 and k >= 2*s and term*k**3 < tol*z0:
            # For l>=k and 0<=h<=3 the ratio of consecutive l^h t_l
            # is bounded by (13/12)^3 / 2 < 2/3. Tail <= twice last.
            z0, z1, z2, z3 = [z+arb(0, 2*term*k**i)
                              for i, z in enumerate((z0, z1, z2, z3))]
            break
    w0, w1, w2 = z0+z1/r, z1+z2/r, z2+z3/r
    a, b = z1/z0, w1/w0
    return (w0/z0).log(), (b-a)/s, ((w2/w0-b*b)-(z2/z0-a*a))/s


def figure():
    """Native TikZ coordinates for both panels, using nonuniform sampling near v=1."""
    out = ["% BEGIN BETA CURVES"]
    count = 0
    for n, tag in [(32, 'A'), (512, 'B'), (8192, 'C')]:
        lam = (arb(n)/2).log()
        for mode in ('ratio', 'rate'):
            out.append(r"\def\curve"+mode+tag+"{")
            coords = []
            for i in range(-78, 79):
                if mode == 'ratio':
                    a = fmpq(i*abs(i), 78*78)
                    v = arb(1+a)
                    x = v
                    y = kummer(n, 2, v)[0]/lam
                    assert y > -arb('0.001') and y < arb('1.07')
                else:
                    x = arb(fmpq(4*i, 78))
                    v = 1+x*(arb(2)/n).sqrt()
                    y = kummer(n, 2, v)[2]
                    assert y > arb('-0.06') and y < arb('0.09')
                assert x.rad() < arb('1e-12') and y.rad() < arb('1e-12')
                coords.append(f"({float(x):.7f},{float(y):.7f})")
                count += 1
            out.extend(" ".join(coords[i:i+4]) for i in range(0, len(coords), 4))
            out.append("}")
    out.append("% END BETA CURVES")
    return "\n".join(out), count


def beta_checks():
    low = pairs = 0
    for n in range(3, 15):
        for r in range(1, n-1):
            for s in (1, 3, 9, 20, 65):
                p, q = probe(n, r, s)
                _, p1, q1 = kummer(n, r, fmpq(s, n))
                assert p.overlaps(p1) and q.overlaps(q1)
                assert p.rad() < arb("1e-35") and q.rad() < arb("1e-35")
                low += 1
    assert probe(3, 1, 10)[1] < 0
    assert probe(5, 2, 20)[1] < 0
    for n in (5, 8, 16, 32, 64, 128, 512, 2048, 8192):
        for r in sorted({1, 2, n//2, n-2}):
            lam = (arb(n)/r).log()
            eps = arb(r)/n
            for i in (2, 8, 16, 25, 29, 31, 33, 35, 39, 48, 64):
                v = arb(i)/32
                x, p, q = positive_series(n, r, v)
                assert max(z.rad() for z in (x, p, q)) < arb("1e-35")
                if n <= 128:
                    assert all(z.overlaps(w) for z, w in zip((x, p, q), kummer(n, r, v)))
                assert 0 < p < 1 and -1 < q < 1
                assert 0 < x < (1+v/eps).log()
                if i < 32:
                    assert x < -(1-v).log()
                    err = x + (1-v).log()
                else:
                    assert x > (1+(v-1)/eps).log()
                    err = x - lam - (v-1).log()
                assert abs(err) < (1+2*eps*v/(v-1)**2).log()
                pairs += 1
    print(low, "cross-checks by integration by parts,", pairs, "step and error checks")


def beta_moment(a, b, p):
    result = fmpq(1)
    for i in range(p):
        result *= (a+i)/(a+b+i)
    return result


def operator_checks():
    tests = 0
    for a in map(fmpq, (1, 2, 3, 11)):
        a /= 2
        for b in (fmpq(1, 4), fmpq(1), fmpq(4, 3), fmpq(3), fmpq(7, 2)):
            for k in range(1, 9):
                if k < b:
                    continue
                for p in range(16):
                    coeff = fmpq(1)
                    for i in range(k):
                        coeff *= 1+p/(a+i)
                    value = coeff * beta_moment(a+b, k-b, p)
                    assert value * beta_moment(a, b, p) == 1
                    tests += 1
    print(tests, "exact checks of D and I on monomials")


def midpoint_check(n):
    """Log-derivative expansion from the leading binary lift, exactly."""
    m = n-1
    H = cofactors(n, 0)
    y = fmpq(1, 2)
    C = m+4
    for j in range(m+1):
        c = H[j, 0]
        b = j*(m-j)
        delta = m-2*j

        def coeff(i):
            if i > b:
                return fmpq_poly()
            # coefficients in powers of 1/(2T) after the leading term
            return fmpq_poly([p[b-i] for p in c])*2**i

        p = [coeff(i) for i in range(5)]
        a = [f(y) for f in p]
        v = [f.derivative()(y) for f in p]
        J = []
        for k in range(5):
            J.append((v[k]-sum(a[k-i]*J[i] for i in range(k)))/a[0])
        expected = [2*delta, 0, -16*b*delta, -32*b*delta*C,
                    -16*b*delta*(3*C*C+6*delta*delta-9*b+15)]
        assert J == expected, (n, j, J, expected)
    return m+1


def basis(d):
    """Return Lagrange polynomials at 0,...,d, multiplied by d!."""
    X = fmpz_poly([0, 1])
    p = fmpz_poly([1])
    for k in range(d+1):
        p *= X-k
    return [(-1)**(d-i)*comb(d, i)*(p//(X-i)) for i in range(d+1)]


def pell_check(n, j):
    """Independent interpolation of two midpoint determinants and slopes.

    h=2T. Multiply the distinguished row by 2^m throughout.
    Coefficients of z count common rows lifted to one, by multilinearity.
    """
    m = n-1
    l = m-2*j-1
    assert m*m-3*l*l == 1 and l > 0
    deg = [k*(m-k) for k in (j, j+1)]
    # Full degree bound from summing the common derivative orders.
    R = m*(m-1)//2
    P = basis(m)
    Q = basis(R)
    last = [[2**(m-c) for c in range(n)], [c*2**(m-c+1) for c in range(n)]]
    zero = [[factorial(c) if c == i else 0 for c in range(n)] for i in range(m)]
    poly = [[fmpz_poly(), fmpz_poly()] for _ in range(2)]
    for h in range(R+1):
        lifted = [[sum(comb(i, a)*factorial(c)//factorial(c-a)*(-h)**(i-a)
                        for a in range(min(i, c)+1)) for c in range(n)] for i in range(m)]
        totals = [[0, 0] for _ in range(2)]
        for z in range(m+1):
            rows = [[x+z*y for x, y in zip(a, b)] for a, b in zip(zero, lifted)]
            for k in range(2):
                val = fmpz_mat(rows+[last[k]]).det()
                for e in range(2):
                    totals[e][k] += val*P[z][j+e]
        for e in range(2):
            for k in range(2):
                poly[e][k] += Q[h]*totals[e][k]
    # Both interpolations have the same normalization, which cancels.
    for e, (f, g) in enumerate(poly):
        assert f.degree() == deg[e] and g.degree() <= deg[e]
    (a, b), (c, d) = poly
    f, g = a*c, b*c-a*d
    R = sum(deg)
    t = g-4*f
    assert t.degree() == R-4
    K = j*(m-j)*(m-2*j)
    assert t[R-4] == -528*K*l*f[R]
    print(n, "midpoint correction at labels", j, j+1, "is", 66*K, "in powers of 1/h")


def peak_parameters(n, r):
    gamma = 2*arb(r*(n-1-r)).sqrt()
    zc = ((gamma+arb(n*(n-2)).sqrt())/(n-2*r)).log()
    c, t = zc.cosh(), zc.sinh()
    J, F = gamma*c, c/t
    alpha = (J-1)/F
    rho = 1/(t*(c-1/gamma))
    return J, F, alpha, rho


def peak_example(n, r):
    """Locate the unique critical point by opposite certified signs."""
    J, F, alpha, rho = peak_parameters(n, r)

    def eval_at(x):
        s = (J+x)*F
        if n == 2*r+1:
            p, q = probe(n, r, s)
        else:
            _, p, q = kummer(n, r, s/n)
        return q, (F-s*p)*2*alpha**2/rho

    lo, hi = arb(0), arb(2)
    assert eval_at(lo)[0] > 0 and eval_at(hi)[0] < 0, (n, r)
    for _ in range(95):
        c = (lo+hi)/2
        v, _ = eval_at(c)
        if v > 0:
            lo = c
        else:
            assert v < 0, (n, r, v)
            hi = c
    interval = lo.union(hi)
    v, h = eval_at(interval)
    return interval, h, v


def peak_table():
    """The two scaled errors. Check rounding in balls before printing."""
    lines = []
    old = ctx.prec
    ctx.prec = 480
    for r in (8, 32, 128):
        for n in (2*r+1, 4*r, r*r):
            x, h, v = peak_example(n, r)
            assert v.contains(0)
            a, b = (f"{float(z):.6f}" for z in (x, h))
            assert abs(x-arb(a)) < arb("0.0000005")
            assert abs(h-arb(b)) < arb("0.0000005")
            lines.append(f"{r} & {n} & {a} & {b} " + r"\\")
    ctx.prec = old
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", action="store_true")
    args = parser.parse_args()
    ctx.prec = 260
    if args.figure:
        print(figure()[0])
        return
    finite()
    beta_checks()
    operator_checks()
    print(sum(midpoint_check(n) for n in range(2, 14)), "exact midpoint expansions")
    pell_check(8, 1)
    pell_check(27, 5)
    curves, size = figure()
    text = (Path(__file__).resolve().parents[1] / "paper" / "winding-averages.tex").read_text(encoding="utf-8")
    assert curves in text, "TikZ data in the paper differ from --figure"
    print(size, "matched TikZ samples")
    assert peak_table() in text, "peak table mismatch"
    print("9 certified peak comparisons")


if __name__ == "__main__":
    main()
