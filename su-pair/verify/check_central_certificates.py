"""Cross-check the central certificates for degrees five through thirteen.

This reads the submitted Lean data as text. It runs no Lean code. The
power series computation uses a formal variable for lift weights and
ordinary polynomial interpolation in T, with no modular elimination or
bounds on the sizes of the integer coefficients. The tests of the
inequalities use Arb and exact polynomials. See Appendix D of paper 02
for the analytic estimates these checks still require.
"""
from __future__ import annotations

import argparse
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path
import re

from flint import arb, ctx, fmpz_poly as Poly, fmpz_series as Series


ROOT = Path(__file__).resolve().parents[1] / "lean" / "ClassicalGroups"
JETS = (0, 3, 4)
DEGREES = tuple(range(5, 14))
BASE = 14


def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def odd(q):
    f = factorial(q)
    return f // (f & -f)


def read(n):
    path = ROOT / f"Degree{n:02}.lean"
    text = path.read_text(encoding="utf-8")
    plan = re.search(r"def plan : Plan := ⟨(\d+),\d+,(\d+),\d+,\d+⟩", text)
    m, radius = map(int, plan.groups())
    check(m == n-1 and radius in (27, 29, 31), path, m, radius)
    brackets = (ROOT / ("Endpoints09.lean" if n <= 9 else "Endpoints13.lean"))
    block = brackets.read_text(encoding="utf-8").split(f"namespace Degree{n}\n")[1]
    block = block.split("end Degree")[0]
    weights = tuple(map(int, re.search(r"⟨(\d+),(\d+),(\d+),(\d+),", block).groups()))
    ends = tuple(map(int, re.search(r"Bounds.test dataset (\d+) (\d+) =", block).groups()))
    w = {h: prod(odd(i) for i in range(m)) * odd(m+h) for h in JETS}
    check(weights == (m, *w.values()), path, "denominators")
    rows = {}
    for h in JETS:
        match = re.search(rf"def jet{h} : Rows := (\[.*?\]\])", text, re.S)
        ps = json.loads(match[1])
        check(len(ps) == (radius+1)//2, path, h, "shell count")
        for p in ps:
            check(all(type(x) is int for x in p), path, h, "noninteger")
            check(len(p) <= m*n//2+h+1, path, h, "degree")
        rows[h] = ps
    return radius, rows, w, ends


def horner(p, x):
    y = 0
    for c in reversed(p):
        y = y*x+c
    return y


def determinants(n, radius, t):
    # Record a lift k by Y^(14*k^2-k). The coefficient at 14*S-1
    # has odd energy E and sum 1+14*(E-S). For E != S this violates
    # (sum k)^2 <= n*E. For E >= S+2 the ratio (1+14*(E-S))^2/E
    # increases, so the first such E suffices.
    check((2*BASE-1)**2 > n*(radius+2), "lift separation")
    ctx.cap = cap = BASE*radius
    m = n-1
    orders = (*range(n), m+3, m+4)
    shifts = range(-isqrt(radius), isqrt(radius)+1)
    exp = {}
    for k in shifts:
        exp[k] = [1]
        for j in range(1, m+5):
            a, b = divmod(exp[k][-1]*(-2*k*t), j)
            check(b == 0, "nonintegral exponential coefficient")
            exp[k].append(a)

    def entry(q, r):
        a = [0]*cap
        for k in shifts:
            a[BASE*k*k-k] = sum(comb(r, i)*k**(r-i)*exp[k][q-i]
                                for i in range(min(q, r)+1))
        return Series(a)

    # Transpose so elimination treats the three possible final rows
    # simultaneously. The leading m-by-m block starts at the identity.
    matrix = [[entry(q, r) for q in orders] for r in range(n)]
    prefactor = Series([1])
    for i in range(m):
        pivot = matrix[i][i]
        check(pivot[0] == 1, "nonunit", i)
        prefactor *= pivot
        inverse = 1/pivot
        row = [z*inverse for z in matrix[i][i+1:]]
        for j in range(i+1, n):
            u = matrix[j][i]
            for r, z in enumerate(row, i+1):
                matrix[j][r] -= u*z
    return {h: prefactor * matrix[m][m+i] for i, h in enumerate(JETS)}


def interpolate(n, radius, rows, w):
    # The total degree in t is at most the sum of the Taylor orders.
    # A multiple of every prime up to m+4 in 2*t clears all factorials.
    degree = (n-1)*n//2+4
    step = prod(p for p in (3, 5, 7, 11, 13) if p <= n+3)
    tests = 0
    for j in range(degree+1):
        t = step*(j-degree//2)
        data = determinants(n, radius, t)
        for h in JETS:
            check(data[h].prec == BASE*radius, n, h, "series precision")
            for i, p in enumerate(rows[h]):
                s = 2*i+1
                a = int(data[h][BASE*s-1])*w[h]
                check(a == horner(p, t), n, h, s, t, "coefficient mismatch")
                tests += 1
    return degree+1, tests


def half_line(n, rows, w):
    # V=nG-(T-n)G'. Put x=T-n. Keep every exponential mode,
    # and round the final x-coefficients down in units of 2^-800.
    x = Poly([0, 1])
    t = x+n
    pi2 = arb.pi()**2
    scale = 2**800
    polynomials = []
    for j, row in enumerate(rows[0]):
        p = Poly(row)(t)

        def with_pi(c):
            # Compute the polynomial part after multiplying by 12*n.
            drift = 6*n*(n*n-1)*t - n*n*(n*n-1)*c - 12*(n-1)*t*t
            g = drift*p + 12*n*t*t*(p.derivative()-2*j*p)
            return n*g-x*(g.derivative()-2*j*g)

        v = with_pi(0)
        slope = with_pi(1)-v
        factor = arb(-2*j*n).exp()*(scale*(-1)**(n-1))/(12*n*w[0])
        lower = []
        for i in range(max(v.degree(), slope.degree())+1):
            ball = (v[i] + slope[i]*pi2)*factor
            low = ball.lower().floor().unique_fmpz()
            check(low is not None, n, j, i, "lower bound")
            lower.append(int(low))
        if j == 0:
            lower[0] -= scale//2
        polynomials.append(Poly(lower))

    # For b the largest index, take a derivative after multiplying
    # the exponential sum by exp(2*b*x). Positivity of the derivative
    # and the boundary value suffices. Each step lowers degree at b.
    tests = 0
    while polynomials:
        b = len(polynomials)-1
        for _ in range(polynomials[-1].degree()+1):
            check(sum(p[0] for p in polynomials) >= 0, n, b, tests, "boundary value")
            polynomials = [p.derivative()+2*(b-j)*p for j, p in enumerate(polynomials)]
            tests += 1
        check(not polynomials.pop(), n, b, "last mode")
    return tests


def tail(n, radius):
    # The normalized tail estimate at T=n. Its exponential rate
    # for T >= n is at most -1, and T^k*exp(n-T) <= n^k for k<=3.
    check(2*(radius+1) >= 6 and n >= 5, "tail rate")
    exp_at_n = (arb(2*n)+arb(1)/20-(arb(2*n)/3-arb(21)/20)*(radius+1))
    c = factorial(n)*7**(n*(n-1)//2+4)
    check(c*exp_at_n.exp() < arb("1e-11"), n, "analytic tail")
    # Majorize |L| and |L'| coefficientwise at n using pi^2 < 10.
    # The Cauchy losses for derivatives one and two are 64 and 8192.
    drift = arb(n*n-1)*n/2+n*(n*n-1)*arb(10)/12+n*n
    drift_prime = arb(n*n-1)/2+2*n
    loss = n*drift+n*drift_prime+64*(n**3+n*(2*n+drift))+8192*n**3
    check(loss < 10**10, n, "error in V")


def bracket(n, rows, w, ends):
    m = n-1
    a, b = ends
    scale = 10**8
    check(n*scale < a < b <= 128*scale and n*n*scale < 3*a, n, a, b)
    x = arb(a+b, b-a)/(2*scale)
    pi2 = arb.pi()**2
    tiny = arb(0, "1e-11")

    def jet(y, h, derivative=False):
        v = (-2*y).exp()
        s = 0
        for j, p in reversed(list(enumerate(rows[h]))):
            if derivative:
                p = [(i+1)*c-2*j*q for i, (q, c) in enumerate(zip(p, p[1:]+[0]))]
            s = s*v + horner(p, y)
        return s*((-1)**m)/w[h] + (64 if derivative else 1)*tiny

    def gradient(y):
        drift = (n*n-1)*y/2 - n*(n*n-1)*pi2/12 - m*y*y/n
        return drift*jet(y, 0) + y**2*jet(y, 0, True)

    check(gradient(arb(a)/scale) > 0 and gradient(arb(b)/scale) < 0, n, "end signs")
    # These two expressions recover the jets at the critical time,
    # using the vanishing first and second spatial derivatives there.
    q = 2*x/n
    u = m*(q-pi2/3)
    h = jet(x, 0)
    j3 = 6*jet(x, 3)+(q**3+3*q*u)*h
    j4 = 24*jet(x, 4)-(q**4+6*q*q*u+3*u*u-2*m*pi2*pi2/15)*h+4*q*j3
    check(j3 < 0 and j4 > 0, n, "spatial signs")


def late(n):
    # Bound the adverse contribution after factoring out exp(-n*t).
    b = arb(986)/100
    v = 1 if n <= 7 else 3
    d = n//4+1
    q = [comb(n, i)**2 * (-b*i*(n-i)*(n+1)/n**2+v*min(i, n-i)).exp()
         for i in range(1, n)]
    check(all(0 < a < 1 for a in q), n, "geometric factors")
    removed = 1+q[0]+q[-1] if n <= 7 else 0
    bound = n*d*(b-v*d).exp()*(1/prod(1-a for a in q)-removed)
    c = arb(28 if n <= 7 else 60)/100
    check(bound < c*n**3, n, "late bound")
    check(c*n < (arb(n*n-1)/n)*(2*arb.pi()/n).cos(), n, "leading term")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, choices=DEGREES, help="only this degree")
    args = parser.parse_args()
    ctx.prec = 1024
    sizes = (args.degree,) if args.degree else DEGREES
    comparisons = derivatives = 0
    for n in sizes:
        radius, rows, w, ends = read(n)
        tail(n, radius)
        bracket(n, rows, w, ends)
        late(n)
        count = half_line(n, rows, w)
        samples, total = interpolate(n, radius, rows, w)
        comparisons += total
        derivatives += count
        print(f"n={n}: {samples} points, {total} exact comparisons, {count} boundary tests, "
              "endpoints, jets, tail and late bound passed", flush=True)
    print(f"{3*len(sizes)} tables, {comparisons} exact comparisons and "
          f"{derivatives} boundary tests passed.")


if __name__ == "__main__":
    main()
