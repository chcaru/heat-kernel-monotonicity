"""Second interval implementation for both sign sweeps in su-n-heat-kernel.

Run from the pair root with python verify/recheck_su_panels.py --jobs 4.
No output of the first implementation is imported. Only proposed K, N,
2*rho and bracket locations are read from the tables. All inequalities
are checked again. This reuses the paper's analytic estimates and FLINT.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
import re

from flint import acb, acb_mat, arb, arb_poly, ctx

ROOT = Path(__file__).resolve().parents[1]


def require(x, *why):
    if not x:
        raise ArithmeticError(why)


def real(q):
    return arb(q.numerator) / q.denominator


def parameters(mode, n):
    data = (ROOT / "results" / f"su-{mode}.md").read_text(encoding="utf-8")
    a = b = None
    if mode == "edge":
        line, = re.findall(rf"^\| {n} \| \d+,.*$", data, re.M)
        parts = re.findall(r"(\d+), (\d+), (\d+), \d+", line)
        grid = [n] + [(n - 1)*k for k in [2, 3, 4, 6, 10, 16, 24] if k <= 6 or n <= 10]
    else:
        line, = re.findall(rf"^ *{n} +\d+/\d+/.*$", data, re.M)
        parts = re.findall(r"(\d+)/(\d+)/(\d+)/\d+", line)
        if n >= 18:
            grid = [n, F(3*n, 2), F(9*n, 4)]
        else:
            grid = [n*k for k in [1, 2, 3, 5, 7, 9, 11]]
        if 5 <= n <= 17:
            paper = (ROOT / "paper/su-center-sections.tex").read_text(encoding="utf-8")
            key, = re.findall(rf"\b{n}\s*&\s*(\d{{9,11}})\b", paper)
            a = F(int(key) - 1, 10**8)
            b = a + F(3, 10**8)
            require(n < a < b < 11*n and 3*a > n*n)
            grid = sorted([*grid, a, b])
    cells = []
    for l, u in zip(grid, grid[1:]):
        if l == a:
            require(u == b)
            continue
        sign = -1 if n == 4 or (b is not None and l >= b) else 1
        cells.append((real(l), real(u), sign))
    require(len(cells) == len(parts) and len(cells) > 0, n, cells, parts)
    return [(l, u, s, *map(int, row)) for (l, u, s), row in zip(cells, parts)], a, b


def matrix(k, n, t, center, jets):
    # Direct Taylor recursion in the row order by differentiating
    # (k+s)^r exp(-T k^2-2Tk s) in s.
    rmax = n+3 if jets else n+1 if center else n-1
    jmax = n+3 if jets else n-1 if center else n-2
    start = (-k*k*t).exp()
    rows = [[start * k**r for r in range(rmax + 1)]]
    f = -2*k*t
    for j in range(1, jmax + 1):
        p = rows[-1]
        rows.append([(r*p[r-1] + f*v)/j for r, v in enumerate(p)])
    if not center:
        m = n-1
        d = arb(1)/m
        x = k-d
        h = m * arb.pi() * d.cos_pi()/d.sin_pi()
        scale = (-t*x*x).exp()
        rows.append([scale * ((h-2*k*t)*x**r + (r*x**(r-1) if r else 0)) for r in range(n)])
    return acb_mat(rows)


def determinants(n, t, K, center, jets=False):
    # Half-step circular Fourier grid. The determinant has bandwidth n*K,
    # so no other frequency survives after multiplication by z.
    size = 4*((n*K + 7)//4)  # avoid exact imaginary roots in the shifted grid
    terms = [matrix(k, n, t, center, jets) for k in range(-K, K+1)]
    acc = [arb(0) for _ in range(7 if jets else 2 if center else 1)]
    labels = list(range(n))
    if jets:
        double = []
        for i, j in combinations_with_replacement(labels, 2):
            cols = labels.copy()
            cols[i] += 2
            cols[j] += 2
            if len(set(cols)) == n:
                double.append((1 if i == j else 2, cols))
    for h in range((size+1)//2):
        arg = arb(2*h+1)/size
        z = acb(arg.cos_pi(), arg.sin_pi())
        # Laurent evaluation by Horner's rule, including negative powers.
        base = terms[-1]
        for v in reversed(terms[:-1]):
            base = z*base + v
        base = (z.conjugate()**K)*base
        weight = z * (1 if 2*h+1 == size else 2)

        def minor(rows=labels, cols=labels):
            A = acb_mat(n, n, [base[i, j] for i in rows for j in cols])
            return (weight * A.det()).real

        if center:
            acc[0] += minor()
            for r in [n-1, n-2]:
                c = labels.copy()
                c[r] += 2
                acc[1] -= minor(cols=c)
            if jets:
                for mult, cols in double:
                    acc[2] += mult * minor(cols=cols)
                for j in range(1, 5):
                    acc[j+2] += minor(rows=labels[:-1] + [n-1+j])
        else:
            acc[0] += (weight * base.det()).real
    factor = (-1)**(n-1) if center else (n-1)**(n-1)
    return [x * factor / size for x in acc]


def ell(n, t):
    return (n*n-1) * (arb(1)/2 - n*arb.pi()**2/(12*t)) + t/n


def errors(n, l, u, K, center, jets=False):
    h = K+1
    d = n+3 if jets else n+1 if center else n-1
    y = 2*l*h*h
    require(K >= 2 and l >= n and u > l and y >= 10*d)
    factor = (arb(d+1).sqrt() if center else arb(n))
    U = 4*factor * y**d / factorial(d) * (d*d/y - y/2).exp()
    W = 2*K+1+U
    if center:
        e = n*U*W**(n-1)
        if jets:
            return [e, (n+1)*e/l, 2*n*e*((n+3)/(2*l))**2,
                    *(e*(2*u)**i for i in range(1, 5))]
        bound = u/n + (n*n-1)*(arb(1)/2 + n*arb.pi()**2/(12*l))
        return e*(bound+n+1)
    C = n*(n*d + 2*u)
    V = 4*C*(h+1)**n * (-l*(h-arb(1)/d)**2).exp()
    L = C*(2*K+1)*h**n + V
    return d**d * (d*U*L*W**(d-1)+V*W**d)


def crossing(n, left, right):
    l, u = real(left), real(right)
    T = l.union(u)
    raw = determinants(n, T, 5, True, True)
    radii = errors(n, l, u, 5, True, True)
    p, dp, ddp, *f = [x + arb(0, e.upper()) for x, e in zip(raw, radii, strict=True)]
    require(p > 0, "transition determinant", n)
    ep = arb(1)/n + arb.pi()**2*n*(n*n-1)/(12*T*T)
    slope = ep*p + (1+ell(n, T))*dp + T*ddp
    # Compute derivatives of log J by series division J'/J.
    f = [p] + [(-1)**i*v for i, v in enumerate(f, 1)]
    g = []
    for j in range(4):
        g.append(((j+1)*f[j+1] - sum(g[i]*f[j-i] for i in range(j)))/p)
    cubic = 2*g[2]
    quartic = 6*g[3] + 2*(n-1)*arb.pi()**4/15
    require(slope < 0 and cubic < 0 and quartic > 0, "jet", n, slope, cubic, quartic)
    return [x.str(7) for x in (slope, cubic, quartic)]


def positive(B, degree, depth=0):
    # For t >= 0 check the polynomial B(t) = (1+t)^degree *
    # (P((t-1)/(1+t)) - delta). Strict positive coefficients
    # certify the sign, including the limiting endpoint. Otherwise
    # split [1,infinity] and [0,1] by t=1+u and t=1/(1+u).
    c = [B[j] for j in range(degree+1)]
    require(c[0] > 0 and c[-1] > 0 and depth < 36, "sign", c[0], c[-1], depth)
    if all(v > 0 for v in c):
        return 1
    shift = arb_poly([1, 1])
    return (positive(B(shift), degree, depth+1)
            + positive(arb_poly(c[::-1])(shift), degree, depth+1))


def panel(n, center, l, u, sign, K, N0, r):
    c, h, rho = (l+u)/2, (u-l)/2, arb(r)/2
    a, b = h*(rho+1/rho)/2, h*(rho-1/rho)/2
    require(rho > 1 and a < c)
    v = (1 + b*b/((c-a)*(c+a))).sqrt()
    extra = v*n*n if center else 2*n*(c+a)/(c-a).sqrt()
    # Degree N0+2 at the roots of T_{N0+3}. After reduction
    # modulo 2*(N0+3) cosine modes alias up to sign or vanish.
    # The same geometric error bound therefore applies.
    m = N0+3
    M = extra*(v*n*n/(n*n-1))**(arb(n*n-1)/2)
    tail = 4*M/(rho-1) * rho**(1-m)
    drop = errors(n, l, u, K, center)
    cos = [(arb(i)/(2*m)).cos_pi() for i in range(4*m)]
    samples = []
    for i in range(1, 2*m, 2):
        t = c+h*cos[i]
        p, *rest = determinants(n, t, K, center)
        value = (ell(n, t)*p + t*rest[0]) if center else p
        ball = sign*value + arb(0, drop.upper())
        require(ball > 0, "sample", n, i, ball)
        samples.append(ball)
    co = [sum(samples)/m]
    for j in range(1, m):
        co.append(2*sum(y*cos[((2*i+1)*j) % (4*m)] for i, y in enumerate(samples))/m)
    # Accumulate the midpoint polynomial directly in homogenized
    # Chebyshev form. All conversions still use ball arithmetic.
    with ctx.workprec(ctx.prec + 6*m):
        delta = tail + sum(x.rad() for x in co)
        x, y = arb_poly([-1, 1]), arb_poly([1, 1])
        prev, cur = arb_poly([1]), x
        B = prev*(co[0].mid()-delta)
        for coeff in co[1:]:
            B = y*B + cur*coeff.mid()
            prev, cur = cur, 2*x*cur - y*y*prev
        return m, positive(B, m-1)


def run(task):
    mode, n = task
    center = mode == "center"
    ctx.prec = 96 + (320+12*n if center and n <= 17 else 192 + (4 if center else 8)*n)
    cells, a, b = parameters(mode, n)
    jet = crossing(n, a, b) if a is not None else []
    certified = [panel(n, center, *args) for args in cells]
    return mode, n, len(cells), sum(z[0] for z in certified), sum(z[1] for z in certified), jet


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--which", choices=["edge", "center", "both"], default="both")
    ap.add_argument("degrees", nargs="*", type=int)
    args = ap.parse_args()
    tasks = [(mode, n) for n in range(48, 3, -1) for mode in ("center", "edge")
             if (n > 4 or mode == "center") and args.which in (mode, "both")
             and (not args.degrees or n in args.degrees)]
    require(tasks and args.jobs >= 1 and (not args.degrees or
            set(args.degrees) == {n for _, n in tasks}), "invalid selection")
    print("mode degree panels nodes leaves [G-prime, cubic, quartic]", flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        records = []
        for result in pool.map(run, tasks):
            print(*result, flush=True)
            records.append(result)
    for mode in ["center", "edge"]:
        sub = [z for z in records if z[0] == mode]
        if sub:
            totals = [sum(x[j] for x in sub) for j in range(2, 5)]
            print(mode, len(sub), "degrees,", *totals, "counts,", sum(bool(z[-1]) for z in sub), "jets")
    print("Passed all selected closed panels and brackets.")


if __name__ == "__main__":
    main()
