"""Test the nonregular cases of the short-time proof by Weyl series.

These test points retain resonances, develop new ones, have several
shortest lifts, or approach them at different rates. See price-short.tex.
Run from the repository root. Python 3.12, python-flint, mpmath.
"""
from itertools import combinations
from math import factorial

from flint import acb, acb_mat, arb, ctx
from check_radial_values import characters

ctx.prec = 720
PI = arb.pi()
ZERO = arb(0)
ONE = arb(1)


def spectral(cut, x, quotient):
    """Eigenangles in units of pi. With quotient=True retain even size."""
    L, terms, tail = cut
    assert sum(x).contains(0)
    h = [acb(1)] + [acb(0)] * (L+len(x))
    for u in x:
        z = acb(u).exp_pi_i()
        for k in range(1, len(h)):
            h[k] += z*h[k-1]
    total = acb(0)
    for indices, weight in terms:
        l = len(indices)
        if quotient and (sum(indices)+l*(l-1)//2) % 2:
            continue
        if not l:
            total += weight
        elif l == 1:
            total += weight*h[indices[0]]
        else:
            jacobi = [[h[v+j] if v+j >= 0 else 0 for j in range(l)]
                      for v in indices]
            total += weight*acb_mat(jacobi).det()
    assert total.imag.contains(0)
    val = total.real + arb(0, tail)
    assert val > 0
    return val.log()


def pair(cut, x, y, quotient=False):
    n = len(x)
    zero = [ZERO]*n
    u = [a+b for a, b in zip(x, y)]
    v = [a-b for a, b in zip(x, y)]
    z, a, b, c, d = (spectral(cut, p, quotient) for p in (zero, x, y, u, v))
    gap = z+(c+d)/2-a-b
    denom = PI**4*sum(r*r for r in x)*sum(r*r for r in y)
    assert gap > denom/(320 if n == 3 else 480)
    return gap


def log_amp(x):
    """Evaluate exactly at a rational collision by supplying exact dyadics."""
    val = ZERO
    for i, j in combinations(range(len(x)), 2):
        u = abs((x[i]-x[j])/2)
        if u == 0 or u == 1:
            continue
        assert 0 < u < 1
        val += (PI*u/u.sin_pi()).log()
    return val


def reference(x, y):
    return ((log_amp([a+b for a, b in zip(x, y)])
             + log_amp([a-b for a, b in zip(x, y)]))/2
            - log_amp(x) - log_amp(y))


def rank_two():
    # X has one resonant root. The resonance persists at both targets.
    # At the last third of a turn the targets become central, with one
    # additional resonant positive root at each of them.
    x = [ONE, ZERO, -ONE]
    y = [ONE/8, -ONE/4, ONE/8]
    z = [ONE/3, -2*ONE/3, ONE/3]
    ref = reference(x, y)
    errs, extra = [], []
    for l in (4, 8, 16, 32):
        t = ONE/l
        cut = characters(3, t, arb("1e-118"))
        a = pair(cut, x, y)
        b = pair(cut, x, z)
        errs.append(abs(a-ref))
        extra.append(b)
        for eps in [t**2, t, t.sqrt()]:
            xp = [ONE-eps, ZERO, -ONE+eps]
            yp = [z[0]-eps/4, z[1]+eps/2, z[2]-eps/4]
            pair(cut, xp, yp)
        print(f"SU(3) t=1/{l} {len(cut[1])} irreps,",
              "persistent", a.str(13), "extra", b.str(13),
              "persistent error", errs[-1].str(8), flush=True)
    assert all(a > b for a, b in zip(errs, errs[1:]))
    assert all(a < b for a, b in zip(extra, extra[1:]))
    assert abs(extra[-1]-extra[-2]-arb(2).log()) < arb(".03")
    assert abs(extra[-1]-(16*32/PI**2).log()) < arb("1.6e-5")
    print("SU(3) persistent limit", ref.str(14))


def quotient():
    # SU(4)/{+I,-I} at two minimizing logarithms +/-X. The Y displacement
    # is perpendicular to both, and both lifts still minimize at X+/-Y.
    x = [ONE/2, ONE/2, -ONE/2, -ONE/2]
    y = [ONE/8, -ONE/8, ONE/16, -ONE/16]
    ref = reference(x, y)
    for l in [4, 8]:
        t = ONE/l
        cut = characters(4, t, arb("1e-48"))
        a = pair(cut, x, y, True)
        assert abs(a-ref) < arb("1e-7")
        xp = [(1-t*t)*v for v in x]
        pair(cut, xp, y, True)
        print(f"SU(4)/C2 t=1/{l}, {len(cut[1])} irreps before projection,",
              "multiple-lift error", abs(a-ref).str(10), flush=True)


def grassmann():
    # A direct test of the Grassmannian volume quotient at two ranks.
    for n, k in [(4, 1), (5, 2)]:
        x = [ONE]*k + [-ONE]*k + [ZERO]*(n-2*k)
        y = [1-2*k*ONE/n]*(2*k) + [-2*k*ONE/n]*(n-2*k)
        errs = []
        for l in (4, 8):
            t = ONE/l
            cut = characters(n, t, arb("1e-52"))
            gap = pair(cut, x, y)
            leading = k*(n-2*k)*(32/(PI**2*t)).log()
            leading += sum((arb(factorial(k+j))/factorial(n-k+j)).log()
                           for j in range(k))
            errs.append(abs(gap-leading))
            print(f"SU({n}) k={k} t=1/{l} {len(cut[1])} irreps,",
                  "gap", gap.str(13), "leading error", errs[-1].str(9), flush=True)
        assert errs[1] < errs[0] and errs[1] < arb(".2")


if __name__ == "__main__":
    rank_two()
    quotient()
    grassmann()
