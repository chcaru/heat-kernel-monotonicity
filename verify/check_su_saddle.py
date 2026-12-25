"""Independent checks for A moving angle and large winding numbers on SU(n).

Needs python-flint 0.9.0 and SymPy 1.14.0. Run from the repository root.
The expansion check uses the unperturbed contour. The numerical checks
use the original Gaussian determinant, with interval tails on both lifts
and winding aliases. Newton iteration only suggests bracket centers.
"""

from math import factorial

import sympy as sy
from flint import arb, ctx

from check_su_motion import signs
from edge_fourier import coefficient, euler, tables


def identities():
    r, D, z, c, j = sy.symbols("r D z c j", positive=True)
    delta = 1 - 2 * r
    a = delta / (1 - r) ** 2
    b = (1 - r) * ((1 - r) ** 3 + r**3) / delta**2
    A = -sy.I / sy.sqrt(a)
    k = 1 / ((r + D) * (1 - r - D))
    f = sy.log(-(1 + r * z) / ((1 - r) * z)) - (z + 1) / (1 - r)
    equations = [
        f.subs(z, -1),
        f.diff(z).subs(z, -1),
        f.diff(z, 2).subs(z, -1) - a,
        f.diff(z, 3).subs(z, -1) / (6 * a**2) - b / 3,
    ]
    # V0=-1 + A*w + u*w^2 on the unperturbed Gaussian path.
    # At fixed j the angle-dependent correction comes from the quadratic
    # mark, its linear term paired with the log Jacobian interaction,
    # and half the variance of its linear term.
    u = b / 3
    marked = sy.log((1 - D + r * z) / (D - r * z))
    h1 = A * marked.diff(z).subs(z, -1)
    h2 = (u * marked.diff(z) + A**2 * marked.diff(z, 2) / 2).subs(z, -1)
    mark = j * (h2 + 2 * u / A * h1) + h1**2 / 2
    equations += [
        h1**2 + r**2 / a * k**2,
        mark - (j * (r * b * k + r * r / (2 * a) * k.diff(D)) - r * r / (2 * a) * k**2),
        (r * r / (2 * a)).diff(r) - r * b,
        (mark.diff(D, r).subs(D, delta / 2) / 32 - 2 * j * r * b + 4 * r**2 / a),
        (
            (-k.diff(r) / delta).diff(r)
            + k**2 * (4 * D / delta**2 + 2 * k * (delta - 2 * D) ** 2 / delta)
        ),
    ]
    # The saddle coordinate and derivative of its cost.
    dc = sy.sqrt(1 - 4 / c)
    rc = (1 - dc) / 2
    cost = c * dc / 2 - sy.log((1 - rc) / rc)
    equations += [rc.diff(c) + 1 / (dc * c**2), cost.diff(c) - dc / 2]
    for v in equations:
        assert sy.simplify(v) == 0, v
    print("exact identities", len(equations), flush=True)


def check(n, d):
    m = n - 1
    ctx.prec = 20 * n + 256
    r = arb(1) / d
    p0 = arb(1) / 2 - r
    c = 1 / (r * (1 - r))
    t = c * m / 2
    a = (1 - 2 * r) / (1 - r) ** 2
    b = (1 - r) * ((1 - r) ** 3 + r**3) / (1 - 2 * r) ** 2
    tilt = {3: 1, 4: 1, 8: arb(3) / 4, 32: arb(1) / 3}[d]
    tab = tables(n, t, tilt=tilt)
    half = arb(1) / 2
    counts = [0, 0]
    last = arb(0)
    roots = []
    for j in range(1, 4):
        p = arb(j) / m
        pred = p0 + 2 * r * b * p - 4 * r * r / (a * m)

        def at(x):
            row = euler(coefficient(n, t, x, j, tab), t)
            h = (row[3] * row[1] - row[0] * row[4]) / (2 * t * row[0] ** 2)
            f, g = signs(row, 2)
            assert f > 0 and g > 0, (n, j, d, x.str(8), f.str(6), g.str(6))
            slope = -f / (2 * t * row[0] ** 3)
            return h, slope

        x = min(pred.mid(), half)
        for _ in range(12):
            h, hd = at(x)
            new = x - (h / hd).mid()
            if abs(new - x) < arb(2) ** -75:
                break
            x = new.mid()
        e = arb(2) ** -60
        assert at(x - e)[0] > 0 and at(x + e)[0] < 0
        root = (x - e).union(x + e)
        assert root > last and root < half and root > p
        assert abs(root - pred) < 32 * r * p * p
        last = root
        roots.append((root, pred))
        for idx in range(7):
            h, hd = at(half if idx == 6 else p + (half - p) * idx / 6)
            counts[0] += 1
            if idx == 0:
                assert h > 0
            if idx == 6:
                assert h < 0
    # Check the leading term of the adjacent winding ratio in the
    # moving angle at fixed j. The tilt in the tables is held fixed.
    cost = c * (half - r) - ((1 - r) / r).log()
    for D in (arb(1) / 4, half):
        raw = [coefficient(n, t, D, j, tab, 0)[0, 0] for j in range(4)]
        for j in range(3):
            x = (raw[j] / raw[j + 1]).log() + (1 - tilt) * t
            lead = (
                m * cost
                + (j + half) * (m * a / (r * r)).log()
                - arb(factorial(j)).log()
                + half * (2 * arb.pi()).log()
                - ((1 - D - r) / (r + D)).log()
            )
            assert abs(x - lead) < arb(150) * (j + 1) ** 2 / m, (n, d, j, x - lead)
            counts[1] += 1
    return roots, counts


def main():
    identities()
    grid = ratios = brackets = 0
    for n in (12, 20, 32, 48, 64):
        for d in (3, 4, 8, 32):
            row, ct = check(n, d)
            grid += ct[0]
            ratios += ct[1]
            brackets += len(row)
            print(n, d, *(v.str(11) for v, p in row), flush=True)
    print("roots", brackets, "time tests", grid, "ratios", ratios)


if __name__ == "__main__":
    main()
