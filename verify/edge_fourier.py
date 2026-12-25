"""Evaluate one-free-turn determinants at isolated points by roots of unity.

Use Python 3.12 and python-flint 0.9.0. All scalar bounds use Arb.
Truncation covers both the real lifts and the aliases after finite
Fourier inversion. The r, q indices below store Taylor
coefficients in the turn and inverse time, respectively.
"""

from flint import acb, acb_mat, arb, arb_mat, arb_poly, ctx
from math import comb, factorial


def cut(n, T, alias=False):
    # For |ell|=u all discarded Taylor coefficients are bounded by
    # (u+2)^n (1+2Tu)^(n+1) [n(u^2+5u)]^2 exp[-T(u^2-u)].
    # Aliases only require the same bound with nT in the exponential.
    tau = T * n if alias else T
    z = arb(2) ** (-ctx.prec - 12)
    u = 2
    while True:
        w = (
            arb(u + 2) ** n
            * (1 + 2 * T * u) ** (n + 1)
            * (n * (u * u + 5 * u)) ** 2
            * (-tau * (u * u - u)).exp()
        )
        # Ratios from u onward are at most exp((2n+5)/u-2*tau*u).
        if (2 * n + 5) - 2 * tau * u * u < -u and 4 * w < z:
            return u - 1, arb(0, (4 * w).upper())
        u += 1


def factors(T, x, ell, L, qmax):
    """[b^r t^q] exp(-(T+t)*ell*(x+2*b)), r=0..L."""
    a = [(-T * ell * x).exp()]
    for r in range(L):
        a.append(-2 * T * ell * a[-1] / (r + 1))
    out = [a]
    for q in range(1, qmax + 1):
        out.append(
            [
                (-ell * x * v - 2 * ell * w) / q
                for v, w in zip(out[-1], [arb(0)] + out[-1])
            ]
        )
    return out


def common(n, T, L, tail, qmax=2, tilt=0):
    # Each common row is divided by r!.
    mats = []
    m = n - 1
    for ell in range(-L, L + 1):
        pieces = factors(T, ell - 1 + tilt, ell, m - 1, qmax)
        u = arb_mat(
            [
                [comb(k, s) * ell ** (k - s) if s <= k else 0 for k in range(n)]
                for s in range(m)
            ]
        )
        mats.append(
            [
                arb_mat(
                    [[a[r - s] if s <= r else 0 for s in range(m)] for r in range(m)]
                )
                * u
                for a in pieces
            ]
        )

    def matrix(w, q):
        v = acb_mat(m, n)
        z = w * ((-1) ** m)
        for ell, arr in enumerate(mats, -L):
            v += acb_mat(arr[q]) * (z**ell)
        err = acb(tail, tail)
        return [[v[r, k] + err for k in range(n)] for r in range(m)]

    return matrix


def cofactors_at(n, rows, w, qmax):
    # Complete the common m rows arbitrarily to a nonsingular matrix.
    # The cofactor vector of this last row is independent of its values.
    m = n - 1
    base = rows(w, 0)
    for i in reversed(range(n)):
        M = acb_mat(base + [[int(k == i) for k in range(n)]])
        try:
            U = M.inv()
            break
        except ZeroDivisionError:
            continue
    else:
        raise ArithmeticError("cofactor completion needs more precision")
    h = U * acb_mat([[0]] * m + [[M.det()]])
    out = [h]
    if qmax:
        A = U * acb_mat(rows(w, 1) + [[0] * n])
        a = A.trace()
        out.append(h * a - A * h)
        if qmax == 2:
            B = U * acb_mat(rows(w, 2) + [[0] * n])
            b = B.trace() + (a * a - (A * A).trace()) / 2
            out.append(h * b - A * out[1] - B * h)
    return [v.entries() for v in out]


def tables(n, T, qmax=2, tilt=0):
    """Evaluate the Fourier data with a fixed optional real scaling.

    Multiplying a lift of index ell by exp(-T*tilt*ell) changes the
    extracted coefficient by exp(-T*tilt*j), constant in the turn.
    Time Taylor coefficients use a fixed tilt. The same cutoffs apply
    when |tilt-1+2D| and |tilt-1+2(j+D)/n| are at most one.
    """
    assert 0 <= tilt <= 1
    assert n >= 2 and T > 0 and qmax in (0, 1, 2)
    L, tail = cut(n, T)
    M = common(n, T, L, tail, qmax, tilt)
    W = [(acb(2 * h) / n).exp_pi_i() for h in range(n // 2 + 1)]
    values = [cofactors_at(n, M, w, qmax) for w in W]
    mult = [
        [w ** (-j) * (1 if 2 * h % n == 0 else 2) / n for h, w in enumerate(W)]
        for j in range(n)
    ]
    dft = acb_mat(mult)
    tab = [
        (dft * acb_mat([row[q] for row in values])).real.tolist()
        for q in range(qmax + 1)
    ]
    return tab, (L, tail), cut(n, T, True), tilt


jets_index = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]


def coefficient(n, T, D, j, data, order=2):
    """Divide out Gaussian aliases to recover the corrected coefficient."""
    assert 0 <= j < n and D >= 0 and D <= 1 and order in (0, 1, 2)
    tables, cutoff, aliases, tilt = data
    if not tilt == 0:
        assert D <= arb(1) / 2 and 2 * (j + D) <= n
    assert len(tables) > order
    L, tail = cutoff
    m = n - 1
    # At a collision divide out the zero of order m. All windings
    # have the same sine denominator, which drops out of ratios and
    # mixed logarithmic derivatives. At D=1 the sign is (-1)^m.
    off = m if D == 0 or D == 1 else 0
    N = 2 + off
    ans = [[arb(0)] * (N + 1) for q in range(order + 1)]
    for ell in range(-L, L + 1):
        x = D + ell
        a = factors(T, ell - 1 + tilt + 2 * D, ell, N, order)
        for q in range(order + 1):
            poly = arb_poly(tables[q][(j - ell) % n])(arb_poly([x, 1]))
            terms = [poly[k] * ((-1) ** ((m * ell) % 2)) for k in range(min(m, N) + 1)]
            for p in range(order + 1 - q):
                b = arb_poly(terms) * arb_poly(a[p])
                for k in range(N + 1):
                    ans[p + q][k] += b[k]
    # The omitted lift terms multiply at most order+1 cofactor rows.
    dst = {}
    for r, q in jets_index:
        if q <= order:
            bound = sum(
                max(sum(abs(z) for z in row).upper() for row in t)
                for t in tables[: q + 1]
            )
            dst[r, q] = ans[q][r + off] + tail * bound
    L, tail = aliases
    series = {(r, q): tail for r, q in jets_index if q <= order}
    for ell in range(-L, L + 1):
        b = factors(T, n * (ell - 1 + tilt) + 2 * (j + D), ell, 2, order)
        for r, q in series:
            series[r, q] += b[q][r]
    assert series[0, 0] > 0
    J = {}
    for r, q in dst:
        v = dst[r, q]
        for (s, p), w in J.items():
            if s <= r and p <= q:
                v -= w * series[r - s, q - p]
        J[r, q] = v / series[0, 0]
    if D == 1 and m % 2:
        J = {k: -x for k, x in J.items()}
    assert J[0, 0] > 0, (n, T, D, j, J[0, 0])
    return J


def euler(J, T):
    def v(r, q):
        if q < 2:
            return factorial(r) * T**q * J[r, q]
        return factorial(r) * T * (J[r, 1] + 2 * T * J[r, 2])

    return [v(i, k) for i, k in jets_index]
