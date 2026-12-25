"""Ball checks for Recovery from one tail of a heat law on SU(n).

Python 3.12 + python-flint 0.9.0. The Gaussian determinant is evaluated
at roots of unity before dividing out its known winding aliases.
All comparisons include the tails of the infinite sums. No finite
example is used to prove identifiability.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q

from check_zero_contraction import ball, brackets
from flint import acb, acb_mat, arb, ctx


def error(first, ratio):
    assert 0 < ratio < 1
    return arb(0, (2 * first / (1 - ratio)).upper())


def determinant(rows):
    # Avoid indeterminate pivots at zero: reuse subminors for
    # successive row prefixes (the largest example is 10 by 10).
    partials = {0: acb(1)}
    for row in rows:
        nxt = defaultdict(acb)
        for mask, value in partials.items():
            for j, z in enumerate(row):
                if not ((mask >> j) & 1):
                    sign = -1 if (mask >> j).bit_count() % 2 else 1
                    nxt[mask | (1 << j)] += sign * value * z
        partials = nxt
    return partials[(1 << len(rows)) - 1]


def pairs(y, t):
    """Return P_k, P'_k at x=0, including collisions with the marked angle."""
    n = len(y) + 1
    assert 2 <= n <= 10 and 2 <= t <= 6
    assert all(abs(a) < 1 for a in y)
    assert max(y + [0]) - min(y + [0]) < 1
    radius = 40
    u = radius + 1
    # At a+h remove exp(-T h^2) by triangular operations.
    # On |h|=1 the Cauchy bound for each omitted lift is
    # (u+2)^n exp[-T(u-1)^2 + 2T(u+1)], u=|lift|.
    tail = error(
        (u + 2) ** n * (-t * (u - 1) ** 2 + 2 * t * (u + 1)).exp(),
        2**n * (-t * (2 * u - 3)).exp(),
    )
    err = acb(tail, tail)
    marks = y.count(0)
    turns = [-a for a in y] + [Q(0)]
    orders = [turns[:j].count(a) for j, a in enumerate(turns)]
    assert orders[-1] == marks
    assert all(r <= n for r in orders)

    # Form the determinant and its next marked Taylor coefficient.
    # The signs for lifting a row are (-1)^((n-1)*lift).
    coeff = []
    for a0, p in list(zip(turns, orders)) + [(Q(0), marks + 1)]:
        rows = [[arb(0)] * n for _ in range(n)]
        for ell in range(-radius, radius + 1):
            z = ball(a0) + ell
            w = (-t * z * z).exp() * (-1 if (n - 1) * ell % 2 else 1)
            h = [w]
            for k in range(1, p + 1):
                h.append(-2 * t * z * h[-1] / k)
            row = rows[ell % n]
            for k in range(n):
                row[k] += h[-1]
                h = [z * v + b for v, b in zip(h, [0] + h)]
        coeff.append(acb_mat(rows))

    fft = acb_mat(
        [[(acb(2 * j * k) / n).exp_pi_i() for k in range(n)] for j in range(n)]
    )
    mats = [(fft * a).tolist() for a in coeff]
    dets = []
    for h in range(n):
        rows = [[v + err for v in a[h]] for a in mats]
        dets.append([determinant(rows[: n - 1] + [rows[n - 1 + j]]) for j in (0, 1)])
    out = (fft.conjugate() * acb_mat(dets) / n).tolist()
    # For j<n and |S|<n a congruent lift has alias
    # exp[-T(n*l^2+2*l*(j+x-S))]. Bound this and its first derivative
    # by exp[-n*T*(u^2-6u)] on the unit disk.
    tail = error((-n * t * (u * u - 6 * u)).exp(), (-n * t * (2 * u - 5)).exp())
    winding = []
    s = ball(sum(y))
    for j, (z, dz) in enumerate(out):
        assert z.imag.contains(0) and dz.imag.contains(0)
        a = b = tail
        for ell in range(-radius, radius + 1):
            w = (-t * ell * (n * ell + 2 * (j - s))).exp()
            a += w
            b -= 2 * t * ell * w
        assert a > 0 and not z.real.contains(0)
        winding.append((z.real / a, dz.real / z.real - b / a))
    ans = []
    for j, (w, dw) in enumerate(winding):
        p = (t * j * (j - 2 * s) / n).exp() * w / winding[0][0]
        dp = p * (dw - winding[0][1] + 2 * t * j / n)
        assert p > 0
        ans.append((p, dp))
    assert ans[0][0].contains(1) and ans[0][1].contains(0)
    ans[0] = (arb(1), arb(0))
    return ans


def tilts(y, t):
    # H uses the negated fixed turns. The imported check brackets
    # the centered confluence determinant directly in log coordinates.
    m = len(y)
    mu = sum(y) / m
    zs = brackets(sorted(mu - a for a in y), t)
    logs = [(v - ball(mu)) * 2 * t for v in zs]
    assert (sum(logs) - t * (m - 2 * ball(sum(y)))).contains(0)
    return logs


def pinned(pairs, t, u):
    n = len(pairs)
    a = t / n
    radius = 160
    h = radius + 1
    assert abs(u) < 2 * n
    # Direct tilted Gaussian mean. For u in this range,
    # |k| exp[-a(k-u)^2] <= h exp[-a(h-2n)^2] at |k|=h.
    pmax = max(float(p.upper()) for p, _ in pairs)
    bound = arb(2 + int(pmax))
    assert all(p < bound for p, _ in pairs)
    tail = error(
        bound * h * (-a * (h - 2 * n) ** 2).exp(),
        2 * (-a * (2 * (h - 2 * n) + 1)).exp(),
    )
    s = z = tail
    for k in range(-radius, radius + 1):
        v = pairs[k % n][0] * (-a * (k - u) * (k - u)).exp()
        z += v
        s += k * v
    assert z > 0
    return s / z


def lower_log(pairs, t, u, v, R):
    """Log CDF at a label shifted down by m R. Factor out exp(-2 T R)."""
    n = len(pairs)
    a = t / n
    assert abs(u) < 2 * n and abs(v) < 2 * n and R >= 1
    radius = 160
    h = radius + 1
    # Discard exp(-2TR(k-1)), use |2ku|<=4nk and dominate the affine
    # factor and derivative by (k+nR+2n+1)*(2ak+2). Ratio at most
    # 4 exp[-a(2h+1-4n)]. Only the asserted Arb bound is used.
    bound = arb(2 + int(max(float(abs(z).upper()) for row in pairs for z in row)))
    assert all(abs(z) < bound for row in pairs for z in row)
    value = error(
        bound
        * (h + n * R + 2 * n + 1)
        * (2 * a * h + 2)
        * (-a * h * (h - 4 * n)).exp(),
        4 * (-a * (2 * h + 1 - 4 * n)).exp(),
    )
    for k in range(1, radius + 1):
        p, dp = pairs[k % n]
        e = (-a * k * (k - 2 * u) - 2 * t * R * (k - 1)).exp()
        value += e * ((k + n * R - v) * (2 * a * k * p - dp) - p)
    assert value > 0
    return value.log() - 2 * t * R


def threshold_samples(pp, t, u, v, counts):
    """Test the two successive periods for label zero at R=n*scale."""
    n = len(pp)
    lam = 2 * t / n
    for idx, (p, dp) in enumerate(pp):
        rotated = []
        for k in range(n):
            a, da = pp[(k + idx) % n]
            rotated.append((a / p, da / p - a * dp / (p * p)))
        a, da = rotated[1]
        assert lam * a - da > 0
        c = 1 - v - a / (lam * a - da)
        logA = lam * (u - arb(1) / 2) + (lam * a - da).log()
        for scale in (1000, 10**6):
            R = n * scale
            x = R + idx
            g0 = lower_log(rotated, t, u - idx, v - idx, scale) - arb(x).log()
            g1 = lower_log(rotated, t, u - idx, v - idx, scale + 1) - arb(x + n).log()
            slope = (g0 - g1) / n
            assert abs(R**2 * (slope - lam) - c) < arb(72 * n * n) / R
            assert abs(g0 + lam * x - logA) < arb(8 * n) / R
            counts["threshold pairs"] += 1


def check_case(y, t, counts, polygon=False):
    m = len(y)
    n = m + 1
    pp = pairs(y, t)
    if polygon:
        for p, _ in pp:
            assert abs(p - 1) < arb(2) ** -150 and p.contains(1)
            counts["regular equal samples"] += 1
    for idx in range(1, n):
        assert any(
            not pp[k][0].overlaps(pp[(k + idx) % n][0])
            or not pp[k][1].overlaps(pp[(k + idx) % n][1])
            for k in range(n)
        )
        counts["period exclusions"] += 1

    # The coefficients are positive with a nonzero log slope in every residue.
    a = t / n
    s = ball(sum(y))
    for k in range(1, n + 1):
        p, dp = pp[k % n]
        assert 2 * a * k * p - dp > 0
        counts["slope signs"] += 1
    logs = tilts(y, t)
    counts["bracketed zeros"] += m
    logs += [z + 2 * t for z in logs]
    us = [s + z / (2 * a) for z in logs[:m]]
    vs = [pinned(pp, t, u) for u in us]
    if polygon and n % 2 == 0:
        j = (m - 1) // 2
        assert logs[j].contains(0)
        assert vs[j].contains(arb(m) / 2)
        counts["regular half-integer means"] += 1

    threshold_samples(pp, t, us[0], vs[0], counts)
    us += [u + n for u in us]
    vs += [v + n for v in vs]
    p, dp = pp[1]
    d = (2 * a * p - dp) * (a * (2 * s - 1)).exp()
    f = [b + d.log() for b in logs]
    cs = [1 - v - p / (2 * a * p - dp) for v in vs]
    for R in (1000, 10**6):
        z = [lower_log(pp, t, u, v, R) for u, v in zip(us[:m], vs[:m])]
        z += [lower_log(pp, t, u, v, R - 1) for u, v in zip(us[:m], vs[:m])]
        far = [lower_log(pp, t, u, v, 2 * R) for u, v in zip(us[:m], vs[:m])]
        for j in range(m):
            tr = (z[j + m] - z[j] + arb(1) / R) / 2
            tg = (arb(2).log() + z[j] - far[j]) / (2 * R)
            # Check the scaled time errors and the common-shift errors
            # against the next coefficient. Each predicted limit is bounded.
            assert abs(cs[j] / n) < 3
            assert abs((tr - t) * R**2 - (cs[j] / (2 * n) - arb(1) / 4)) < arb(32) / R
            assert abs((tg - t) * R**2 - cs[j] / (4 * n)) < arb(32) / R
            counts["time estimates"] += 2
            for idx in range(j, j + m):
                for tt, tc in ((tr, cs[j] / n - arb(1) / 2), (tg, cs[j] / (2 * n))):
                    est = z[idx] + 2 * R * tt - arb(n * R).log()
                    assert abs((est - f[idx]) * R - cs[idx] / n - tc) < arb(100) / R
                    counts["amplitude estimates"] += 1

    counts["data sets"] += 1


def main():
    ctx.prec = 768
    counts = Counter()
    for n in range(2, 11):
        m = n - 1
        for k in (2, 3, 4):
            t = arb(k)
            check_case([Q(i, n) for i in range(1, n)], t, counts, polygon=True)
            check_case([Q(0)] * m, t, counts)
            check_case([Q(i * i % 7 - 3, 16) for i in range(m)], t, counts)
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    main()
