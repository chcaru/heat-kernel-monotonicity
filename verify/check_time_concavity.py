"""Independent ball checks for time-concavity.tex (python-flint 0.9.0).

All densities below refer to probability volume unless otherwise stated.
The bridge computation integrates finite Fourier series of the two
zonal heat kernels. It does not differentiate either kernel.
"""

from collections import Counter
from math import comb, prod
from itertools import product
from flint import fmpq_mat
from fractions import Fraction as Q
from flint import arb, arb_poly, ctx


def scalar(a):
    pi = arb.pi()
    u = pi * a
    c = 1 / u.sin() ** 2
    q = u.cos() / u.sin()
    s2 = pi**2 * c - 1 / a**2
    s3 = -(pi**3) * c * q + 1 / a**3
    s4 = pi**4 * c * (c - arb(2) / 3) - 1 / a**4
    s5 = -(pi**5) * c * q * (c - arb(1) / 3) + 1 / a**5
    return s3 * s5 - s4**2, 3 * (s2 - s3**2 / s4) / pi**2


def fraction():
    lft = arb(70607280956326037) / 10**17
    rgt = arb(70607280956326038) / 10**17
    assert scalar(lft)[0] < 0 and scalar(rgt)[0] > 0
    eta = scalar(lft.union(rgt))[1]
    assert 54659495959 < eta * 10**11 < 54659495960
    print("eta", eta.str(17))
    return eta


def cutoff(d, t):
    # First omitted degree N. Each dimension is <= 2(degree+d)^d.
    # Two derivatives in any combination of radius and time cost
    # <= (degree+d)^4 by the positive cosine expansion and eigenvalues.
    n = max(4, d)
    while True:
        b = 2 * arb(n + d) ** (d + 4) * (-t * n * (n + d - 1)).exp()
        if t * (2 * n + d) > 1 + arb(d + 4) / (n + d) and b < arb(2) ** -670:
            return n, (2 * b).upper()
        n += 4


def series(d, t, proj=False):
    n, err = cutoff(d, t)
    w = []
    for degree in range(n):
        mult = comb(degree + d, d) - comb(degree + d - 2, d)
        if proj and degree % 2:
            mult = 0
        lam = degree * (degree + d - 1)
        w.append((mult * (-t * lam).exp(), lam))
    return w, err


def harmonics(d, r, n):
    # P_l(cos r) and radial derivatives. Normalization P_l(1) = 1.
    x, y = r.cos(), -r.sin()
    prev = [arb(0)] * 3
    cur = [arb(1), arb(0), arb(0)]
    for degree in range(n):
        yield cur
        f, g, h = cur
        z = [x * f, x * g + y * f, x * h + 2 * y * g - x * f]
        prev, cur = (
            cur,
            [
                ((2 * degree + d - 1) * a - degree * b) / (degree + d - 1)
                for a, b in zip(z, prev)
            ],
        )


def jets(d, t, r, proj=False):
    w, err = series(d, t, proj)
    jet = [arb(0, err) for _ in range(6)]
    for (val, lam), (f, g, h) in zip(w, harmonics(d, r, len(w))):
        dx = [f, -lam * f, lam**2 * f, g, -lam * g, h]
        jet = [a + val * b for a, b in zip(jet, dx)]
    k, dt, dtt, dr, dtr, drr = jet
    assert k > 0
    u, v = dt / k, dr / k
    return (
        k,
        u + d / (2 * t) - r**2 / (4 * t**2),
        dtt / k - u * u - d / (2 * t**2) + r**2 / (2 * t**3),
        v + r / (2 * t),
        dtr / k - u * v - r / (2 * t**2),
        drr / k - v * v + 1 / (2 * t),
    )


def volume(d):
    return 2 * arb.pi() ** (arb(d + 1) / 2) / (arb(d + 1) / 2).gamma()


def check_cut_exponent():
    # Compare the full m/2 correction with the earlier m/4 correction.
    # Evaluate Q and the residual separately on the unit 3-sphere.
    pi = arb.pi()
    vals = []
    for T in [32, 128]:
        t = arb(1) / T
        k = jets(3, t, pi)[0] / volume(3)
        q = k.log() + arb(3) / 2 * (4 * pi * t).log() + pi**2 / (4 * t) - t
        r = q + (4 * pi * t).log()
        ratio = (q + (4 * pi * t).log()).exp() / (volume(2) * pi**2)
        assert abs(ratio - (1 - 2 * t / pi**2)) < arb(2) ** -128
        vals.append((q, r))
    dq, dr = [b - a for a, b in zip(*vals)]
    assert 139106 < 100000 * dq < 139107 and 476 < 100000 * dr < 478
    half = (dq + dr) / 2
    assert 69791 < 100000 * half < 69792
    print("S^3, inverse times 32 to 128, Q and R increments", dq.str(12), dr.str(12))


def positive(d, t, angle, eta, counts):
    pi = arb.pi()
    r = angle * pi
    k, ft, ftt, fr, ftr, frr = jets(d, t, r)
    h, c = arb(d * (d - 1)) / 6, arb((d - 1) ** 2) / 4
    b = c - eta * (c - h)
    assert 2 * (ft - h) + t * ftt < 0
    counts["sharp shift"] += 1
    assert ft < h, (d, t, angle, ft, h)
    kappa = arb((d - 1) * (d - 3)) / 4
    if d > 3 and arb.pi() ** 2 / t**2 > 4 * kappa / 5:
        # Test even the larger RHS obtained by substituting the
        # Euclidean second moment into Proposition 7.1 (delta=2).
        upper = t**3 * r**2 / 30 + d * t**4 / 10
        assert t**3 * (2 * (h - ft) - t * ftt) > 4 * kappa * upper / 15
        counts["energy with Euclidean moment"] += 1
    if angle == 1:
        # m=d-1 vanishing Jacobi fields on a round sphere.
        m = d - 1
        p = arb(m) / 2
        a = ft - b + p / t
        rp = -(t**2) * a
        rpp = t**3 * (2 * a + t * ftt - p / t)
        assert rp > 0 and -rpp * (p + 2 * rp / t) > rp**2
        # Equal-scale restriction with the half-power correction.
        assert 4 * t**2 * ftt + 6 * t * (ft - b) + p < 0
        counts["full cut determinants"] += 1
        lhs = (
            (4 * pi * t) ** (arb(d + m) / 2)
            * (r**2 / (4 * t) - b * t).exp()
            * k
            / volume(d)
        )
        assert lhs < volume(m) * pi**m
        counts["cut"] += 1
    else:
        assert frr > 0
        k0 = jets(d, t, arb(0))[0]
        if angle == 0:
            frr -= arb(d - 1) / 6
        else:
            j = (r.sin() / r) ** (arb(d - 1) / 2)
            assert k * j * (r**2 / (4 * t)).exp() < k0
            fr += (d - 1) * (r.cos() / r.sin() - 1 / r) / 2
            frr += (d - 1) * (1 / r**2 - 1 / r.sin() ** 2) / 2
            assert fr < 0
        # Joint Hessian on directions (lambda,lambda*r), (0,lambda).
        a = 4 * t**2 * ftt + 6 * t * (ft - b)
        x = -2 * t * ftr - fr
        assert frr < 0 and a < 0 and a * frr - x * x > 0, (d, t, angle, a, x, frr)
        counts["joint Hessians"] += 1
        # Vary u,v and radial position with relative scale increments
        # du/u,dv/v and dZ/v = r*dv/v + dr, keeping Z affine.
        A = t**2 * ftt + 2 * t * (ft - b)
        B = t**2 * ftt + t * (ft - b)
        C = -t * ftr
        D = C - fr
        assert A < 0 and A**2 > B**2
        # C and D enclose zero at the pole. Use interval products there.
        det = (A**2 - B**2) * frr + 2 * B * C * D - A * (C * C + D * D)
        assert det < 0
        counts["independent scales"] += 1


def failure(d, t, r, proj):
    k, ft, *_ = jets(d, t, r, proj)
    j = (r.sin() / r) ** (arb(d - 1) / 2)
    ratio = k * j * (r**2 / (4 * t)).exp() / jets(d, t, arb(0), proj)[0]
    assert ratio > 1 and ft > arb((d - 1) ** 2) / 4, (d, t, r, ratio, ft)
    return ratio


def fourier(d, t, proj, r=None):
    """Laurent polynomial in exp(i*angle), shifted by n and real valued.

    Optional r averages the transition to radius r over a whole shell.
    This inserts P_l(cos r) by the zonal addition formula.
    """
    w, err = series(d, t, proj)
    n = len(w)
    coef = [arb(0)] * (2 * n + 1)
    # A[k] = ((d-1)/2)_k/k! from the Gegenbauer generating function.
    A = [arb(1)]
    for k in range(1, n):
        A.append(A[-1] * (d - 3 + 2 * k) / (2 * k))
    phi = [v[0] for v in harmonics(d, r, n)] if r is not None else [arb(1)] * n
    for degree, ((weight, _), value) in enumerate(zip(w, phi)):
        c = weight * value / comb(degree + d - 2, d - 2)
        for k in range(degree + 1):
            coef[n + degree - 2 * k] += c * A[k] * A[degree - k]
    # sup norm of the finite series is at most the sum of dimensions
    # with heat weights, since both zonal polynomials are bounded by one.
    return arb_poly(coef), n, sum(v for v, _ in w), err


def integrate(d, proj, poly, offset):
    """Integrate 1 and x^2 times the polynomial against radial volume."""
    m = d - 1
    p = arb.pi()
    a = p / 2 if proj else p
    # Multiply by sin^m(x), retaining the common factor i^(-m) outside.
    sine = arb_poly([-1, 0, 1]) ** m
    raw = (poly * sine).coeffs()
    shift = offset + m
    mass, second = arb(0), arb(0)
    for j, c in enumerate(raw):
        k = j - shift
        if c.is_zero():
            continue
        if k:
            # cos(ka) and sin(ka) at a=pi or pi/2.
            w = (k if proj else 2 * k) % 4
            co = [1, 0, -1, 0][w]
            si = [0, 1, 0, -1][w]
            ic = arb(si) / k
            ix = arb(1 - co) / k
            cc = a**2 * ic + 2 * a * co / k**2 - 2 * ic / k**2
            cx = -(a**2) * co / k + 2 * a * si / k**2 - 2 * ix / k**2
        else:
            ic, ix, cc, cx = a, arb(0), a**3 / 3, arb(0)
        mass += c * (ix if m % 2 else ic)
        second += c * (cx if m % 2 else cc)
    scale = (-1) ** (m // 2) * volume(d - 1) / volume(d) / (2**m)
    if proj:
        scale *= 2
    return mass * scale, second * scale


def gap(d, t, s, r, proj=False):
    f, i, b, e = fourier(d, s, proj)
    g, j, c, h = fourier(d, t - s, proj, r)
    z, y = integrate(d, proj, f * g, i + j)
    err = (b * h + c * e + e * h).upper()
    z += arb(0, err)
    y += arb(0, (err * arb.pi() ** 2).upper())
    expected = jets(d, t, r, proj)[0]
    assert abs(z / expected - 1) < arb(2) ** -105 and (z - expected).contains(0), (
        z,
        expected,
    )
    euclidean = (s / t) ** 2 * r**2 + 2 * d * s * (1 - s / t)
    return euclidean - y / expected


def gram_matrix(family, n):
    diag = [2] * n
    edges = [(i, i + 1, -1) for i in range(n - 1)]
    if family in ("B", "BC"):
        diag[-1] = 1
    if family == "C":
        diag[-1] = 4
        edges[-1] = (n - 2, n - 1, -2)
    if family in ("D", "E"):
        edges[-1] = (n - 3 if family == "D" else 2, n - 1, -1)
    if family == "F":
        diag = [4, 4, 2, 2]
        edges = [(0, 1, -2), (1, 2, -2), (2, 3, -1)]
    if family == "G":
        diag = [2, 6]
        edges = [(0, 1, -3)]
    M = [[x * int(i == j) for j in range(n)] for i, x in enumerate(diag)]
    for i, j, z in edges:
        M[i][j] = M[j][i] = z
    return M


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def spectrum(M, roots, p, counts):
    # Compare restricted A norms and rates with a full ordinary
    # Weyl calculation. E6 has a 5-vertex chain and a branch at 3.
    n = (len(M) + 1) // 2 if p == 4 else 3
    inv = fmpq_mat(M).inv()
    g = p // 2

    def factor(z):
        return z * prod(z + j for j in range(1 - g, g))

    for k in product(range(4), repeat=n - 1):
        a = [0] * len(M)
        if p == 4:
            a[1::2] = k
        else:
            a[0], a[4] = k
        dim = prod(Q(sum(r) + dot(a, r), sum(r)) for r in roots)
        rate = 2 * sum(
            c * inv[i, j] * (d + 2) for i, c in enumerate(a) for j, d in enumerate(a)
        )
        v = [sum(k[i:]) for i in range(n)]
        mean = Q(sum(v), n)
        R = 4 * sum((t - mean) ** 2 for t in v) + 2 * p * sum(
            (n - 1 - 2 * i) * t for i, t in enumerate(v)
        )
        D = prod(
            Q(factor(g * (j - i) + v[i] - v[j]), factor(g * (j - i)))
            for j in range(n)
            for i in range(j)
        )
        assert Q(int(rate.numerator), int(rate.denominator)) == R and D == dim
        b = sum(min(i, n - i) * w for i, w in enumerate(k, 1))
        assert D <= (4 * n**2) ** b and R >= p * n * b
        counts["AII modes" if p == 4 else "EIV modes"] += 1


def drift(family, n, counts):
    # Generate the roots by reflections in simple-root coordinates.
    M = gram_matrix(family, n)
    pending = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    if family == "BC":
        pending.append(tuple(2 * a for a in pending[-1]))
    roots = set(pending)
    while pending:
        v = pending.pop()
        for j in range(n):
            a, b = divmod(2 * dot(v, M[j]), M[j][j])
            assert b == 0
            w = list(v)
            w[j] -= a
            w = tuple(w)
            if w not in roots:
                roots.add(w)
                pending.append(w)
    size = {
        "A": n * (n + 1) // 2,
        "B": n * n,
        "C": n * n,
        "D": n * (n - 1),
        "BC": n * (n + 1),
        "E": {6: 36, 7: 63, 8: 120}.get(n),
        "F": 24,
        "G": 6,
    }[family]
    pos = sorted(v for v in roots if min(v) >= 0)
    assert len(roots) == 2 * size and len(pos) == size
    if family == "E" and n == 6 or family == "A" and n % 2 and n >= 3:
        spectrum(M, pos, 8 if family == "E" else 4, counts)
    # Independent direct summation. Choose Weyl-invariant multiplicities
    # as a function of squared length. These need not be geometric.
    for x in ([1] * n, [i * i + 2 for i in range(n)]):
        for law in (0, 1):
            J = [[Q(0)] * n for _ in range(n)]
            for v in pos:
                g = [dot(row, v) for row in M]
                mult = 2 + law * dot(v, g)
                scale = Q(-mult, dot(v, x) ** 2)
                for i in range(n):
                    for j in range(n):
                        J[i][j] += v[i] * g[j] * scale
            assert all(J[i][j] >= 0 for i in range(n) for j in range(n) if i != j)
            # Check positive definiteness of -M J by exact LDL elimination.
            B = [[-dot(row, col) for col in zip(*J)] for row in M]
            assert B == list(map(list, zip(*B)))
            for i in range(n):
                assert B[i][i] > 0
                for k in range(i + 1, n):
                    for h in range(i + 1, n):
                        B[k][h] -= B[k][i] * B[i][h] / B[i][i]
            counts["drift matrices"] += 1


def check_drifts(counts):
    for family, lo, hi in [
        ("A", 1, 8),
        ("B", 2, 8),
        ("C", 2, 8),
        ("D", 4, 8),
        ("BC", 1, 8),
        ("E", 6, 8),
        ("F", 4, 4),
        ("G", 2, 2),
    ]:
        for n in range(lo, hi + 1):
            drift(family, n, counts)
            counts["root systems"] += 1


def main():
    ctx.prec = 920
    eta = fraction()
    check_cut_exponent()
    counts = Counter()
    check_drifts(counts)
    for d in range(3, 11):
        for denom in (32, 8, 2, 1):
            for a in (0, 2, 4, 7, 8):
                positive(d, arb(1) / denom, arb(a) / 8, eta, counts)
    for d in range(3, 11):
        t = arb(1) / 32
        for a in (0, 7, 8):
            r = arb.pi() * a / 8
            for h in (2, 8, 16):
                diff = gap(d, t, t / h, r)
                assert diff > 0, (d, t, h, a, diff)
                if a == 7 and h == 2 and d < 5:
                    print("sphere", d, "midpoint difference", diff.str(14))
                counts["positive bridge gaps"] += 1
    for d, proj in [(2, False), (3, True)]:
        t = arb(1) / 32
        r = arb.pi() / 2 - t / 2 if proj else 7 * arb.pi() / 8
        ratio = failure(d, t, r, proj)
        print("failure", d, "projective", proj, "ratio", ratio.str(14))
        for h in (2, 8, 16):
            diff = gap(d, t, t / h, r, proj)
            assert diff < 0
            if h == 2:
                print("midpoint difference", diff.str(14))
            counts["negative bridge gaps"] += 1
    print(dict(counts))


if __name__ == "__main__":
    main()
