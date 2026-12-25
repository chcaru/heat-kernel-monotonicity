"""Independent checks for the sharp comparison near equal spacing.

Run with Python 3.12, NumPy and mpmath. The polynomial identities and
finite norm checks use exact arithmetic. The parity and Jacobian checks use
high precision floating point and are diagnostics only.
"""

from functools import cache
from fractions import Fraction as Q
from math import comb
from itertools import product
import mpmath as mp
import numpy as np


@cache
def h(n, k):
    return tuple(
        Q((-1) ** j * comb(k, j) * comb(n + j - 1, j), comb(n - k + j, j))
        for j in range(k + 1)
    )


def zero_jacobian(turns, s, cut=24):
    """Differentiate the determinant before its Fourier transformation.

    Each row uses image+y, with image an integer. At a simple zero the ratio of
    two sums of cofactors gives the derivative in the indicated turn.
    The sine denominator is independent of the zero coordinate.
    """
    n = len(turns)
    T = 1 / s
    data = []
    for y in turns:
        row = []
        for image in range(-cut, cut + 1):
            z = image + y
            p = [z**k for k in range(n)]
            dy = [(k * p[k - 1] if k else 0) - 2 * T * z * p[k] for k in range(n)]
            row.append((image, (-1) ** (n * image % 2) * mp.exp(-T * z * z), p, dy))
        data.append(row)

    def arrays(x):
        a = mp.matrix(n)
        ax = mp.matrix(n)
        ay = mp.matrix(n)
        powers = [mp.exp(image * x) for image in range(-cut, cut + 1)]
        for i, row in enumerate(data):
            for image, w, p, dy in row:
                f = w * powers[image + cut]
                for k in range(n):
                    a[i, k] += f * p[k]
                    ax[i, k] += image * f * p[k]
                    ay[i, k] += f * dy[k]
        return a, ax, ay

    def partial(a, der, i):
        c = a.copy()
        c[i, :] = der[i, :]
        return mp.det(c)

    ans = mp.matrix(n)
    xs = []
    for i in range(n):
        x = T * (2 * i + 1) / n
        for _ in range(12):
            a, ax, ay = arrays(x)
            fx = mp.fsum(partial(a, ax, j) for j in range(n))
            delta = mp.det(a) / fx
            if abs(delta) < mp.mpf("1e-112"):
                break
            x -= delta
        else:
            raise ArithmeticError("zero iteration")
        xs.append(x)
        for j in range(n):
            ans[i, j] = -s * partial(a, ay, j) / fx
    assert all(u < v for u, v in zip(xs, xs[1:]))
    assert abs(s * sum(xs) - n) < mp.mpf("1e-105")
    assert max(abs(sum(ans[i, j] for j in range(n)) - 2) for i in range(n)) < mp.mpf(
        "1e-102"
    )
    return ans


def qexp(s):
    return mp.exp(-(mp.pi**2) * s)


def asymptotic(n, s, t, z):
    qs = qexp(s)
    qr = qexp(s + t)
    F = mp.matrix(
        [[mp.expjpi(mp.mpf(2 * j * k) / n) for k in range(n)] for j in range(n)]
    )
    g = [qexp(t) ** (k * (n - k)) for k in range(n + 1)]
    c = mp.eye(n)
    w = mp.matrix(n)
    phase = mp.expjpi(mp.mpf(1) / n) * mp.conj(z)
    for k in range(1, n):
        a = min(k, n - k)

        def poly(q):
            return mp.fsum(
                mp.mpf(v.numerator) * q ** (2 * a * i) / v.denominator
                for i, v in enumerate(h(n, a))
            )

        c[k, k] = g[k] * poly(qr) / poly(qs)
        w[(k + 1) % n, k] = phase * (n - k - 1) * (g[k + 1] - g[1] * g[k])
        w[k - 1, k] = mp.conj(phase) * (k - 1) * (g[k - 1] - g[1] * g[k])
    return F * c * F.H / n, F * w * F.H / n


def transfers():
    mp.mp.dps = 205
    samples = 0
    ratios = []
    for n in range(4, 9):
        raw = [mp.mpf(j) / (n + 2) + (mp.mpf(j) / n) ** 2 / 7 for j in range(n)]
        y = [j - sum(raw) / n for j in raw]
        z = mp.fsum(mp.expjpi(2 * j) for j in y)
        for start in ("0.43", "0.68"):
            s = mp.mpf(start)
            inv = zero_jacobian(y, s) ** -1
            for length in ("0.007", "0.09"):
                t = mp.mpf(length)
                r = s + t
                p = zero_jacobian(y, r) * inv
                c, w = asymptotic(n, s, t, z)
                q = qexp(s)
                rem = p - c - q ** (n - 1) * w
                eta = min(1, t) * qexp(t) ** (n - 1)
                error = mp.norm(rem, mp.inf) / (eta * q**n)
                rel = mp.norm(rem, mp.inf) / (q ** (n - 1) * mp.norm(w, mp.inf))
                assert error < 52 and rel < mp.mpf("0.025")
                ratios.append((float(error), float(rel)))
                samples += 1
    print(
        f"Jacobian comparisons {samples}, maximum scaled errors {np.max(ratios, axis=0)}"
    )


def formal_tests():
    """Substitute the finite multiplier into the full series (22).

    Use q, not q squared, as the series parameter. Calculate the
    Laplacian terms from congruences before comparing the residual.
    """
    total = side = 0
    for n in range(4, 81):
        for k in range(1, n):
            kp = min(k, n - k)
            lam = k * (n - k)
            poly = {2 * kp * j: v for j, v in enumerate(h(n, kp))}
            assert poly[0] == 1
            coeff = [0] * n
            for j in range(1, (n + 1) // 2):
                rate = (
                    4
                    * n
                    * j**3
                    * (
                        2 * int(j % n == 0)
                        - int((j - k) % n == 0)
                        - int((j + k) % n == 0)
                    )
                )
                for a in range(2 * j, n, 2 * j):
                    coeff[a] += rate
            for a in range(n):
                lhs = ((lam + a) ** 2 - lam**2) * poly.get(a, 0)
                rhs = sum(v * coeff[a - i] for i, v in poly.items() if i <= a)
                assert lhs == rhs, (n, k, a, lhs, rhs)
                total += 1

            def B(j):
                return 6 * j**5 - 15 * j**4 * n + 10 * j**3 * n**2 - j * n**4

            val = B(1) + B(k) - B(k + 1)
            assert val == -30 * k * ((k + 1) * (n - k) - 1) * (n - k - 1)
            assert lam + (k + 1) * (n - k - 1) + (n - 1) == 2 * ((k + 1) * (n - k) - 1)
            assert lam - (k + 1) * (n - k - 1) + (n - 1) == 2 * k
            side += 1
    print(f"Fourier coefficients {total}, neighboring mode identities {side}")


def distance(n, i, j):
    return min((i - j) % n, (j - i) % n)


def maximizing(n, i, j):
    d = n // 2
    return distance(n, i, j) in ({d - 1, d} if n % 4 == 0 else {d})


def allowed(n, i, j, x):
    if not maximizing(n, i, j):
        return False
    for a, value in enumerate(x):
        u, v = distance(n, i, a), distance(n, j, a)
        if u < v and not value or v < u and value:
            return False
    return True


def face_tests():
    """Check all input/output indicator tests of Lemma 8.2 exactly."""
    total = active = 0
    for n in range(4, 11):
        d = n // 2
        x = np.array(list(product([0, 1], repeat=n)), dtype=np.int64)
        variation = np.abs(np.roll(x, -1, axis=1) - x).sum(axis=1) // 2
        a = np.array([[d + 1 - distance(n, i, j) for j in range(n)] for i in range(n)])
        best = np.abs(a[0] - a[d]).sum() // 2
        dx = np.roll(x, 1, axis=1) - x
        tests = dx @ a @ x.T
        for b in range(1, d + 1):
            for output in np.flatnonzero(variation <= b):
                row = tests[output]
                for den, mask in [(1, variation <= 1), (b, variation <= d)]:
                    assert row[mask].max() <= den * best
                    total += int(mask.sum())
                    for ix in np.flatnonzero(mask & (row == den * best)):
                        assert den == 1 and variation[output] == 1
                        i, j = dx[output].argmax(), dx[output].argmin()
                        assert allowed(n, i, j, x[ix])
                        active += 1
            for i in range(n):
                for j in range(n):
                    if maximizing(n, i, j):
                        for ix in np.flatnonzero((a[i] - a[j]) @ x.T == best):
                            assert variation[ix] == 1 and allowed(n, i, j, x[ix])
        assert all(
            max((a[0] - a[j]) @ x.T) == best
            if maximizing(n, 0, j)
            else max((a[0] - a[j]) @ x.T) < best
            for j in range(n)
        )
    print(
        f"Integral norm tests {total}, maximizing tests including duplicates {active}"
    )


def parity():
    """Check the full real operator, including both orientations and all ties."""
    cases = 0
    for n in range(4, 65):
        theta = np.pi / n
        coords = np.arange(n)
        eig = coords * (n - coords)
        basis = np.exp(2j * theta * np.outer(coords, coords))
        arcs = []
        for j in range(1, n):
            if not maximizing(n, 0, j):
                continue
            closer = np.array([distance(n, 0, a) - distance(n, j, a) for a in range(n)])
            eq = np.flatnonzero(closer == 0)
            for flags in product([0, 1], repeat=len(eq)):
                x = (closer < 0).astype(int)
                x[eq] = flags
                arcs.append((j, x))
        for u in (0.00002, 0.005, 0.05, 0.4, 1.0):
            g = np.exp(-u * (eig - (n - 1)))
            w = np.zeros((n, n), dtype=complex)
            phase = n * np.exp(1j * theta)
            for k in range(1, n):
                w[(k + 1) % n, k] = (
                    phase * (n - k - 1) * g[(k + 1) % n] * (-np.expm1(-2 * k * u))
                )
                w[k - 1, k] = (
                    phase.conjugate()
                    * (k - 1)
                    * g[k - 1]
                    * (-np.expm1(-2 * (n - k) * u))
                )
            raw = basis @ w @ basis.conj().T / n
            assert np.max(abs(raw.imag)) < 1e-8
            mat = raw.real
            peak = max(
                (mat[i] - mat[(i + j) % n]) @ np.roll(x, i)
                for j, x in arcs
                for i in range(n)
            )
            cases += 1
            if n % 4 == 2:
                assert abs(peak) < 1e-8
            else:
                assert peak > 1e-6
                a = (n + 1) // 4
                j = coords[1:]
                # Divide the sine sum by the lowest nonconstant eigenvalue multiplier.
                sine = np.sum(
                    (n - j)
                    * (-np.expm1(-2 * (j - 1) * u))
                    * g[1:]
                    * np.sin(2 * theta * a * j)
                )
                assert sine < 0
                assert abs(mat[a, 0] - mat[-a, 0] + 4 * np.sin(theta) * sine) < 1e-8
    print(f"Parity and active tests on the real transfer {cases}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("checks need assertions enabled")
    formal_tests()
    face_tests()
    parity()
    transfers()
