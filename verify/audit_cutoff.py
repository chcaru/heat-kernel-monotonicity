"""Exact character diagnostics and finite heat coefficient checks for cutoff.tex.

Run from the repository root with Python 3.12 and python-flint 0.9.0.
The Weyl alternants are rational. The spectral errors omit the tail.
"""

from functools import cache
from math import factorial, prod, log, exp, sqrt
from flint import fmpq, fmpq_mat


def check(value, *details):
    if not value:
        raise ArithmeticError(details)


@cache
def parts(k, limit):
    if k == 0:
        return ((),)
    return tuple(
        (r,) + tail for r in range(1, min(k, limit) + 1) for tail in parts(k - r, r)
    )


def labels(family, k):
    if family == "A":
        for a in range(k + 1):
            for top in parts(a, a):
                for bottom in parts(k - a, k - a):
                    yield top, bottom
    else:
        for shape in parts(k, k):
            yield shape, ()


def stats(pair):
    size = sum(map(sum, pair))
    hooks = 1
    content = 0
    for shape in pair:
        for i, r in enumerate(shape):
            for j in range(r):
                hooks *= r - j + sum(s > j for s in shape[i + 1 :])
                content += j - i
    quotient, remainder = divmod(factorial(size), hooks)
    check(not remainder)
    return quotient, 2 * content


def weight(pair, r):
    top, bottom = pair
    return top + (0,) * (r - len(top) - len(bottom)) + tuple(-x for x in bottom[::-1])


def traces_and_character(family, n, offset):
    """Evaluate the Laurent identities at rational split torus arguments."""
    r = n if family == "A" else n // 2
    torus = [fmpq(j + offset + 1, j + offset) for j in range(1, r + 1)]
    if family == "B":
        torus = [x * x for x in torus]
    v = 2 if family == "A" else 1
    T = sum(x + 1 / x for x in torus) + int(family == "B")
    S = (
        sum(x * x + 1 / (x * x) for x in torus)
        + int(family == "B")
        - {"A": 0, "B": 1, "C": -1, "D": 1}[family]
    )

    def alternant(pair):
        rows = []
        for i, w in enumerate(weight(pair, r), start=1):
            j = r - i + w
            if family == "A":
                row = [x**j for x in torus]
            elif family == "B":
                # Half powers evaluated using the original square roots.
                row = [
                    (x ** (j + 1) - x ** (-j)) / fmpq(h + offset + 1, h + offset)
                    for h, x in enumerate(torus, 1)
                ]
            elif family == "C":
                row = [x ** (j + 1) - x ** (-j - 1) for x in torus]
            else:
                row = [x**j + x ** (-j) for x in torus]
            rows.append(row)
        return fmpq_mat(rows).det()

    den = alternant(((), ()))
    return v, T, S, lambda p: alternant(p) / den


def characters():
    count = labels_seen = 0
    for family, n in (("A", 13), ("B", 13), ("C", 14), ("D", 14)):
        for offset in (1, 4):
            v, T, S, char = traces_and_character(family, n, offset)
            H = [fmpq(1), T]
            for j in range(1, 6):
                H.append(T * H[-1] - v * j * H[-2])
            for k in range(7):
                coef = fmpq(0)
                correction = fmpq(0)
                norm = norm2 = 0
                for pair in labels(family, k):
                    m, c = stats(pair)
                    z = char(pair)
                    coef += m * z
                    correction += m * c * z
                    norm += m * m
                    norm2 += (m * c) ** 2
                    labels_seen += 1
                check(coef == H[k], family, n, k)
                check(
                    correction == (k * (k - 1) * H[k - 2] * S if k >= 2 else 0),
                    family,
                    n,
                    k,
                )
                check(norm == factorial(k) * v**k, family, k)
                check(norm2 * v == 2 * k * (k - 1) * norm, family, k)
                count += 4
    print("Exact character and norm checks", count, "Weyl evaluations", labels_seen)


def dimension_gap(family, n, pair):
    unitary = family in ("U", "A")
    r = n if unitary else n // 2
    x = weight(pair, r)
    a = len(pair[0])
    b = len(pair[1])
    # Weyl dimension by the positive roots. Factors equal to one are skipped.
    indices = (
        (i, j) for i in range(r) for j in range(max(i + 1, 0 if i < a else r - b), r)
    )
    dim = prod(
        (fmpq(j - i + x[i] - x[j], j - i) for i, j in indices if x[i] != x[j]),
        start=fmpq(1),
    )
    if unitary:
        q = sum(y * (y + n - 1 - 2 * i) for i, y in enumerate(x))
        c = q / n if family == "U" else (q * n - sum(x) ** 2) / (n * n - 1)
    else:
        e = 2 if family == "C" else 0
        for i in range(a):
            for j in range(i + 1, r):
                d = n + e - 2 - i - j
                dim *= fmpq(d + x[i] + x[j], d)
            if family != "D":
                d = n + e - 2 - 2 * i
                dim *= fmpq(d + 2 * x[i], d)
        c = sum(y * (y + n + e - 2 - 2 * i) for i, y in enumerate(x)) / (n + e - 1)
    check(dim.q == 1, pair, n)
    return int(dim.p), c


def coefficients():
    # Compare coefficients at t=log(n), s=0, on a fixed set of
    # tensor degrees. This is not a bound for the entire density.
    for family in ("U", "A", "B", "C", "D"):
        last = None
        for n in (32, 128, 512):
            n += int(family == "B")
            t = log(n)
            err0 = err1 = 0.0
            for k in range(7):
                for pair in labels("A" if family == "U" else family, k):
                    dim, gap = dimension_gap(family, n, pair)
                    m, content = stats(pair)
                    leading = m / factorial(k)
                    for shift in (-1, 0, 1) if family == "U" else (0,):
                        charge = sum(pair[0]) - sum(pair[1])
                        exact = dim * exp(
                            -t * (gap + shift * shift + 2 * shift * charge / n)
                        )
                        base = 0 if shift else leading
                        corrected = (
                            leading / n
                            if shift
                            else leading * (1 - (t - 0.5) * content / n)
                        )
                        err0 += (exact - base) ** 2
                        err1 += (exact - corrected) ** 2
            err0, err1 = sqrt(err0), sqrt(err1)
            if last:
                check(err0 < last[0] and err1 < last[1], family, n)
            last = err0, err1
            print(
                family,
                n,
                "partial errors",
                f"{err0:.6g}",
                f"{err1:.6g}",
                "rescaled",
                f"{err0 * n / t:.6g}",
                f"{err1 * (n / t) ** 2:.6g}",
            )
            if n >= 128:
                check(err1 < err0)


def quarter():
    # In the vector normalization, at z_(n/4) the adjoint is
    # positive and the symmetric/exterior pair contributions are negative.
    for n in (16, 64, 256, 1024, 4096, 16384):
        dim0, c0 = dimension_gap("A", n, ((1,), (1,)))
        minus = [dimension_gap("A", n, (shape, ())) for shape in ((2,), (1, 1))]
        row = []
        for q in (0, 1):
            last = 0.0
            for j in (3, 4):
                t = j * log(n)
                positive = dim0**2 * c0**q * exp(-c0 * t)
                f = sum(2 * d * d * c**q * exp(-c * t) for d, c in minus) / positive - 1
                check(f > last, n, q, j)
                last = f
                row.append(f * n * n / (2 * t * t))
        print("Quarter turn, scaled degree two terms", n, *(f"{x:.5f}" for x in row))


if __name__ == "__main__":
    characters()
    coefficients()
    quarter()
