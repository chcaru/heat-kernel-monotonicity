"""Independent rank-two spectral checks for time-concavity.tex.

python-flint 0.9.0. The angular variables are sin^2 of the
principal angles of a quaternionic two-plane. All polynomial
eigenvectors and integrals used for normalization are rational.
"""

from collections import Counter, defaultdict
from functools import cache
from math import comb, prod
from flint import arb, ctx, fmpq as Q


def indices(bound):
    for degree in range(bound):
        for u in range((degree + 1) // 2, degree + 1):
            yield u, degree - u


def orbit(index):
    a, b = index
    return ((a, b),) if a == b else ((a, b), (b, a))


def eigen(p, u, v):
    return u * (u + 2 * p + 3) + v * (v + 2 * p - 1)


@cache
def apply_generator(p, u, v):
    # Generator / 4 on a monomial orbit sum. Use one factor
    # z(1-z)/(z-w) for the repulsion and its transpose.
    a = 2 * p - 3
    R = Counter()
    skew = Counter()
    for i, j in orbit((u, v)):
        if i:
            R[i - 1, j] += i * (i + a)
        if j:
            R[i, j - 1] += j * (j + a)
        R[i, j] -= i * (i + a + 2) + j * (j + a + 2)
        skew[i, j] += 4 * (i - j)
        skew[i + 1, j] -= 4 * i
        skew[i, j + 1] += 4 * j
    for (i, j), c in skew.items():
        assert skew[j, i] == -c
        for h in range(i - j):
            R[i - 1 - h, j + h] += c
    assert R.pop((u, v), 0) == -eigen(p, u, v)
    return [(ij, c) for ij, c in R.items() if ij[0] >= ij[1] and c]


@cache
def moment(p, i, j):
    # Unnormalized moment on the square with the Vandermonde fourth power.
    def beta(k):
        return Q(1, (k + 2 * p - 2) * (k + 2 * p - 1))

    return sum((-1) ** h * comb(4, h) * beta(i + h) * beta(j + 4 - h) for h in range(5))


def rising(z, k):
    return prod((z + i for i in range(k)), start=Q(1))


def mult(p, u, v):
    # The general root norm factors, including the short-root term.
    ans = Q(1)
    for weight, r, m, half in [
        (u - v, 2, 4, 0),
        (u + v, 2 * p + 1, 4, 0),
        (2 * u, 2 * p + 3, 4 * (p - 2), 0),
        (2 * v, 2 * p - 1, 4 * (p - 2), 0),
        (u, Q(2 * p + 3, 2), 3, 4 * (p - 2)),
        (v, Q(2 * p - 1, 2), 3, 4 * (p - 2)),
    ]:
        if not m:
            continue
        a = r + Q(half, 4)
        b = r - Q(half, 4) + 1 - Q(m, 2)
        assert a >= 1 and b >= 1
        for z in (a, b):
            ans *= rising(z + Q(m, 2), weight) / rising(z, weight)
    return ans


def jacobi(p, labels, k):
    # Eigenfunctions triangular in total degree and then first exponent.
    u, v = labels[k]
    E = eigen(p, u, v)
    work = defaultdict(Q)
    work[u, v] = Q(1)
    coeff = {}
    for i, j in reversed(labels[: k + 1]):
        value = work.get((i, j))
        if not value:
            continue
        if (i, j) != (u, v):
            assert i <= u and eigen(p, i, j) < E
            value /= eigen(p, i, j) - E
        coeff[i, j] = value
        for ij, c in apply_generator(p, i, j):
            work[ij] += c * value
    # Pair with the top monomial using orthogonality to lower ones.
    inner = sum(
        c * moment(p, i + u, j + v) for pair, c in coeff.items() for i, j in orbit(pair)
    )
    norm = inner * len(orbit((u, v)))
    constant = coeff[0, 0]
    dim = constant**2 * moment(p, 0, 0) / norm
    assert dim == mult(p, u, v) and dim.denominator == 1
    return 4 * E, int(dim), {ij: c / constant for ij, c in coeff.items()}


def angular(pair):
    return [arb.pi() * x / 16 for x in pair]


def evaluations(labels, polynomials, pair):
    angles = angular(pair)
    powers = []
    for x in angles:
        a = x.sin() ** 2
        b = x * (2 * x).sin()
        row = [(arb(1), arb(0))]
        for _ in range(max(labels)[0]):
            v, d = row[-1]
            row.append((v * a, d * a + v * b))
        powers.append(row)
    monomial = {}
    for ij in labels:
        value, deriv = arb(0), arb(0)
        for i, j in orbit(ij):
            f, df = powers[0][i]
            g, dg = powers[1][j]
            value += f * g
            deriv += df * g + f * dg
        monomial[ij] = (value, deriv)
    out = []
    for _, _, terms in polynomials:
        value, deriv = arb(0), arb(0)
        for ij, c in terms.items():
            f, df = monomial[ij]
            value += c * f
            deriv += c * df
        out.append((value, deriv))
    return out


def tail(t, N):
    # All terms for each omitted degree k and the first two
    # time derivatives or first radial derivative are bounded by
    # (k+1)*(1+2k)^24 * (4k(k+9))^2 * exp(-2*t*k^2).
    a = (N + 1) * (1 + 2 * N) ** 24 * (4 * N * (N + 9)) ** 2 * (-2 * t * N * N).exp()
    assert (arb(29) / N - 4 * t * N).exp() < arb(1) / 2
    return arb(0, 2 * a)


def jacobian(p, pair):
    x, y = angular(pair)
    v = arb(0)
    for a, m in [
        (x - y, 4),
        (x + y, 4),
        (2 * x, 3),
        (2 * y, 3),
        (x, 4 * (p - 2)),
        (y, 4 * (p - 2)),
    ]:
        v += m * (a.cot() * a - 1) / 2
    return v


def rank_two(p, N, counts):
    labels = list(indices(N))
    polys = [jacobi(p, labels, k) for k in range(len(labels))]
    counts["spectral norms"] += len(labels)
    interior = [(2, 1), (4, 1), (4, 2), (6, 2), (6, 5), (7, 5)]
    ends = [(0, 0), (3, 0), (4, 4), (6, 3), (8, 1), (8, 8)]
    vals = {a: evaluations(labels, polys, a) for a in set(interior + ends)}
    for idx, (lam, dim, _) in enumerate(polys):
        assert (vals[0, 0][idx][0] - 1).contains(0)
    d = 8 * p
    h = Q(d * 4 * (p + 3), 6)
    for tt in [Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(1), Q(2)]:
        t = arb(tt)
        err = tail(t, N)
        weights = [(lam, dim * (-t * lam).exp()) for lam, dim, _ in polys]
        for endpoint in ends:
            H, Ht, Htt = err, err, err
            terms = []
            for (lam, w), (f, _) in zip(weights, vals[endpoint]):
                a = w * f
                H += a
                Ht -= a * lam
                Htt += a * lam**2
                terms.append((lam, a))
            assert H > 0
            u = Ht / H
            curvature = t * t * (Htt / H - u * u) + 2 * t * u + Q(d, 2) - 2 * h * t
            assert curvature < 0, (p, t, endpoint, curvature)
            counts["sharp curvature"] += 1
            previous = None
            for ij in interior:
                H, Ht, rad = err, err, err
                for (lam, w), (f, df) in zip(terms, vals[ij]):
                    a = w * f
                    H += a
                    Ht -= lam * a
                    rad += w * df
                assert H > 0
                # Partial_T log Theta at fixed z=T*x, with T=1/t.
                sq = sum(x * x for x in angular(ij))
                D = (
                    -d * t / 2
                    - sq / 4
                    + t * t * h
                    - t * jacobian(p, ij)
                    - t * t * Ht / H
                    - t * rad / H
                )
                if previous is not None:
                    assert D > previous, (p, t, endpoint, ij, D, previous)
                    counts["ratio comparisons"] += 1
                previous = D


def main():
    ctx.prec = 400
    counts = Counter()
    for p in (2, 3):
        rank_two(p, 40, counts)
    print(dict(counts))
    print("PASS")


if __name__ == "__main__":
    main()
