"""Independent checks for character-ratios.tex, using python-flint 0.9.0.

Exact Jacobi coefficients use the triangular differential operator in
exponential coordinates. The HCIZ tests use a determinant and its jets.
Neither approach uses parabolic propagation of matrix inequalities.
"""

from collections import Counter, defaultdict
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, product
from math import prod
from random import Random

from flint import arb, arb_mat, ctx, fmpq as Q, fmpq_mat
from check_heat_hessian import roots, pd


def exact_pd(A):
    assert A == A.transpose()
    for i in range(1, A.nrows() + 1):
        assert fmpq_mat([row[:i] for row in A.tolist()[:i]]).det() > 0


def coeffs(fam, lam, k):
    """Return coefficients keyed by the simple-root deficit from lam.

    lam is specified by its Dynkin labels. Each root of squared norm r
    has multiplicity k[r]. For a pair of exponents nu and s_alpha nu
    with m = <nu,alpha^vee> > 0, the intermediate string terms all
    receive 2 k_alpha <nu,alpha> times the shared coefficient. Their
    norm deficit increases strictly, by r*j*(m-j) at step j.
    """
    n = len(lam)
    G, pos, _ = roots(fam, n)
    R = []
    for a in pos:
        Ga = tuple(sum(x * y for x, y in zip(a, row)) for row in G)
        r = sum(x * y for x, y in zip(a, Ga))
        twice = sum(x * y * row[i] for i, (x, y, row) in enumerate(zip(a, lam, G)))
        assert twice % r == 0
        R.append((a, Ga, r, twice, k[r]))

    def row(c, data):
        a, Ga, r, twice, kr = data
        d = twice - 2 * sum(b * u for b, u in zip(c, Ga))
        assert d % r == 0
        return a, r, d // r, kr * d, kr * (twice - abs(d))

    highest = {(0,) * n}
    work = list(highest)
    while work:
        c = work.pop()
        for t in R:
            a, _, m, _, _ = row(c, t)
            b = tuple(x + m * y for x, y in zip(c, a))
            if b not in highest:
                highest.add(b)
                work.append(b)

    rhs = defaultdict(Q)
    queue = []
    seen = set(highest)
    for c in highest:
        heappush(queue, (0, c))
    result = {}
    while queue:
        deficit, c = heappop(queue)
        assert c not in result and min(c) >= 0
        rows = [row(c, t) for t in R]
        denom = deficit + sum(s[-1] for s in rows) / 2
        if deficit:
            assert denom > 0
            val = rhs[c] / denom
        else:
            assert denom == 0
            val = Q(1)
        assert val > 0
        result[c] = val
        for a, r, m, u, _ in rows:
            for j in range(1, m):
                b = tuple(x + j * y for x, y in zip(c, a))
                if b not in seen:
                    seen.add(b)
                    heappush(queue, (deficit + j * (m - j) * r, b))
                rhs[b] += u * val
    # Check the Weyl dimension formula for characters.
    if fam != "BC" and all(t[-1] == 1 for t in R):
        dim = Q(1)
        for a, _, _, twice, _ in R:
            rho2 = sum(b * G[i][i] for i, b in enumerate(a))
            dim *= Q(twice + rho2, rho2)
        assert sum(result.values()) == dim
    return result


def cov(co, z):
    """Covariance in deficit coordinates for exp(alpha_i(x)) = z_i."""
    n = len(z)
    total = Q(0)
    b = [Q(0) for _ in z]
    M = [[Q(0) for _ in z] for _ in z]
    for a, mass in co.items():
        w = mass / prod(t**i for i, t in zip(a, z))
        total += w
        for i in range(n):
            if a[i]:
                b[i] += w * a[i]
                for j in range(n):
                    M[i][j] += w * (a[i] * a[j])
    return fmpq_mat([
        [(u * total - b[i] * b[j]) / total**2 for j, u in enumerate(row)]
        for i, row in enumerate(M)
    ])


def check_jacobi(cnt):
    for fam, n in [
        ("A", 1), ("A", 2), ("A", 3), ("A", 4), ("B", 3), ("C", 3),
        ("D", 4), ("F", 4), ("G", 2), ("BC", 1), ("BC", 2), ("BC", 3),
    ]:
        scale = 2 if fam == "BC" else 1
        mu = [0] * (n - 1) + [scale]
        for unequal in (False, True):
            if fam == "BC":
                k = {1: Q(13, 25) if unequal else Q(1), 2: Q(3, 2), 4: Q(1, 2)}
            else:
                k = {i: Q(5 + i, 5) if unequal else Q(1) for i in (1, 2, 4, 6)}
            base = coeffs(fam, mu, k)
            nodes = sorted(set([
                (1,) * n, tuple(range(2, n + 2)),
                tuple(1 + i % 2 for i in range(n)),
                tuple(1 + (i + 1) % 2 for i in range(n)),
            ]))
            base_cov = [(z, cov(base, z)) for z in nodes]
            for j in range(n):
                lam = mu[:]
                lam[j] += scale if j == n - 1 else 1
                shifted = coeffs(fam, lam, k)
                cnt["weight lists"] += 1
                for z, B in base_cov:
                    exact_pd(cov(shifted, z) - B)
                    cnt["Jacobi covariance differences"] += 1

    # Two-box Jack polynomial above the threshold and unordered Schur gaps.
    def single(fam, lam, k, z):
        return cov(coeffs(fam, lam, {2: Q(k)}), z)

    assert (single("A", [2], Q(1, 2), (128,)) -
            single("A", [1], Q(1, 2), (128,)))[0, 0] < 0
    bad = single("A", [3, 0], 1, (32, 16)) - single("A", [1, 1], 1, (32, 16))
    assert bad[1, 1] < 0
    cnt["exact failures"] += 2


def check_unitary(cnt):
    """Differentiate log det[exp(y_i x_j)] in both sets of variables."""
    rng = Random(77)
    for n in range(2, 10):
        rg = range(n)

        def diag(a):
            return arb_mat([[a[i] * int(i == j) for j in rg] for i in rg])

        def lap(M, dM=None):
            A = [[arb(0) for i in rg] for j in rg]
            for i, j in combinations(rg, 2):
                if dM is None:
                    v = M[i, j] * M[j, i]
                else:
                    v = dM[i, j] * M[j, i] + M[i, j] * dM[j, i]
                A[i][j] = A[j][i] = -v
                A[i][i] += v
                A[j][j] += v
            return arb_mat(A)

        def test(A, B, C, label):
            # Each scalar coordinate kills the tested quadratic form.
            Q = [(i, j) for i in (0, 1) for j in range(n - 1)]
            W = [[A, B], [B.transpose(), C]]
            pd([[W[i][k][j, h] for k, h in Q] for i, j in Q])
            cnt[label] += 1

        for case in range(20):
            x, y = ([arb(i) / 13 for i in sorted(rng.sample(range(71), n))]
                    for _ in range(2))
            E = arb_mat([[(a * b).exp() for b in x] for a in y])
            R = E.inv()
            X, Y = diag(x), diag(y)
            M, N = R * Y * E, E * X * R
            L = E + Y * E * X - E * X * M
            B = arb_mat([[R[i, j] * L[j, i] for j in rg] for i in rg])
            for i in rg:
                assert sum(B[i, j] for j in rg).contains(1)
                assert sum(B[j, i] for j in rg).contains(1)
                for j in rg:
                    assert B[i, j] > 0
                    cnt["positive entries"] += 1
            test(-lap(M), diag([1] * n) - B, -lap(N), "joint concavity")
            for j in range(1, n):
                P = diag([int(i >= j) for i in rg])
                dE, dR = Y * E * P, -M * P * R
                dM = M * M * P - M * P * M
                dN = (dE * X + E * P) * R + E * X * dR
                dL = (dE + Y * dE * X + Y * E * P
                      - dE * X * M - E * P * M - E * X * dM)
                dB = arb_mat([[dR[i, k] * L[k, i] + R[i, k] * dL[k, i]
                               for k in rg] for i in rg])
                test(lap(M, dM), dB, lap(N, dN), "joint third derivatives")


def check_rank_one(cnt):
    """Power series for F and Cauchy tail bounds for four coefficients."""
    from flint import arb_series
    from math import comb

    ctx.cap = 4
    N = 320

    def jet(p, b, x, y, dx, dy):
        rho = p / 2 + b
        c = p + b + arb(1) / 2
        radius = arb(1) / 16
        q = ((x + radius) / 2).sinh()**2
        assert rho + y + radius < 8 and c >= 1
        # On |t|<=radius, |term_m| <= binom(m+7,7)^2 q^m.
        ratio = q * (arb(N + 8) / (N + 1))**2
        assert ratio < 1
        tail = comb(N + 7, 7)**2 * q**N / (1 - ratio)
        X, Y = arb_series([x, dx]), arb_series([y, dy])
        a = (X / 2).exp() - (-X / 2).exp()
        d = X.exp() - (-X).exp()
        z = -a * a / 4
        val = arb_series([1])
        term = arb_series([1])
        for m in range(N - 1):
            term *= z * ((rho + m)**2 - Y * Y) / ((c + m) * (m + 1))
            val += term
        val += arb_series([arb(0, tail / radius**j) for j in range(4)])
        L = a.log() * p + d.log() * b + val.log()
        # The c-function factors have arguments 2y and y+p/2.
        for s, k in [(Y * 2, p), (Y + p / 2, b)]:
            L += (s + k).lgamma() - s.lgamma()
        return 2 * L[2], 6 * L[3]

    for pp, bb in [(1, 0), ("3/2", 0), (2, 0), ("13/25", "1/2"),
                   (1, "1/2"), (2, "3/2"), ("1/2", 2)]:
        p, b = arb(pp), arb(bb)
        for xx, yy in product([1, 3, 4, 5], [1, 2, 6, 10]):
            x, y = arb(xx) / 4, arb(yy) / 4
            xx2, xxx = jet(p, b, x, y, 1, 0)
            yy2, yyy = jet(p, b, x, y, 0, 1)
            v, r = jet(p, b, x, y, 1, 1)
            w, s = jet(p, b, x, y, 1, -1)
            xy = (v - w) / 4
            assert ((v + w) - 2 * (xx2 + yy2)).contains(0)
            xxy = (r - s - 2 * yyy) / 6
            xyy = (r + s - 2 * xxx) / 6
            assert 0 < xy < 1
            pd([[-xx2, 1 - xy], [1 - xy, -yy2]])
            pd([[xxx, xxy], [xxy, xyy]])
            pd([[xxy, xyy], [xyy, yyy]])
            cnt["hypergeometric triples"] += 1

    # k=0 and k=1/2 in the rational rank-one case at xy=4.
    r = arb(4)
    for k, slope in [(0, r.tanh()), (arb("1/2"), r.bessel_i(1) / r.bessel_i(0))]:
        assert slope + r * (1 - 2 * k * slope / r - slope**2) > 1
        cnt["mixed bound failures"] += 1


@cache
def tableaux(shape):
    """Independent Schur coefficients from successive horizontal strips."""
    if len(shape) == 1:
        return {shape: 1}
    ans = Counter()
    for row in product(*(range(b, a + 1) for a, b in zip(shape, shape[1:]))):
        added = sum(shape) - sum(row)
        for wt, multiplicity in tableaux(row).items():
            ans[wt + (added,)] += multiplicity
    return ans


def check_tableaux(cnt):
    for n in range(2, 7):
        for column in range(1, n):
            mu = tuple(int(i < 2) + int(i == 0) for i in range(n))
            lam = tuple(a + (i < column) for i, a in enumerate(mu))
            labels = [a - b for a, b in zip(lam, lam[1:])]
            actual = coeffs("A", labels, {2: Q(1)})
            expected = {}
            for wt, value in tableaux(lam).items():
                c = tuple(sum(lam[:i]) - sum(wt[:i]) for i in range(1, n))
                assert c not in expected
                expected[c] = value
            assert actual == expected
            cnt["tableau lists"] += 1


def main():
    cnt = Counter()
    check_tableaux(cnt)
    check_jacobi(cnt)
    ctx.prec = 700
    check_unitary(cnt)
    ctx.prec = 280
    check_rank_one(cnt)
    print(dict(cnt))
    print("PASS")


if __name__ == "__main__":
    main()
