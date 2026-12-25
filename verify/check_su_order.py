"""Exact checks for the two-column elimination in su-order.tex.

Use Python 3.12 and python-flint 0.9.0. Use exact integer and rational comparisons.
The evaluations in w^{-1} cover more nodes than the polynomial degree.
"""

from flint import fmpz_mat
from functools import lru_cache
from math import comb, gcd


def minors(entry, h, w, max_order):
    # Small windows of solid minors, including the band edges.
    cnt = 0
    for r in range(1, min(h, w, max_order) + 1):
        for i in range(h - r + 1):
            for j in range(w - r + 1):
                block = fmpz_mat(
                    [[entry(i + a, j + b) for b in range(r)] for a in range(r)]
                )
                assert block.det() >= 0
                cnt += 1
    return cnt


def check(n, L, asymmetric):
    m = n - 1
    N = n + 1
    d = m * L // 2
    assert L % 2 == 0
    # The m+2 free targets are interspersed with m fixed targets.
    # All target residues are beyond the last source in a cell.
    free = [N + 2 * i for i in range(m + 2)]
    fixed = [N + 1 + 2 * i for i in range(m)]
    B = N + 2 * m + 4
    J = (L + 1) * B - 1
    values = [comb(J, k) * (2 ** (J - k) if asymmetric else 1) for k in range(J + 1)]

    def K(t, s):
        cell, slot = divmod(s, N)
        k = t - B * cell - slot
        return values[k] if 0 <= k <= J else 0

    G = []
    for a in [0, 1]:
        rows = [
            [K(t * B + x, s) for s in range(a, N * (d + 1) - 1 + a)]
            for t in range(d + L + 1)
            for x in fixed
        ]
        F = fmpz_mat(rows)
        ker, rank = F.nullspace()
        assert rank == 1
        v = [int(ker[k, 0]) for k in range(ker.nrows())]
        # Rescale each family by a positive constant to keep entries small.
        norm = (1 if v[0] > 0 else -1) * gcd(*v)
        v = [x // norm for x in v]
        assert all(x * ((-1) ** k) > 0 for k, x in enumerate(v))
        G.append([0] * a + v + [0] * (1 - a))

    def R(s, p):
        c, a = divmod(p, 2)
        k = s - N * c
        return abs(G[a][k]) if 0 <= k < len(G[a]) else 0

    @lru_cache(None)
    def tagged(v, h, a):
        e = sum(x < v for x in fixed)
        return (-1) ** ((m * h + e) % 2) * sum(
            K(h * B + v, s) * u for s, u in enumerate(G[a])
        )

    def Z(x, p):
        t, b = divmod(x, len(free))
        c, a = divmod(p, 2)
        return tagged(free[b], t - c, a)

    def M(i, j):
        k, a = divmod(i, 2)
        p, b = divmod(j, 2)
        return R(-N * p + (N - 1) * (1 - b), -2 * k + 1 - a)

    for i in range(-3, 4):
        for j in range(i - 2 * d - 3, i + 4):
            assert (M(i, j) > 0) == (0 <= i - j <= 2 * d)
    counts = [
        minors(R, (d + 3) * N, 6, 6),
        minors(Z, (d + L + 3) * len(free), 6, 6),
        minors(M, 2 * d + 7, 7, 7),
    ]

    def fold(v, u):
        return [
            sum(K(v, -N * ell + k) * (((-1) ** m) * u) ** ell for ell in range(L + 1))
            for k in range(N)
        ]

    # Values of c times the common denominator are checked without division.
    identities = 0
    for u in range(n * L + 1):
        F = [fold(v, u) for v in fixed]
        H = fmpz_mat([row[1:-1] for row in F]).det()
        Q = [
            [sum(R(N * ell + r, a) * u**ell for ell in range(d + 1)) for a in [0, 1]]
            for r in range(N)
        ]
        H1 = fmpz_mat([[Q[r][a] for r in (N - 1, 0)] for a in (1, 0)]).det()
        if u == 0:
            assert H > 0 and H1 > 0
            num, den = H1, H
        assert den * H1 == num * H
        for r in range(N):
            for s in range(r + 1, N):
                lhs = (Q[r][0] * Q[s][1] - Q[r][1] * Q[s][0]) * den
                rhs = (
                    fmpz_mat(
                        [[z for k, z in enumerate(row) if k not in (r, s)] for row in F]
                    ).det()
                    * num
                )
                assert lhs == rhs
                identities += 1
        for v in free:
            e = sum(x < v for x in fixed)
            Z0, Z1 = [
                sum(tagged(v, ell, a) * u**ell for ell in range(d + L + 1))
                for a in (0, 1)
            ]
            for r in range(N):
                A = (-1) ** (m - e) * fmpz_mat(
                    [row[:r] + row[r + 1 :] for row in F + [fold(v, u)]]
                ).det()
                assert num * A == den * (Z0 * Q[r][1] + Z1 * Q[r][0])
                identities += 1

    print(
        "walk",
        n,
        L,
        asymmetric,
        "solid minors",
        counts,
        "polynomial checks",
        identities,
        flush=True,
    )
    return sum(counts), identities


def factors(r):
    # Exact rational arithmetic. Let w^{-1} be the polynomial variable.
    from flint import fmpq, fmpq_mat, fmpq_poly
    from itertools import combinations

    ind = fmpq_poly([0, 1])
    one = fmpq_poly([1])
    zero = fmpq_poly()
    pairs = [(fmpq(1 + k), fmpq(3 + 2 * k)) for k in range(r)]

    def folded(seq):
        a, b, c, d = one, zero, zero, one
        for u, v in seq:
            a, b, c, d = a + v * b, b + u * ind * a, c + v * d, d + u * ind * c
        return a, b, c, d

    def move(seq, p):
        seq = list(seq)
        for i in range(p, len(seq) - 1):
            (a, b), (c, d) = seq[i : i + 2]
            A, B = a + c, b + d
            seq[i : i + 2] = [(A * d / B, B * c / A), (A * b / B, B * a / A)]
        return seq

    def last(seq, root):
        p = next(i for i, (a, b) in enumerate(seq) if a * b == root)
        ans = move(seq, p)
        assert ans[-1][0] * ans[-1][1] == root and folded(ans) == folded(seq)
        return ans

    def column(vals):
        return [vals[slot][k] for k in range(r + 2) for slot in range(2)]

    A, B, C, D = folded(pairs)
    data = {}
    for a, b in pairs:
        beta = a * b
        seq = last(pairs, beta)
        u, v = seq[-1]
        P, _, Q, _ = folded(seq[:-1])
        X, Y = u * ind * P, u * ind * Q
        assert (beta * ind - 1) * X == beta * ind * (B - A / v)
        assert (beta * ind - 1) * Y == beta * ind * (D - C / v)
        data[beta] = (X, Y)

    tests = 0
    for k in range(1, r + 1):
        for chosen in combinations(sorted(data, reverse=True), k):
            left = pairs[:]
            tail = []
            for beta in chosen:
                seq = last(left, beta)
                tail.insert(0, seq.pop())
                left = seq
            assert folded(left + tail) == (A, B, C, D)
            H, I1, J, K = folded(tail)
            cols = [column((H, J)), column((I1, K))]
            for beta in chosen:
                seq = last(tail, beta)
                a, b = seq.pop()
                P, _, Q, _ = folded(seq)
                X, Y = a * ind * P, a * ind * Q
                c, d, e, f = folded(left)
                assert data[beta] == (c * X + d * Y, e * X + f * Y)
                col = column((X, Y))
                assert all(z >= 0 for z in col)
                cols.append(col)
            assert all(all(z == 0 for z in col[k + 2 :]) for col in cols)
            assert fmpq_mat([col[: k + 2] for col in cols]).det() > 0
            tests += 1
    return tests


if __name__ == "__main__":
    checks = [check(n, L, (n + L // 2) % 2) for n in range(2, 8) for L in (2, 4)]
    print("total", *[sum(q) for q in zip(*checks)])
    print("root subsets", sum(factors(r) for r in range(1, 10)))
