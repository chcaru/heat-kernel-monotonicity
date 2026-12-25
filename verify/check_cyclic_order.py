"""Exact checks for cyclic-order.tex.

Run with Python 3.12 and python-flint 0.9.0. For the coupling tests install
NumPy 2.4.4 and SciPy 1.17.1. The floating point solver only proposes supports.
Every probability and matrix identity is then verified over the rationals.
"""

from itertools import product
from functools import cache

import numpy as np
from flint import fmpq as Q, fmpq_mat as Mat
from scipy.optimize import linprog


def path_cost(v):
    return v[0] - sum(max(a - b, 0) for a, b in zip(v, v[1:]))


def variation(v):
    return sum(max(a - b, 0) for a, b in zip(v, v[1:] + v[:1]))


def rate(w):
    """Minimize the two open-path costs over interval cuts; check Euler steps."""
    n = len(w)
    best = None
    scale = 1 + 3 * max(map(sum, w))
    for start in range(n):
        p = list(range(start, n)) + list(range(start))
        for end in range(1, n):
            # The complementary interval has the same coefficient.
            if 0 not in p[:end]:
                continue
            left = p[:end]
            right = p[end:]
            a = [sum(w[i][j] for j in right) for i in left]
            b = [sum(w[i][j] for j in left) for i in right]
            c = path_cost(a) + path_cost(b)
            direct = variation([scale - x for x in a] + b)
            assert direct == scale - c
            if best is None or c < best:
                best = c
    return best


def circle(points, period, k):
    return [
        [0 if x == y else k(min(abs(x - y), period - abs(x - y))) for y in points]
        for x in points
    ]


def universal():
    # Integral data at the nonzero distances. Extend constantly to 0,
    # linearly between increasing distances and by reflection.
    total = ordered = negative = 0
    for values in product(range(3), repeat=4):
        up = sum(max(b - a, 0) for a, b in zip(values, values[1:]))
        bound = values[-1] - 2 * up
        assert (bound == min(values)) == (up == 0)
        for bits in range(1, 128):
            pts = [0] + [i + 1 for i in range(7) if bits >> i & 1]
            w = circle(pts, 8, lambda d: values[d - 1])
            v = rate(w)
            assert v >= len(w) * bound
            negative += v < 0
            total += 1
            if up == 0:
                check_generator(w, min(values))
                ordered += 1
        # A complementary cluster of M labels at the cut gives an upper
        # witness for the limiting rate. The diagonal weights are immaterial.
        x = list(values) + list(values[-2::-1])
        assert path_cost(x) == bound
        count = 2000
        a = path_cost([count * q for q in x])
        b = path_cost([sum(x)] * count)
        assert a + b == count * bound + sum(x)
    print(f"grid tests {total}, monotone {ordered}, negative rates {negative}")

    # A genuine strict expansion on eleven distinct sites, k(d) = 1 + 2d,
    # using 10000 as the length of a half-circle and the unit of weight.
    points = [-7, -5, -3, -1, 1, 3, 5, 7, 500, 10000, 19500]
    w = circle(points, 20000, lambda d: 10000 + 2 * d)
    v = rate(w)
    direct = variation(
        [
            10000000 * (i >= 8)
            - sum(w[i][j] * ((i >= 8) - (j >= 8)) for j in range(11))
            for i in range(11)
        ]
    )
    assert v < 0 and direct > 10000000
    print(f"eleven-site rate {Q(v, 10000)}, witness variation {Q(direct, 10000000)}")


def columns(phi):
    n = len(phi)
    # Lift increments with sum n. Put the jump last for a constant map.
    hops = [(phi[(i + 1) % n] - phi[i]) % n for i in range(n)]
    if not any(hops):
        hops[-1] = n
    assert sum(hops) == n
    psi = [None] * n
    for i, amount in enumerate(hops):
        for j in range(amount):
            k = (phi[i] + j) % n
            assert psi[k] is None
            psi[k] = i
    assert all(x is not None for x in psi)
    asc = sum((psi[(i + 1) % n] - psi[i]) % n for i in range(n))
    assert asc in (0, n)
    for j in range(n):
        v = [int(i == j) for i in range(n)]
        a = [v[phi[(i + 1) % n]] - v[phi[i]] for i in range(n)]
        b = [0] * n
        for k, t in enumerate(psi):
            b[t] += v[(k + 1) % n] - v[k]
        assert a == b
    return tuple(psi)


def check_generator(w, m):
    n = len(w)
    recovered = [[int(i != j) * m for j in range(n)] for i in range(n)]
    for j in range(n):
        levels = sorted({m} | {w[i][j] for i in range(n) if i != j})
        assert levels[0] == m
        for a, b in zip(levels, levels[1:]):
            phi = tuple(j if i == j or w[i][j] >= b else i for i in range(n))
            columns(phi)
            for i, t in enumerate(phi):
                if i != t:
                    recovered[i][t] += b - a
    assert recovered == w


def unit(n):
    return Mat([[int(i == j) for j in range(n)] for i in range(n)])


def diff(n):
    return Mat(
        [[int((i + 1) % n == j) - int(i == j) for j in range(n)] for i in range(n)]
    )


def op(p):
    return Mat([[int(t == j) for j in range(len(p))] for t in p])


@cache
def maps(n):
    """Generate compositions of elementary collapses, starting at the identity."""
    first = tuple(range(n))
    found = {first}
    elements = [first]
    for p in elements:
        for i in range(n):
            for sign in [-1, 1]:
                r = list(p)
                r[i] = r[(i + sign) % n]
                q = tuple(r)
                if q not in found:
                    found.add(q)
                    elements.append(q)
    tab = [[int(p[i] == j) for p in elements] for i in range(n) for j in range(n - 1)]
    tab.append([1] * len(elements))
    return elements, np.array(tab, dtype=float)


def certify(r):
    """Find a small support, then solve again and verify over Q."""
    from scipy.linalg import qr

    n = r.nrows()
    elements, table = maps(n)
    rhs = [r[i, j] for i in range(n) for j in range(n - 1)] + [Q(1)]
    b = np.array([float(x) for x in rhs])
    for seed in range(6):
        obj = np.random.default_rng(200 + seed).random(len(elements))
        lp = linprog(
            obj,
            A_eq=table,
            b_eq=b,
            method="highs-ds",
            options={
                "primal_feasibility_tolerance": 1e-10,
                "dual_feasibility_tolerance": 1e-10,
            },
        )
        if not lp.success:
            continue
        idx = np.nonzero(lp.x > 0)[0].tolist()
        block = table[:, idx]
        rows = qr(block.T, pivoting=True, mode="economic")[2][: len(idx)].tolist()
        a = Mat(block[rows, :].astype(int).tolist())
        if a.det() == 0:
            continue
        vals = a.solve(Mat([[rhs[i]] for i in rows])).entries()
        if min(vals) < 0 or sum(vals) != 1:
            continue
        p = Mat(n, n)
        dual = Mat(n, n)
        for w, k in zip(vals, idx):
            phi = elements[k]
            p += op(phi) * w
            dual += op(columns(phi)).transpose() * w
        if p != r:
            continue
        assert diff(n) * r == dual * diff(n)
        return len(vals)
    raise ArithmeticError(f"no verified support in size {n}")


def layered():
    # Bounded tail, discrete second differences. The values at consecutive
    # sites are related by (2 I + B_i - Q_{i+1}) Q_i = I.
    count = noncomm = support = 0
    for n in range(2, 7):
        identity = unit(n)
        flat = Mat([[Q(1, n)] * n for _ in range(n)])
        rng = np.random.default_rng(482 + n)
        transfers = []
        following = identity
        q = Q(1)
        for r in reversed(range(4)):
            xy = sorted(rng.choice(48, n, replace=False).tolist())
            w = circle(xy, 48, lambda d: 25 - d)
            check_generator(w, 1)
            L = Mat(
                [
                    [sum(w[i]) if i == j else -w[i][j] for j in range(n)]
                    for i in range(n)
                ]
            )
            factor = Q(1, 50 * n)
            Qr = (2 * identity + L * factor - following).inv()
            q = 1 / (2 + n * factor - q)
            assert Qr == Qr.transpose() and Qr * flat == flat
            transfers.append((Qr, q))
            following = Qr
        P = identity
        b = Q(1)
        for Qr, q in reversed(transfers):
            P = Qr * P
            b *= q
            if P != P.transpose():
                noncomm += 1
            R = (P - flat * (1 - b)) * (1 / b)
            for matrix in (R, R.transpose()):
                support = max(support, certify(matrix))
                count += 1
    assert noncomm > 0
    print(
        f"exact coupling certificates {count}, max support {support}, nonsymmetric products {noncomm}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("checks need assertions enabled")
    universal()
    layered()
