"""Adjoint type C3, all six cases. Python 3.12 with python-flint 0.9.0.

Run without arguments for the whole calculation. Case indices 0 to 5
select individual rows of the paper. Include 'time' with indices or
'all' to run only the univariate tests.
"""

from functools import lru_cache
from collections import Counter, defaultdict
from itertools import permutations
from flint import fmpq as F
from math import isqrt
from check_psp3 import ROOTS, size, demand, bernstein
from check_isolated import cover_tetrahedra, symmetric, DEN, PI, PAIRS
from sys import argv
from flint import arb, arb_mat, ctx

ctx.prec = 144


def dot(a, b):
    return sum(i * j for i, j in zip(a, b))


def weights(k):
    for i in range(1, k + 1):
        for j in range(i + 1):
            for h in range(j + 1):
                if (i + j + h) % 2 == 0:
                    yield i, j, h


class C3:
    def __init__(self, m, ell):
        self.rho = (2 * m + ell, m + ell, ell)
        self.roots = [(a, ell if size(a) == 4 else m) for a in ROOTS]
        self.first = self.cas((1, 1, 0))
        self.form = []
        for a, M in self.roots:
            demand(2 * dot(a, self.rho) % size(a) == 0)
            x = 2 * dot(a, self.rho) // size(a)
            self.form.append((a, [x] + [x + 2 * j - M for j in range(1, M)]))
        self.scale = self.dimension((1, 1, 0))

    @lru_cache(None)
    def cas(self, a):
        return size(a) + dot(a, self.rho)

    def dimension(self, a):
        # Product using twice the Jacobi parameters and twice the frequency shift.
        num = den = 1
        for r, entries in self.form:
            demand(4 * dot(r, a) % size(r) == 0)
            shift = 4 * dot(r, a) // size(r)
            for v in entries:
                num *= v + shift
                den *= v
        demand(num % den == 0, a, num, den)
        return num // den

    @lru_cache(None)
    def down(self, a):
        out = Counter()
        for r, m in self.roots:
            inner = dot(r, a)
            for h in range(1, 2 * inner // size(r)):
                nu = tuple(sorted((abs(i - h * j) for i, j in zip(a, r)), reverse=True))
                out[nu] += m * inner
        return out

    @lru_cache(None)
    def data(self, a):
        c = self.cas(a)
        d = self.dimension(a)
        b = {a: F(1)}
        todo = {a}
        while todo:
            mu = max(todo, key=size)
            todo.remove(mu)
            for nu, g in self.down(mu).items():
                todo.add(nu)
                b[nu] = b.get(nu, 0) + b[mu] * g / (2 * (c - self.cas(nu)))
        factor = d / sum(b.values())
        return {mu: w * factor for mu, w in b.items()}

    def head(self, cut):
        res = defaultdict(F)
        for a in weights(isqrt(cut) + 1):
            c = self.cas(a)
            if c > cut:
                continue
            for mu, b in self.data(a).items():
                if mu == (0, 0, 0):
                    continue
                for nu in permutations(mu):
                    res[c - self.first, nu] += b / (6 * self.scale)
        return res


def evaluate_products(subset, err):
    print("Modes", len(subset), err, flush=True)
    n = max(max(i) for i, w in subset) + 1
    M = arb_mat(n, n * n)
    for (i, j, k), w in subset:
        M[k, i * n + j] = w

    @lru_cache(None)
    def axis(a, b):
        x = arb(a).union(arb(b)) / (2 * DEN)
        trig = []
        for i in range(n):
            s, c = (i * x).sin_cos_pi()
            trig.extend([c, -i * s, -i * i * c, i**3 * s, i**4 * c])
        return x, arb_mat(n, 5, trig)

    @lru_cache(1024)
    def first(z):
        return arb_mat(5 * n, n, (axis(*z)[1].transpose() * M).entries())

    @lru_cache(1024)
    def second(y, z):
        A = first(z) * axis(*y)[1]
        entries = A.entries()
        return [arb_mat(n, 5, entries[5 * n * i : 5 * n * (i + 1)]) for i in range(5)]

    # first has layout (z order, x frequency, y frequency).
    def evaluate(bounds, order):
        def jets(loc):
            x, y, z = loc
            lhs = axis(*x)[1].transpose()
            return [lhs * m for m in second(y, z)]

        box = [(2 * a, 2 * b) for a, b in bounds]
        X, Y, Z = (axis(*u)[0] for u in box)
        vals = jets(box)
        if order == 2:
            # Enclose each retained partial about the center of this box.
            # The uniform truncation error is added only after this step.
            mid = jets([(a + b, a + b) for a, b in bounds])
            A, B, C = (symmetric(PI * (b - a) / (2 * DEN)) for a, b in bounds)

        @lru_cache(None)
        def r(i, j, k):
            if order == 2:
                return (
                    mid[k][i, j]
                    + A * vals[k][i + 1, j]
                    + B * vals[k][i, j + 1]
                    + C * vals[k + 1][i, j]
                    + err
                )
            return vals[k][i, j] + err

        def deriv(keys):
            i, j, k = (keys.count(p) for p in range(3))
            v = X * r(i + 1, j, k) + Y * r(i, j + 1, k) + Z * r(i, j, k + 1)
            if keys:
                v += len(keys) * r(i, j, k) / PI
            return -v

        if order == 2:
            return [deriv(key) for key in PAIRS]
        return deriv(()), [deriv((i,)) for i in range(3)]

    return evaluate


# m, ell, lower endpoint times 10**14, first negative Bernstein index, cutoff.
cases = [
    (1, 1, 34312699828628, 331, 420),
    (2, 1, 28483637843474, 416, 500),
    (2, 2, 37203870245436, 397, 520),
    (4, 1, 21277627172794, 516, 580),
    (4, 3, 30951317063628, 483, 600),
    (8, 1, 14050464852273, 760, 800),
]


def vertices(terms, radius, evaluate):
    # All angles in units of pi/4. Normalization exp(c0*t)/d0.
    def data(x):
        def partial(*powers):
            value = symmetric(radius)
            for nu, w in terms:
                factor = w
                for k, angle, h in zip(nu, x, powers, strict=True):
                    factor *= k**h * (arb(angle * k + 2 * h) / 4).cos_pi()
                value += factor
            return value

        return (
            partial(0, 0, 0),
            partial(2, 0, 0),
            partial(0, 2, 0),
            partial(0, 0, 2),
            partial(0, 1, 1),
        )

    A, B, C, E, F = [
        data(x) for x in ((0, 0, 0), (4, 0, 0), (4, 2, 0), (4, 1, 1), (2, 2, 2))
    ]
    demand(C[0] < E[0] < B[0] < F[0] < A[0], "critical levels")
    demand(A[1] < 0 and B[1] > 0 > B[2] and all(c > 0 for c in C[1:4]), "A,B,C")
    p, h = E[1], E[2] + E[4]
    demand(p > h / 4 > 0 and E[2] - E[4] < 0, "E")
    demand(F[1] + 2 * F[4] > 0 > F[1] - F[4], "F")
    ratio = 1 + 8 * p / h
    demand(1239 < 100 * ratio < 1270, "density ratio", ratio)
    for x, j in (((3, 3, 0), 0), ((4, 1, 1), 3)):
        hess = evaluate([(i * (DEN // 4),) * 2 for i in x], 2)
        demand(hess[j] - hess[j + 1] > arb(15) / 1000, "splitting", x)
    print("Levels, Hessians, splitting and density ratio", ratio, flush=True)


def run(m, ell, left, first_negative, cut):
    print("m,ell", m, ell, flush=True)
    o = C3(m, ell)
    a = arb(left) / 10**14
    b = arb(left + 1) / 10**14
    t = a.union(b)
    limit = arb(1) / 8
    demand(t > limit and limit > arb(12) / 100)
    u = (-limit).exp()
    q = (-t).exp()
    tail = 64 * arb(75) ** 5 * arb(301) ** 51 * (-(arb(12) / 100) * (75**2 - 28)).exp()
    err = space_err = bracket_err = tail
    for nu in weights(74):
        c = o.cas(nu)
        if c <= cut:
            continue
        k = c - o.first
        d = arb(o.dimension(nu)) / o.scale
        err += d * 2 * nu[0] * k * u**k
        bracket_err += d * 2 * nu[0] * q**k
        space_err += d * nu[0] ** 3 * q**k
    print("Tail bounds", err, space_err, flush=True)
    demand(err < arb(1) / 10**10 and bracket_err < arb(1) / 10**20, "tails")
    head = o.head(cut)
    waves = defaultdict(lambda: arb(0))
    cf = [arb(0)] * (cut - o.first + 1)
    sin = [
        arb(0),
        arb(2).sqrt() / 2,
        arb(1),
        arb(2).sqrt() / 2,
        arb(0),
        -arb(2).sqrt() / 2,
        arb(-1),
        -arb(2).sqrt() / 2,
    ]
    for (k, (i, j, h)), w in head.items():
        f = arb(w.numerator) / w.denominator
        cf[k] -= f * (-1) ** i * 2 * j * sin[j % 8] * sin[(h + 2) % 8]
        waves[i, j, h] += f * q**k
    for x, sgn in ((a, -1), (b, 1)):
        v = arb(0)
        e = (-x).exp()
        for w in reversed(cf):
            v = v * e + w
        print("Time", x, "slopes", v, flush=True)
        demand(sgn * v > arb(1) / 10**16, "bracket", x)
    B = bernstein(cf, u)
    change = next(i for i, beta in enumerate(B) if beta < 0)
    margin = min(abs(beta) for beta in B)
    print("Bernstein", change, len(B), margin, bracket_err, flush=True)
    demand(change == first_negative and margin > arb(1) / 10**6, "change and margin")
    demand(
        0 < change < len(B)
        and all((beta if i < change else -beta) > 10 * err for i, beta in enumerate(B)),
        "Bernstein signs",
        err,
    )
    if "time" in argv:
        return
    subset = []
    for nu, w in waves.items():
        upper = w * max(nu) ** 3
        if upper < arb(1) / 10**13:
            space_err += upper
        else:
            subset.append((nu, w))
    demand(space_err < arb(1) / 10**11, "angular remainder", space_err)
    f = evaluate_products(subset, symmetric(space_err))
    vertices(subset, space_err, f)
    cover_tetrahedra((m, ell), f)


if __name__ == "__main__":
    for i, row in enumerate(cases):
        if len(argv) == 1 or str(i) in argv or "all" in argv:
            run(*row)
