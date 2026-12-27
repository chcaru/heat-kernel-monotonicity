"""Repeat the adjoint C3 sign check by transposed Pieri and ball polynomials.

Use python verify/audit_c3_early.py, optionally with case numbers 0..5.
Build the values and derivatives of d_lambda R_lambda at the angular test
directly. No dimension product or primary sign-test routine is imported.
The two checks share the Pieri identity and the analytic tail argument.
"""

from itertools import combinations, product
from math import isqrt
from hashlib import sha256
from sys import argv
from flint import arb, arb_poly, ctx, fmpq as Q, fmpz

PAIRS = [(1, 1), (2, 1), (2, 2), (4, 1), (4, 3), (8, 1)]
N = 36000


def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def jumps(count):
    for loc in combinations(range(3), count):
        rest = tuple(j for j in range(3) if j not in loc)
        for step in product((1, -1), repeat=count):
            delta = [0, 0, 0]
            for i, h in zip(loc, step):
                delta[i] = h
            yield loc, rest, step, tuple(delta)


CHOICES = {k: list(jumps(k)) for k in range(1, 4)}


def coefficient(point, loc, rest, step, m, ell):
    """Doubled coordinates of a source and a signed step to a legal target."""
    n = d = 1
    signed = [h * point[j] for j, h in zip(loc, step)]
    for j, u in enumerate(signed):
        n *= u + ell
        d *= u
        for i in rest:
            v = point[i]
            n *= (u + v + m) * (u - v + m)
            d *= (u + v) * (u - v)
        for v in signed[j + 1 :]:
            t = u + v
            n *= (t + m) * (t + m + 2)
            d *= t * (t + 2)
    return Q(n, d)


def polynomial(m, ell, limit=N):
    rho = 2 * m + ell, m + ell, ell
    dim = 3 * (1 + 2 * m + ell)

    def point(a):
        return (2 * a[0] + rho[0], 2 * a[1] + rho[1], 2 * a[2] + rho[2])

    def eigen(a):
        return sum(x * (x + y) for x, y in zip(a, rho))

    def mass(a):
        # Use only single-coordinate reciprocity, dropping the last nonzero part.
        j = 2 if a[2] else 1 if a[1] else 0
        b = a[:j] + (a[j] - 1,) + a[j + 1 :]
        other = tuple(i for i in range(3) if i != j)
        top = coefficient(point(b), (j,), other, (1,), m, ell)
        bot = coefficient(point(a), (j,), other, (-1,), m, ell)
        weight = top * states[b][0] / bot
        check(weight.q == 1 and weight > 0, a, weight)
        return weight.p

    def next_row(a):
        i, j, k = a
        # Raise two coordinates whenever possible, even if the first part
        # could instead be raised on its own.
        r = 2 if j > k else 1 if i > j else 3
        b = i - 1, j - (r >= 2), k - (r == 3)
        w, x, dx, y, dy = states[b]
        # Coefficients of 1, sqrt(2), with derivatives interleaved.
        if r == 1:
            acc = [-2 * x + 4 * y, -2 * dx + 4 * dy - 4 * y, 2 * x - 2 * y, 2 * dx - 2 * dy - 2 * x]
        elif r == 2:
            acc = [
                2 * x - 8 * y,
                2 * dx - 8 * dy - 4 * x + 8 * y,
                2 * y - 4 * x,
                2 * dy - 4 * dx - 4 * y + 4 * x,
            ]
        else:
            acc = [-4 * x, 8 * x - 4 * dx, -4 * y, 8 * y - 4 * dy]

        def remove(factor, row):
            for j in range(4):
                acc[j] -= factor * row[j + 1]

        norm = mass(a)
        weight = fmpz((6, 12, 8)[r - 1]) * w
        moment = 8 * (eigen(b) + dim) * w if r == 3 else 0
        leading = None
        for loc, rest, step, delta in CHOICES[r]:
            c = (b[0] - delta[0], b[1] - delta[1], b[2] - delta[2])
            if not c[0] >= c[1] >= c[2] >= 0:
                continue
            vc = coefficient(point(c), loc, rest, step, m, ell)
            if c == a:
                leading = vc
                d = norm
            else:
                other = states[c]
                d = other[0]
                remove(vc, other)
            weight -= vc * d
            if r == 3:
                moment -= vc * d * eigen(c)
        if r == 1:
            check(weight == 0, a, weight)
        elif r == 2:
            remove(weight / w, states[b])
        else:
            up = (b[0] + 1, b[1], b[2])
            if b[2]:
                down = (b[0], b[1], b[2] - 1)
                extra = (moment - eigen(up) * weight) / (eigen(down) - eigen(up))
                remove(extra / states[down][0], states[down])
                weight -= extra
            else:
                check(weight * eigen(up) == moment)
            remove(weight / states[up][0], states[up])
        check(leading and leading > 0, a)
        return (norm, *(v / leading for v in acc))

    states = {(0, 0, 0): (fmpz(1), Q(1), Q(0), Q(0), Q(0))}
    real = [Q(0)] * (limit + 1)
    radical = [Q(0)] * (limit + 1)
    count = 0
    for i in range(1, isqrt(limit) + 1):
        states = {p: data for p, data in states.items() if p[0] + 2 >= i}
        for j in range(i + 1):
            for k in range(j + 1):
                a = (i, j, k)
                cost = eigen(a)
                if cost > limit:
                    break
                row = states[a] = next_row(a)
                if (i + j + k) % 2 == 0:
                    real[cost] += row[2]
                    radical[cost] += row[4]
                    count += 1
    return real, radical, count


def sign(a, b):
    ctx.prec = 640
    root = arb(2).sqrt()
    left = arb(88249) / 100000
    right = arb(9845) / 10000
    check(left < (-arb(1) / 8).exp() and (-arb(1) / 64).exp() < right)
    # This uses a different interval and the full ball transform, with
    # no fixed-point rounding between the two changes of variable.
    raw = arb_poly([arb(x) + root * y for x, y in zip(a, b, strict=True)])
    on_unit = raw(arb_poly([left, right - left]))
    reverse = arb_poly([on_unit[j] for j in range(N, -1, -1)])
    homogeneous = reverse(arb_poly([1, 1]))
    choose = fmpz(1)
    for i in range(N + 1):
        check(-homogeneous[i] * 10**74 > choose, "Bernstein", N - i)
        choose = choose * (N - i) // (i + 1)
    envelope = 16 * N**2 * (1 + 4 * arb(N).sqrt()) ** 51 * (-arb(N) / 64).exp()
    ratio = (arb(55) / (2 * N) - arb(1) / 64).exp()
    check(ratio < 1 and envelope / (1 - ratio) < arb(10) ** -84)
    return N + 1


def main():
    for index in list(map(int, argv[1:])) or range(len(PAIRS)):
        m, ell = PAIRS[index]
        a, b, n = polynomial(m, ell)
        checksum = sha256(
            "".join(f"{x},{y}\n" for x, y in zip(a, b, strict=True)).encode()
        ).hexdigest()
        print("Spectrum", m, ell, checksum, flush=True)
        ok = sign(a, b)
        print("Adjoint", m, ell, "retained", n, "negative", ok, flush=True)


if __name__ == "__main__":
    main()
