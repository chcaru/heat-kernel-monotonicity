"""Second check for the uniform proof, using Arb via python-flint.

Only results/su-uniform.txt is shared with the rational checker. Use the full
series majorants through ten and bound the rest uniformly. Optional --moments
evaluates the actual shifted Hankel determinants independently of the table.
"""

import sys
from pathlib import Path
from flint import arb, arb_mat, ctx

DATA = Path(__file__).resolve().parents[1] / "results" / "su-uniform.txt"


def demand(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def check_row(i, ints):
    # Allow every value of 1/n in [0,1/49] independently of the time.
    low = arb(i) / 20
    high = arb(i + 1) / 20
    t = [low * (49 + min(j, 0)) / 49 for j in range(-6, 7)]
    s = [high * (49 + max(j, 0)) / 49 for j in range(-6, 7)]
    a = [arb.pi() ** 2 / y for y in t]
    q = [(-(arb.pi() ** 2) / y).exp() for y in s]
    cap = arb(63) / 100
    demand(all(u < cap for u in q) and all(u < 3 for u in a), "envelopes")
    demand(len(ints) == 11 and all(0 < k < 630000 for k in ints), "vector", i)
    x = [arb(0)] + [arb(k) / 10**6 for k in ints] + [arb(0)]
    # For index k>=11 all remainders are dominated by the sum of
    # 1000 k^2 (0.63)^(k^2-1), with successive ratio <1/2.
    tail = arb(1) / 10**15
    demand(2 * 1000 * 11**2 * cap**120 < tail, "series")
    for j in range(1, 12):
        d = 1 - 2 * (4 * a[j] - 1) * x[j] ** 2
        v = 2 * (a[j] - 1) + 2 * (9 * a[j] - 1) * q[j] ** 4
        f = 1 + 2 * x[j - 1] * x[j + 1]
        for k in range(2, 11):
            d -= 2 * (4 * k * k * a[j] - 1) * q[j] ** (2 * k * k)
            v += (
                2 * ((2 * k + 1) ** 2 * a[j] - 1) * q[j] ** (k * (k - 1) + (k + 1) ** 2)
            )
            f += 2 * (q[j - 1] * q[j + 1]) ** (k * k)
        demand(
            v + tail > 0
            and (d - tail) / (v + tail) > x[j] * (f + tail) / (x[j - 1] + x[j + 1]),
            "first mode",
            i,
            j,
        )
    R = (1 - 2 * (4 * arb.pi() ** 2 / high - 1) * x[6] ** 2) / (1 + 2 * x[6]) ** 2
    for j in (5, 7):
        H = 1 - 2 * x[j] + sum(2 * q[j] ** (k * k) for k in range(2, 11, 2)) + tail
        demand(H > 0)
        R *= H
    floor = max(49 * (-high).exp(), (-arb(11) / 2).exp())
    demand(R > 0 and 2 * R < 1 and 10 * floor * (1 - R) > 3 * R, "variance", i)
    return 10 * floor * (1 - R) / (3 * R)


def moment_check(n, b):
    # Numerical diagnostic only. Cancel common factors in the determinants.
    # The lattice is truncated and these comparisons have no tail proof.
    ctx.prec = 768 + 18 * n
    t = arb(b) / n
    shift = arb((n - 1) % 2) / 2
    radii = [3 * n, 4 * n]
    output = []
    for radius in radii:
        moments = [arb(0)] * (2 * n + 5)
        for i in range(radius + 1):
            x = (i + shift) ** 2
            if i > 0 or shift != 0:
                y = 2 * (-t * x).exp()
            else:
                y = arb(1)
            for k in range(0, len(moments), 2):
                moments[k] += y
                y *= x

        def mat(j, offset=0):
            return arb_mat(
                [[moments[h + k + offset] for h in range(j)] for k in range(j)]
            )

        det = {j: mat(j).det() for j in range(n - 2, n + 3)}
        R = [det[j - 1] * det[j + 1] / det[j] ** 2 for j in (n - 1, n, n + 1)]
        P = mat(n).inv() * mat(n, 2)
        mean = sum(P[j, j] for j in range(n)) - R[1] / n - arb(n) * (n * n - 1) / 12
        r = R[1] * 2 * t / n
        cov = R[1] * (R[2] * (n - 1) - R[0] * (n + 1)) / n
        margin = mean * (1 - r) - cov * 2 * t / n
        demand(margin > 0 and 0 < r < 1, "moment", n, b)
        output.append((r, margin / (n * n)))
    demand(
        all(abs(x - y) < arb(10) ** (-25) for x, y in zip(*output)), "truncation", n, b
    )
    print(n, b, *(float(x) for x in output[-1]), flush=True)


if __name__ == "__main__":
    ctx.prec = 160
    if sys.argv[1:] == ["--moments"]:
        for n in (49, 64, 100):
            for b in ("5.5", "7", "9", "12", "19"):
                moment_check(n, b)
    else:
        rows = DATA.read_text(encoding="ascii").splitlines()
        demand(len(rows) == 270)
        ratios = []
        for i, line in enumerate(rows, 110):
            index, *v = map(int, line.split())
            demand(index == i)
            ratios.append(check_row(i, v))
        print("Second calculation passed. Minimum final ratio", min(ratios))
