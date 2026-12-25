"""Check each point in the beta comparison plot and bracket its example roots.

Requires python-flint 0.9.0. Run with --tex to display the figure coordinates.
The plotted functions use independently evaluated beta moments.
"""

import argparse
from pathlib import Path
import re
from flint import arb, ctx


def data(a, b, x):
    n = a + b
    # moments of tilted variable through order four
    v = [(-x).hypgeom_1f1(a + k, n + k) for k in range(5)]
    r = arb(1)
    for k in range(1, 5):
        r = r * (a + k - 1) / (n + k - 1)
        v[k] *= r
    mu, m2, m3, m4 = [u / v[0] for u in v[1:]]
    v2 = m2 - mu**2
    v3 = m3 - 3 * mu * m2 + 2 * mu**3
    v4 = m4 - 4 * mu * m3 - 3 * m2**2 + 12 * mu**2 * m2 - 6 * mu**4
    return mu - x * v2, -2 * v2 + x * v3, 3 * v3 - x * v4


def sch(a, b, x):
    p, u, v = data(a, b, x)
    return (1 + x) ** 2 * (3 * u**2 / 2 - p * v) / (p**2 + (1 + x) ** 2 * u**2)


def coords():
    for k in range(73):
        x = arb(k) / 4
        vals = [sch(1, arb(b) / 10, x) for b in [10, 11, 20]]
        p, q, r = [data(a, 4 - a, x)[0] for a in [1, 2, 3]]
        for name, y in zip(
            ("bone", "bsmall", "btwo", "r21", "r31", "r32"),
            vals + [q / p, r / p, r / q],
        ):
            yi = int(float(y * 10**5) + (0.5 if y > 0 else -0.5))
            assert abs(y * 10**5 - yi) < arb(1) / 2
            yield name, k, yi


def brackets():
    # Each target has a unique zero in the indicated interval by the proof.
    def ratio(a, c, mode):
        def expr(x):
            p, p1, _ = data(a, 4 - a, x)
            r, r1, _ = data(c, 4 - c, x)
            return p * r1 - r * p1 if mode == "turn" else r - p

        return expr

    def roots():
        for a, b in [(1, arb(1) / 2), (1, arb(11) / 10), (arb(1) / 2, 2)]:

            def target(x):
                p, u, v = data(a, b, x)
                return 3 * u * u / 2 - p * v

            yield (
                f"Q{float(a):g}_{float(b):g}",
                target,
                -40 if a < 1 else 0,
                0 if a < 1 else 40,
            )
        for a, c in [(1, 2), (1, 3), (2, 3)]:
            yield (f"max{a}{c}", ratio(a, c, "turn"), 0, 40)
            if a + c < 5:
                yield (f"min{a}{c}", ratio(a, c, "turn"), -40, -1)
                yield (f"left{a}{c}", ratio(a, c, "cross"), -40, 0)
            if a + c > 3:
                yield (f"right{a}{c}", ratio(a, c, "cross"), 0, 40)

    scale = 10**6
    for name, fn, left, right in roots():
        lo = left * scale
        hi = right * scale
        u = fn(arb(lo) / scale)
        v = fn(arb(hi) / scale)
        assert u * v < 0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            test = fn(arb(mid) / scale)
            if test * u > 0:
                lo = mid
            else:
                assert test * v > 0
                hi = mid
        assert fn(arb(lo) / scale) * fn(arb(hi) / scale) < 0
        yield name, lo


def tex_data():
    rows = {}
    for name, k, y in coords():
        rows.setdefault(name, []).append(f"({k / 4:g},{y / 100000:.5f})")
    for name, row in rows.items():
        print(f"% beta points {name}")
        for i in range(0, len(row), 6):
            print(" ".join(row[i : i + 6]))
        print("% end points")


def main():
    ctx.prec = 280
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", action="store_true")
    args = parser.parse_args()
    if args.tex:
        tex_data()
        for name, k in brackets():
            print(name, k)
        return
    path = Path(__file__).resolve().parents[1] / "paper" / "beta-schwarz.tex"
    src = path.read_text(encoding="utf8")
    out = []
    for name, row in re.findall(r"% beta points (\w+)\s+(.*?)% end points", src, re.S):
        for x, y in re.findall(r"\(([\d.]+),(-?[\d.]+)\)", row):
            from fractions import Fraction

            out.append((name, 4 * Fraction(x), 10**5 * Fraction(y)))
    assert sorted(out) == sorted(coords())
    print("points", len(out))
    for name, k in brackets():
        print(name, k)
        assert f"\\examplepoint{{{name}}}{{{k}}}" in src


if __name__ == "__main__":
    main()
