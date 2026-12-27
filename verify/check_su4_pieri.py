"""A third calculation of the SU(4) character coefficients in papers 01 and 06.

Run from the project root with python-flint 0.9.0. The comparison at the end
also uses SymPy from the paper requirements. The independent results are
computed before loading either earlier character implementation.

With z = exp(pi i s/8), a weight k represents z^k on the ray W/16.
To see the exterior-power rule, multiply the alternant with exponents
mu_i+3-i (indices 0 to 3) by the elementary symmetric polynomial e_j.
It commutes with antisymmetrization. Add one to any j distinct exponents.
A repeated exponent kills the term. The remaining terms are already
strictly decreasing. Divide by the original Weyl denominator.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import prod

from flint import arb, ctx

W = (-1, 11, -5, -5)
N = 21


def height(lam):
    return sum((3 - 2*i)*x for i, x in enumerate(lam))


def via_pieri(lam, table, size):
    # Subtract a column of height size. Multiply the resulting character
    # by the exterior power. Of all allowed vertical strips, only the top
    # strip returns lam. The others have smaller height. Since sum(W)=0,
    # removing full columns does not change a character on this ray.
    mu = tuple(x - (i < size) for i, x in enumerate(lam))
    row = Counter()
    for subset in combinations(range(4), size):
        k = sum(W[i] for i in subset)
        for a, v in table[mu].items():
            row[k + a] += v
        other = tuple(x + (i in subset) for i, x in enumerate(mu))
        if other == lam or tuple(sorted(other, reverse=True)) != other:
            continue
        other = tuple(x - other[-1] for x in other)
        assert height(other) < height(lam)
        row.subtract(table[other])
    assert min(row.values()) >= 0
    return +row


def characters():
    partitions = sorted(((*reversed(v), 0) for v in combinations_with_replacement(range(N), 3)),
                        key=height)
    table = {(0, 0, 0, 0): Counter({0: 1})}
    shells = [defaultdict(Counter) for _ in range(N)]
    for lam in partitions:
        for size in range(1, 4):
            if lam[size-1] > lam[size]:
                candidate = via_pieri(lam, table, size)
                assert table.setdefault(lam, candidate) == candidate
        d = sum(table[lam].values())
        assert 12*d == prod(lam[i]-lam[j]+j-i for i, j in combinations(range(4), 2))
        p = 4 * (sum(v*v for v in lam) + height(lam)) - sum(lam)**2
        row = shells[lam[0]][p]
        for k, v in table[lam].items():
            assert abs(k) <= 11*lam[0]
            row[k] += d*v
    print(len(table), "characters by the exterior-power Pieri rule")
    return shells


def aggregate(shells):
    result = defaultdict(Counter)
    for shell in shells:
        for p, row in shell.items():
            assert all(row.get(-k) == v for k, v in row.items())
            result[p].update(row)
    return result


def estimate(data, t, s, order=0, first=False):
    # Width m has <= (m+1)^2 partitions, dimension <= (m+1)^6, and
    # Casimir >= m(m+6)/2. Each exterior-power factor from a column
    # has frequencies in [-11,11], so angular frequencies <= 5m.
    assert 0 <= order <= 2 and t >= arb(3)/4 and 11*arb.pi() < 40

    def bound(m):
        return (m+1)**14 * (5*m)**order * (-t*m*(m+6)/2).exp()

    ratio = bound(N+1)/bound(N)
    assert ratio < arb(1)/2
    # Each factor in the ratio decreases with the shell number.
    error = bound(N)/(1-ratio)
    assert error < arb("1e-65")
    weights = defaultdict(arb)
    for p, row in data.items():
        if first and p != 15:
            continue
        scale = arb(1) if first else (-t*p/4).exp()
        for k, v in row.items():
            if k >= 0:
                weights[k] += (v if k == 0 else 2*v) * scale
    total = arb(0)
    for k, value in weights.items():
        a = arb.pi()*k/8
        si, co = (a*s).sin_cos()
        total += value * (co, -a*si, -a*a*co)[order]
    return total if first else total + arb(0, error)


def signs(label, left, evaluate):
    values = [evaluate(arb(left + d)/10**12) for d in range(2)]
    assert values[0] < 0 < values[1], values
    print(label, left, left+1, "units 1e-12 signs", *(v.str(10) for v in values))


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 320
    shells = characters()
    data = aggregate(shells)

    def k(t, s, d=0, first=False):
        return estimate(data, t, s, d, first)

    t = arb(3)/2
    left, right = k(t, arb(199)/200), k(t, arb(999)/1000)
    assert abs(left-arb("0.980141904774616")) < arb("5e-16")
    assert abs(right-arb("0.980147722870810")) < arb("5e-16")
    assert left < right
    print("t=1.5, s=199/200, 999/1000", left.str(32), right.str(32))
    print("rise in Haar density", (right-left).str(30))
    r = arb(143)/144
    signs("onset", 793675495827, lambda u: k(u, 1, 1))
    signs("equal endpoints", 1211212990849, lambda u: k(u, 1)-k(u, r))
    signs("full interval", 1534821781936, lambda u: k(u, r, 1))
    for time, lower in [(t, 993431899454), (2, 988448362079), (3, 982668879198),
                        (5, 980093987330), (10, 979851636131)]:
        signs(f"minimum t={float(time):g}", lower, lambda s: k(arb(time), s, 1))
    signs("minimum first mode", 979851165330, lambda s: k(t, s, 1, True))

    slope = k(t, arb(199)/200, 1)
    curvature = k(t, arb(993431899454)/10**12, 2)
    assert slope > arb(1)/2000 and curvature > 0
    print("Slope at 199/200 and curvature at the left radius bound",
          slope.str(18), curvature.str(18))

    from check_su4_interval import shell
    from audit_su4_interval import rows

    for m in range(14):
        assert shells[m] == shell(m)
    head = aggregate(shells[1:14])
    nonconstant = {p: {k: 2*v for k, v in r.items() if k > 0} for p, r in head.items()}
    assert nonconstant == rows(14)
    print("All widths through 13 agree with branching and all nonconstant frequencies",
          "agree with Jacobi-Trudi.")
    print("Point and coefficient checks passed. These do not certify whole intervals.")


if __name__ == "__main__":
    main()
