"""Direct interval check of the SU(4) minimum for all t >= 3/2.

Independent of the low-character products and endpoint Taylor bounds.
Use Jacobi-Trudi on the entire rectangle in s and v, including v = 0.
The derivative in v is divided by v^4 before enclosing the series.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb, prod

from flint import arb, ctx
from sympy import Poly, ZZ, symbols

WIDTH = 8


def rows(width=WIDTH):
    # Shift all four exponents by 5. Homogeneity undoes the shift.
    z = symbols("z")
    one = Poly(1, z, domain=ZZ)
    h = [one] + [one*0] * (width + 1)
    for k in (4, 16, 0, 0):
        for i in range(1, len(h)):
            h[i] += h[i-1] * (one * z**k)
    h.extend([one*0, one*0])  # h[-1] and h[-2]
    result = defaultdict(Counter)
    count = 0
    for c, b, a in combinations_with_replacement(range(width), 3):
        # Jacobi-Trudi for the three nontrivial rows.
        chi = (h[a] * (h[b] * h[c] - h[b+1] * h[c-1])
               - h[a+1] * (h[b-1] * h[c] - h[b+1] * h[c-2])
               + h[a+2] * (h[b-1] * h[c-1] - h[b] * h[c-2]))
        x = [a+3, b+2, c+1, 0]
        p = sum((x[i] - x[j])**2 - (j-i)**2 for i in range(4) for j in range(i+1, 4))
        d = int(chi.eval(1))
        assert d * 12 == prod(x[i] - x[j] for i in range(4) for j in range(i+1, 4))
        for (power,), mult in chi.terms():
            assert mult > 0
            result[p][power - 5*(a+b+c)] += d * int(mult)
        count += 1
    assert count == comb(width + 2, 3) and result.pop(0) == {0: 1}
    assert min(result) == 15 and min(p for p in result if p != 15) == 20
    assert all(row[-k] == value for row in result.values() for k, value in row.items())
    print(count, "characters,", len(result), "nonconstant Casimir levels")
    return {p: {k: 2*value for k, value in row.items() if k > 0} for p, row in result.items()}


def common_tail():
    # For width L: <= (L+1)^2 partitions, d <= (L+1)^6, frequency
    # <= 3 L * 11 pi/8 < 13 L and p <= 4L(L+4). Use the product
    # (13L)^2 * 4L(L+4) for all three derivative tails.
    def shell(w):
        return ((w+1)**14 * (13*w)**2 * (4*w*(w+4))
                * (-arb(3)*w*(w+6)/4).exp())

    a = shell(WIDTH)
    ratio = shell(WIDTH+1)/a
    # The successive ratios decrease in all factors of this majorant.
    assert ratio < 1
    tail = a/(1-ratio)
    assert tail < arb("3.2e-17")
    print("Common derivative tail below", tail.upper().str(6))
    return arb(0, tail.upper())


def modes(data, v):
    total = defaultdict(arb)
    for p, row in data.items():
        weight = (-arb(3)*p/8).exp() * (v**(p-15) if p > 15 else 1)
        for k, m in row.items():
            total[k] += weight * m
    return total


def value(s, coeffs, tail, order=1):
    a = arb.pi()/8
    return tail + sum(mult * (a*k)**order * (s*k/8 + arb(order)/2).cos_pi()
                      for k, mult in coeffs.items())


def rectangle(data, tail, ns):
    coeffs = {p: {k: m*(-arb(3)*p/8).exp() for k, m in row.items()}
              for p, row in data.items()}
    unit = arb(0).union(arb(1))
    for j in range(ns):
        s = (1-arb(j+1)/(40*ns)).union(1-arb(j)/(40*ns))
        # Sum one character level before varying v. Every positive
        # power of v is in [0,1], so this tests the whole time range.
        second = mixed = tail
        for p, row in coeffs.items():
            second += value(s, row, arb(0), 2) * (1 if p == 15 else unit)
            if p > 15:
                mixed += (p-15)*value(s, row, arb(0)) * (1 if p == 20 else unit)
        assert second > arb(1)/6
        assert mixed < -arb(1)/200
    print(ns, "strips cover 39/40 <= s <= 1, 0 <= v <= 1.")
    # These two edges and monotonicity give both signs for every v.
    assert value(arb(39)/40, modes(data, arb(0)), tail) < -arb(1)/10000
    assert value(arb(199)/200, modes(data, arb(1)), tail) > arb(1)/2000
    assert value(arb(99)/100, modes(data, arb(1)), tail) < -arb(1)/1000


def brackets(data, tail):
    denom = 10**12
    prev = denom
    for t in ("1.5", "2", "3", "5", "10", "infinity"):
        v = arb(0) if t == "infinity" else ((arb(3)/2-arb(t))/4).exp()
        f = modes(data, v)
        lo, hi = 39*denom//40, 199*denom//200
        while hi > lo+1:
            m = (lo+hi)//2
            k = value(arb(m)/denom, f, tail)
            if k < 0:
                lo = m
            else:
                assert k > 0
                hi = m
        assert value(arb(lo)/denom, f, tail) < 0 < value(arb(hi)/denom, f, tail)
        assert hi < prev
        prev = lo
        print(f"t={t:>8}   0.{lo} < minimum location < 0.{hi}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ctx.prec = 224
    spectrum = rows()
    errors = common_tail()
    rectangle(spectrum, errors, 16)
    brackets(spectrum, errors)
