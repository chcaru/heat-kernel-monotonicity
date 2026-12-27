"""Rational checks for intermediate A lattices in flat-surfaces.tex.

The proof reduces both time ranges to the same one-variable sign for
s >= pi. This file checks the estimates, including the entire finite
list, and the separate A5 calculation. Python 3.10+, standard library.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, factorial

from check_classification import dot, inverse, mul
from check_flat_roots import exp_lower, integers, tails


S = F(157, 50)
BETA = F(101, 100)
GRID = 10**12


@lru_cache(None)
def negexp(x):
    """Upper bound for exp(-x) using positive terms only."""
    assert x >= 0
    return exp_lower(x/16, 16)**-16


def poslog(x):
    """Enclose log x, x >= 1, by the atanh series with geometric tail."""
    assert x >= 1
    z = (x-1)/(x+1)
    total = sum(2*z**j/j for j in range(1, 201, 2))
    return total, total+2*z**201/(201*(1-z*z))


def scalar_bounds():
    # Bounds on the ratios of successive coefficients.
    assert negexp(S) < F(1, 23)
    t = F(1, 23**2)
    assert 1/(1-3*t+t*t) < BETA
    assert 2/(1-F(1, 23**3)) < F(201, 100) < F(3, 2)**2

    # Large L. Concavity and endpoint bounds for the entropy difference.
    assert 2*S*F(18, 100)*F(82, 100) < 1
    assert poslog(5*BETA)[1] < 2*S/3
    for x, i in [(F(11, 200), 0), (F(1, 16), 0), (F(1, 6), 1)]:
        y = 1-x
        h = x*poslog(1/x)[i]+y*poslog(1/y)[i]
        f = h+x*poslog(BETA)[i]-S*x*y
        assert f < F(17, 1000) if i else f > F(1, 20)
    assert F(5, 36)-F(15, 256) > F(1, 14)
    for x in (F(1, 6), F(1, 3)):
        assert BETA*F(71, 70)*((1-x)/x)*negexp(S*(1-2*x)) < F(3, 4)
    assert F(3, 4)**21*140 < F(2, 5)

    # w(a) = a exp(-s a^2 / (3p)), p = 1 + 3/L.
    p = F(143, 140)
    assert S/(3*p) > 1 and S*p/3 < F(107, 100)
    assert exp_lower(S/(4*p)) > 2  # w(1/2) > w(p), use p>=1 and w decreasing above 1
    assert negexp(S*(F(9, 4)/p-p)/3)*F(3, 2)/p < F(43, 100)
    assert 2/p*negexp(S*(4/p-p)/3) < F(1, 10)
    assert F(280, 137)*(F(1, 140)+F(3, 46)) < F(3, 20)
    assert S*(1+p/3) < F(43, 10)
    assert 6*F(9, 2)*negexp(F(9, 2)**2-F(43, 10)) < F(1, 1000)

    # At s = 3.14 use max w / w(p) <= exp(1.07) / sqrt(2e) < 1.3.
    t = sum((-F(114, 100))**j/F(factorial(j)) for j in range(16))
    assert 2*F(13, 10)**2*t > 1
    assert 7*negexp(F(49, 4)-F(107, 100))*2 < F(1, 1000)
    assert 4*F(22, 5)*negexp(F(33, 1000)*140) < F(9, 50)
    assert F(43, 100)+F(1, 10)+F(3, 20)+F(1, 1000)+F(9, 50) < 1

    # In the finite range L=7,...,139, discard b <= -2L.
    assert negexp(S*10/142) < F(81, 100)
    q = F(81, 100)
    assert F(35, 4)*negexp(S*(F(35, 6)-F(10, 21)-1)) * (
        1/(1-q)+F(9, 100)*q/(1-q)**2) < F(1, 10000)


def negative_share(k, d, s):
    n = k*d
    L = n-3
    anchor = -1 if k == 2 else 1
    p = L+3*anchor
    total = 0
    for b in range(1-k, -2*L, -k):
        if L+3*b >= 0:
            continue
        r = min(b % L, (-b) % L)
        gap = F((L+3*b)**2-p*p, 3*n*L)
        if r:
            a = min(r, max(1, L//16))
            gap += F((r-a)*(L-r-a), L)
            factor = F(comb(L, r), comb(L, a))*BETA**(r-a)
        else:
            gap -= F(L-1, L)
            factor = F(1, L)+F(3, 2)*negexp(s)
        assert gap >= 0, (k, d, b, r, gap)
        term = F(-L-3*b, p)*factor*negexp(s*gap)
        total += ceil(GRID*term)

    budget = F(1)
    if k == 2 and s == S:
        # The b=1 term in addition to b=-1 on [3.14,4].
        x = F(16, n)
        budget += F(n, p)*sum((-x)**j/F(factorial(j)) for j in range(16))
    return (F(total, GRID)+F(1, 10000))/budget


def finite():
    rows = {}
    for k in range(2, 72):
        for d in range(2, 142//k+1):
            if 10 <= k*d:
                for s in ((S, F(4)) if k == 2 else (S,)):
                    rows[(k, d, s)] = negative_share(k, d, s)
    for subset in (1, 2, 3):
        items = [(v, k, d) for (k, d, s), v in rows.items()
                 if (3 if k > 2 else 1 if s == S else 2) == subset]
        upper, k, d = max(items)
        assert (len(items), k, d) == ((67, 2, 5), (67, 2, 5), (371, 3, 47))[subset-1]
        assert upper < F((953, 949, 926)[subset-1], 1000)
        print(f"Range {subset}: {len(items)} rows, worst at (k,d)=({k},{d}), "
              f"share <= {ceil(10**5*upper)}/100000")


def basis(k):
    # First coordinate determined mod k. Fix the last coordinate to be zero.
    b = [(k, 0, 0, 0, 0, 0)]
    b += [tuple(int(j == i)-int(j == 0) for j in range(6)) for i in range(1, 5)]
    return [tuple(x-F(sum(y), 6) for x in y) for y in b]


def rank_five(k, dual):
    q = tuple(F(x, 6) for x in ((3, 1, 0, 0, -1, -3) if k == 2 else (2, 2, -4, 0, 0, 0)))
    u = q if k == 2 else (F(1, 3),)*3+(F(-1, 3),)*3
    assert dot(u, u) < 1
    for shift in ((0,) if k == 2 else (F(-1, 20), F(1, 20))):
        x = sorted((a+shift*b for a, b in zip(q, u)), reverse=True)
        assert sum(x) == 0 and x[0]-x[-1] == 1
        assert all(sum(x[:i]) <= F(i*(6-i), 12) for i in range(k, 6, k))
    b = basis(6//k if dual else k)
    g = tuple(mul(b, y) for y in b)
    z = mul(inverse(g), mul(b, q))
    rows = Counter()
    count = 0
    for norm, vec in integers(g, (0,)*5 if dual else z, 11 if dual else 5):
        count += 1
        value = dot(vec, mul(b, u))
        if dual:
            assert not norm or norm >= 1
            phase = dot(vec, mul(b, q)) % 1
            if phase in (0, F(1, 2)):
                continue
            assert phase*6 in (1, 2, 4, 5)
            rows[norm] += (-1 if phase < F(1, 2) else 1)*value
        else:
            assert norm >= dot(q, q)
            rows[norm] += value-dot(q, u)
    # Leading squared length, step, upper bound on x, coefficient and count.
    first, step, x, head, target = {
        (2, False): (F(5, 9), F(1, 3), F(1, 4), F(1, 9), 368),
        (2, True): (F(3, 2), F(1, 2), F(17, 50), F(2, 3), 1703),
        (3, False): (F(5, 6), F(1, 6), F(1, 2), 1, 237),
        (3, True): (F(4, 3), F(1, 3), F(1, 2), 4, 2343),
    }[(k, dual)]
    assert count == target and rows[first] == head
    assert negexp((F(13, 6) if dual else F(9, 2))*step) < x
    assert all(r >= first and ((r-first)/step).denominator == 1 for r in rows if rows[r])
    lower = sum((y if r == first else min(y, 0))*x**int((r-first)/step)
                for r, y in rows.items() if y)
    expected = {(2, False): 39, (2, True): 395, (3, False): 562, (3, True): 993}
    assert int(lower*1000) == expected[(k, dual)]
    if dual:
        lower *= F(4, 5)  # lower bound for the common sine sqrt(3)/2
    assert lower > F(3, 100)
    print(f"A5, k={k}, {'dual' if dual else 'image'}: {count} vectors, "
          f"lower bound before tail > {int(lower*1000)}/1000")


def exceptional_bases():
    # Gram matrix of the chain plus one projected indicator.
    for n, k, arms in [(8, 4, [1, 2, 3]), (9, 3, [1, 2, 4])]:
        chain = [[int(j == i)-int(j == i+1) for j in range(n)] for i in range(n-2)]
        w = [F(k, n)-int(j < k) for j in range(n)]
        assert dot(w, w) == 2
        assert mul(chain, w) == tuple(-int(i == k) for i in range(1, n-1))
        assert sorted((k-1, n-2-k, 1)) == arms
        assert F(k*k, n) == 10-n  # squared covolume of Lambda_{k,d}


def main():
    tails()
    scalar_bounds()
    exceptional_bases()
    print("Coefficient estimates, large ranks and tail constants passed.")
    finite()
    for k in (2, 3):
        for dual in (False, True):
            rank_five(k, dual)


if __name__ == "__main__":
    main()
