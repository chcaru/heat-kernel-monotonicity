"""Certify the exact time shape of the k=11 terminal interval on SU(4).

Check the entire early range by a grouped confluent image sum. For the
late range use the strict motion proved in su-projections, Proposition C.7.
Two distinct series enclose the derivative at both time bracket endpoints.
"""
from collections import defaultdict
from itertools import combinations, product

from flint import arb, ctx, fmpq as Q

from audit_su4_interval import common_tail, modes, rows, value
from check_edge_persistence import slope_and_derivative

R = Q(143, 144)
W = tuple(Q(i, 16) for i in (5, 5, 1, -11))
X = tuple(w*R for w in W)
DELTA = Q(1, 72)
LEFT = 1534821781936
DEN = 10**12
PARTS = 4
ORDER = 24


def polynomial(k, H):
    """The derivative numerator after the lowest exponential is divided out."""
    z = [x+b for x, b in zip(X, k, strict=True)]
    d = sum(t*t for t in z)-sum(t*t for t in X)
    dr = 2*sum(a*b for a, b in zip(W, z, strict=True))
    # Vandermonde and its two first derivatives and mixed derivative
    # along the dilation direction W and the first coordinate h.
    v, vr, vh, vhr = Q(1), Q(0), Q(0), Q(0)
    for i, j in combinations(range(4), 2):
        y, yr, yh = z[i]-z[j], W[i]-W[j], int(i == 0)
        vhr = vhr*y + vr*yh + vh*yr
        vh = vh*y+v*yh
        vr = vr*y+v*yr
        v *= y
    # Compute dr of the full squared norm before extracting exp(-T |X|^2).
    return d, (vhr-H*vh, -2*(W[0]*v+z[0]*vr)-dr*vh+2*H*z[0]*v, 2*dr*z[0]*v)


def image_rows():
    # For the repeated first pair, the omitted sine contributes the
    # positive derivative pi. All other sines are strictly positive.
    H = arb(0)
    for i, j in combinations(range(4), 2):
        if (i, j) == (0, 1):
            continue
        assert 0 < X[i]-X[j] < 1
        H += arb.pi()*(W[i]-W[j])*(arb.pi()*(X[i]-X[j])).cot()
    assert -289 < H < -288
    terms = defaultdict(lambda: [arb(0), arb(0), arb(0)])
    for k in product(range(-3, 4), repeat=3):
        if abs(sum(k)) > 3:
            continue
        d, c = polynomial(k+(-sum(k),), H)
        for i, a in enumerate(c):
            terms[d][i] += a
    tab = sorted(terms.items())
    assert len(tab) == 118 and [d for d, _ in tab[:3]] == [0, DELTA, Q(49, 96)]
    return tab


def image_tail():
    # Even after multiplying by exp(DELTA*T), each bound decreases
    # in T >= 13/2. At shell m >= 4, the bound here
    # uses |V| <= B^6 and at most B^3 winding triples, B=2m+2.
    T = arb(13)/2
    assert (12-DELTA)*T > 2
    first = 3000*T**2 * 10**11 * (-(12-DELTA)*T).exp()
    ratio = (arb(6)/5)**11 * (-8*T).exp()
    assert ratio < 1 and first/(1-ratio) < arb("1e-16")
    return first/(1-ratio)


def upper(tab, L, h):
    """Taylor expand each exponential at L, for 0 <= u = T-L <= h."""
    coefficients = [arb(0) for _ in range(ORDER+3)]
    rem = arb(0)
    for d, (a, b, c) in tab:
        shifted = (a+L*(b+L*c), b+2*L*c, c)
        q = (-L*arb(d)).exp()
        for k in range(ORDER+1):
            for i, x in enumerate(shifted):
                coefficients[k+i] += x*q
            q *= -d/(k+1)
        rem += abs(q)*h**(ORDER+1)*sum(abs(x)*h**i for i, x in enumerate(shifted))
    # If p(u) <= U, then b + u*p(u) <= b + h*max(U,0).
    ans = arb(0)
    for a in reversed(coefficients):
        ans = a + h*ans.max(arb(0))
    return ans+rem


def early():
    tab = image_rows()
    err = image_tail()
    start = Q(13, 2)
    assert arb.pi()**2/(arb(3)/2) > start
    h = start/PARTS
    for i in range(PARTS):
        L = start+i*h
        bound = upper(tab, L, h)+err
        assert bound < -arb("2e-9")
        print("T from", L, "to", L+h, "upper bound", bound.upper().str(8))
    # On [13,infinity), amplify the sum by exp(DELTA*T). Its first
    # two terms have negative value and first three derivatives at
    # 13. The third derivative keeps its sign since b is negative.
    T = 13
    d = DELTA
    a, b, c = tab[0][1]
    assert c == 0 and b < 0
    u, v, w = tab[1][1]
    e = (arb(d)*T).exp()
    z = a+b*T
    assert z*e+u+v*T+w*T**2 < -arb("2e-5")
    assert (b+d*z)*e+v+2*w*T < 0
    assert (2*d*b+d*d*z)*e+2*w < 0
    assert 3*b+d*z < 0
    # Every remaining absolute monomial bound decreases.
    assert (tab[2][0]-d)*T > 2
    rest = err + sum((abs(a)+abs(b)*T+abs(c)*T**2)*(-arb(D-d)*T).exp()
                     for D, (a, b, c) in tab[2:])
    assert rest < arb("6e-6")
    print("118 grouped energies. Amplified remainder for T >= 13 below", rest.upper().str(8))


def crossing():
    data, tail = rows(), common_tail()
    # Inversion and permutation give the character direction in audit_su4_interval.
    assert tuple(-W[i] for i in (2, 3, 0, 1)) == tuple(Q(i, 16) for i in (-1, 11, -5, -5))
    turns = W[-1:] + W[:-1]
    for i, sign in ((0, -1), (1, 1)):
        t = Q(LEFT+i, DEN)
        assert t > Q(3, 2)
        v = ((arb(3)/2-arb(t))/4).exp()
        spectral = value(arb(R), modes(data, v), tail)
        # The log derivative and the rescaled ordinary derivative
        # differ by a positive factor. Compare their signs.
        image = slope_and_derivative(turns, 1, R, t)[0]
        assert sign*spectral > 0 and sign*image > 0
        print("t", t, "spectral", spectral.str(7), "image log slope", image.str(7))
    print(f"1.{LEFT-DEN:012} < threshold < 1.{LEFT+1-DEN:012}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 256
    early()
    crossing()
