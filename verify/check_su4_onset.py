"""Rational certificate for the rational ray indexed by 11 in short-rises.

Use only the Python standard library. Compute exact derivatives
of a degree-six Vandermonde by interpolation, and an infinite series of
one sign for all early times. The independent audit_su4_onset.py uses
differentiated products, four Taylor bounds and the far-time pair.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial, prod

from check_su4_interval import atan_sum, shell

UNIT = 10**64
LEFT = 1534821781936
DEN = 10**12
L = Q(13, 2)
RATE = 5
N = 32


@dataclass(frozen=True)
class Ball:
    """Closed interval in units of 1/UNIT with outward rounding."""
    low: int
    high: int

    @staticmethod
    def enclose(x, y=None):
        if isinstance(x, Ball):
            return x
        a, b = Q(x)*UNIT, Q(x if y is None else y)*UNIT
        assert a <= b
        return Ball(a.numerator//a.denominator, -((-b.numerator)//b.denominator))

    def __neg__(self):
        return Ball(-self.high, -self.low)

    def __abs__(self):
        return Ball(max(self.low, -self.high, 0), max(-self.low, self.high))

    def __add__(self, other):
        r = self.enclose(other)
        return Ball(self.low+r.low, self.high+r.high)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return other+(-self)

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.low*other, self.high*other
            return Ball(min(a, b), max(a, b))
        r = self.enclose(other)
        p = [a*b for a in (self.low, self.high) for b in (r.low, r.high)]
        return Ball(min(p)//UNIT, -((-max(p))//UNIT))

    __rmul__ = __mul__

    def __truediv__(self, other):
        r = self.enclose(other)
        assert r.low > 0
        return self*Ball(UNIT**2//r.high, -((-UNIT**2)//r.low))

    def __lt__(self, other):
        return self.high < self.enclose(other).low

    def __gt__(self, other):
        return self.low > self.enclose(other).high


def pi():
    low = 16*atan_sum(5, 45)-4*atan_sum(239, 16)
    high = 16*atan_sum(5, 44)-4*atan_sum(239, 17)
    return Ball.enclose(low, high)


PI = pi()


@cache
def trig(x, cosine=False):
    """sin(pi*x) or cos(pi*x) for rational x by Taylor at zero."""
    y = x % 2
    sign = 1
    if y > 1:
        y -= 1
        sign = -1
    if y > Q(1, 2):
        y = 1-y
        if cosine:
            sign *= -1
    t = PI*y
    z = -t*t
    term = Ball.enclose(1) if cosine else t
    val = term
    for j in range(1, 43):
        k = 2*j+int(not cosine)
        term = term*z/(k*(k-1))
        val += term
    # The Taylor remainder is smaller than 2^85/85! for either parity.
    assert 2**85*UNIT < factorial(85)
    return sign*val+Ball(-1, 1)


@cache
def decay(x):
    """exp(-x) at a nonnegative rational argument by scaling and squaring."""
    assert x >= 0
    x = Q(x)
    if x > 1:
        a = decay(x/2)
        return a*a
    # Alternating bounds through degrees 51 and 52.
    term = val = Q(1)
    for k in range(1, 52):
        term = -term*x/k
        val += term
    return Ball.enclose(val, val-term*x/52)


# The ray has turns U/16. The left endpoint is r = 143/144.
U = (5, 5, 1, -11)
D = 16*144
PAIRS = tuple(combinations(range(4), 2))
STENCIL = dict(zip(range(-3, 4), (-1, 9, -45, 0, 45, -9, 1), strict=True))


def entry(k):
    nums = tuple(143*u+D*h for u, h in zip(U, k, strict=True))
    energy = Q(sum(a*a for a in nums)-sum((143*u)**2 for u in U), D**2)
    rate = Q(2*sum(a*u for a, u in zip(nums, U, strict=True)), D*16)

    def det(i, j):
        y = [a+i*u+j*int(t == 0) for t, (a, u) in enumerate(zip(nums, U, strict=True))]
        return prod(y[b]-y[c] for b, c in PAIRS)

    # Sample the Vandermonde alone at r+i/144 and h=j/D.
    # The two first derivatives and the mixed derivative are exact.
    v = Q(det(0, 0), D**6)
    vr = Q(144*sum(t*det(i, 0) for i, t in STENCIL.items()), 60*D**6)
    vh = Q(sum(t*det(0, i) for i, t in STENCIL.items()), 60*D**5)
    vrh = Q(144*sum(s*t*det(i, j) for i, s in STENCIL.items()
                    for j, t in STENCIL.items()), 3600*D**5)
    y = Q(nums[0], D)
    # P(T) = A + BT + CT^2 - H(D0 + D1 T).
    return energy, (vrh, -2*(Q(U[0], 16)*v + y*vr) - rate*vh,
                    2*rate*y*v, vh, -2*y*v)


def coefficients():
    for i in range(7):
        assert sum(a*(s**i) for s, a in STENCIL.items()) == 60*int(i == 1)
    H = Ball.enclose(0)
    for i, j in PAIRS:
        if U[i] != U[j]:
            x = Q(U[i]-U[j], 16)
            y = x*Q(143, 144)
            assert 0 < y < 1
            H += PI*x*trig(y, True)/trig(y)
    assert -289 < H < -288
    data = {}
    for k in product(range(-3, 4), repeat=4):
        if sum(k):
            continue
        d, vals = entry(k)
        assert d >= 0
        row = data.setdefault(d, [Q(0)]*5)
        for j, x in enumerate(vals):
            row[j] += x
    assert len(data) == 118
    return {d: (a-H*u, b-H*v, Ball.enclose(c))
            for d, (a, b, c, u, v) in sorted(data.items())}


def term(q, a, b, c, k, absolute=False):
    # Coefficient in exp(RATE*(T-L))*F(T) in powers (RATE*(T-L))^k / k!.
    if absolute:
        a, b, c = abs(a), abs(b), abs(c)
    result = a*q**k
    if k:
        result += b*(k*q**(k-1))
    if k >= 2:
        result += c*(k*(k-1)*q**(k-2))
    return result


def early():
    table = coefficients()
    assert PI*PI > L*Q(3, 2)
    # Bound every omitted shell by 3000 * T^2 * B^11 * exp(-m(m-1)*T).
    # These bounds decrease for T >= L. The ratio at m=4 bounds all others.
    first = 3000*L**2*10**11*decay(12*L)
    ratio = Q(6, 5)**11*decay(8*L)
    assert ratio < Q(1, 2) and 2*first < Q("1e-16")
    residue = 2*first
    main = []
    for d, (a, b, c) in table.items():
        e = decay(d*L)
        if d >= RATE:
            assert d*L > 2
            residue += e*(abs(a)+L*abs(b)+L**2*abs(c))
        else:
            main.append((1-d/RATE, e*(a+L*b+L**2*c), e*(b+2*L*c)/RATE, e*c/(RATE**2)))
    assert residue < Q("2e-10") and len(main) == 15
    assert list(table)[:3] == [0, Q(1, 72), Q(49, 96)]
    assert main[0][3] == Ball(0, 0)
    for k in range(N):
        assert sum(term(*row, k) for row in main) < -Q("2e-9")
    print("15 energies. First 32 coefficients below -2e-9. Residue below 2e-10.")

    # The two largest bases give a linear sequence plus a quadratic
    # multiplied by q^k. Divide their second difference by q^k.
    # The resulting quadratic and its first two differences are negative at N.
    q = main[1][0]

    def pair(k):
        return term(*main[0], k)+term(*main[1], k)

    def scaled_second(k):
        return (pair(k+2)-2*pair(k+1)+pair(k))/q**k

    a, b, c = (scaled_second(N+j) for j in range(3))
    assert pair(N) < -Q("1e-5") and pair(N+1) < pair(N)
    assert a < 0 and b < a and c-2*b+a < 0
    # For the other terms, the ratio between successive absolute
    # monomial bounds is at most their base times (k+1)/(k-1).
    assert all(0 < row[0] < Q(N-1, N+1) for row in main[2:])
    assert sum(term(*row, N, True) for row in main[2:]) < Q("2e-6")
    print("At k >= 32 the first pair stays below -1e-5 and the rest is below 2e-6.")


def bracket():
    # Branch each partition through GL(3), GL(2), GL(1), grouping by
    # Casimir and Laurent degree. The character ray is the inverse
    # of the Gaussian ray up to permutation. The slope has the same sign.
    shells = [shell(w) for w in range(10)]
    # For width w, count <= (w+1)^2, dimension <= (w+1)^6 and
    # angular frequency <= 11 pi w/8 < 5w. The Casimir is >= w(w+6)/2.
    assert 11*PI < 40
    first = 11**14 * 50 * decay(120)
    ratio = Q(12, 11)**14*Q(11, 10)*decay(Q(81, 4))
    assert ratio < Q(1, 2) and 2*first < Q("1e-32")
    for i, sign in ((0, -1), (1, 1)):
        t = Q(LEFT+i, DEN)
        assert t > Q(3, 2)
        s = Q(143, 144)
        total = Ball.enclose(0)
        for group in shells:
            for p, row in group.items():
                total -= decay(t*p/4)*sum(trig(s*k/8)*(k*v) for k, v in row.items())
        assert sign*total*PI/8 > Q("1e-15")+2*first
    print(f"1.{LEFT-DEN:012} < threshold < 1.{LEFT+1-DEN:012}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    early()
    bracket()
