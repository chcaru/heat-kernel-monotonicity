"""Exact coefficient checks in Section 7 of su-neighbors.tex.

Uses only Python's standard library. Coefficients in ascending order.
No heat-kernel evaluations or floating-point tests.
"""
from fractions import Fraction as Q
from math import comb


class Poly:
    def __init__(self, *a):
        self.a = tuple(Q(x) for x in a)

    @staticmethod
    def cast(x):
        return x if isinstance(x, Poly) else Poly(x)

    def __add__(self, x):
        from itertools import zip_longest
        return Poly(*(u+v for u, v in zip_longest(
            self.a, self.cast(x).a, fillvalue=0)))

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-x for x in self.a))

    def __sub__(self, x):
        return self + -x

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        right = self.cast(x).a
        a = [Q(0)]*(len(self.a)+len(right)-1)
        for i, u in enumerate(self.a):
            for j, v in enumerate(right):
                a[i+j] += u*v
        return Poly(*a)

    __rmul__ = __mul__

    def __pow__(self, p):
        out = Poly(1)
        for _ in range(p):
            out *= self
        return out

    def lower(self, lo, hi, d):
        """Least coefficient after b=(lo+hi*w)/(1+w), times (1+w)^d."""
        if len(self.a) != d+1:
            raise ArithmeticError("degree mismatch")
        out = [Q(0)]*(d+1)
        for i, a in enumerate(self.a):
            for j in range(i+1):
                x = a*comb(i, j)*lo**(i-j)*hi**j
                for k in range(d-i+1):
                    out[j+k] += x*comb(d-i, k)
        return min(out)


def compare():
    b = Poly(0, 1)
    P = Q("9.87")
    u = b-Q("5.25")
    R = Q(".0234")+Q(".0167")*u+Q(".0033")*u**2
    mid = Q("5.875")
    for L, lo, hi in [(4*b-14, Q("4.7"), mid), (b+Q(29, 8), mid, Q(7))]:
        D = P*L-b*b
        for s in [Q(".9"), Q(1)]:
            Y = 2*(1-4*R)*P*L-s*D
            G = ((b-33*P*R**4)*Y**2
                 -(2*(P-s*b)+s*P*(18*R**2+52*R**5))*D*Y
                 -(8*P*s-2*s*s*b)*R*D**2)
            low_y, low_g = Y.lower(lo, hi, 3), G.lower(lo, hi, 15)
            if low_y <= 60 or low_g <= 900:
                raise ArithmeticError((lo, hi, s, low_y, low_g))
            print(lo, hi, "sigma", s, "floors of minima",
                  low_y//1, low_g//1)


if __name__ == "__main__":
    compare()
