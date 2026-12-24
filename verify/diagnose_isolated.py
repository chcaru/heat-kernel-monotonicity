"""Numerical diagnostic only. Requires mpmath. No interval arithmetic.

Use the explicit polynomial coefficients, the unscaled densities and
the logarithmic equation. Track the exponentially small discrepancy
in the time. The certified arguments do not use this computation.
"""
from math import comb

import mpmath as mp


def zonal(m, j, z):
    # Normalized Gegenbauer value via its polynomial, not the recurrence.
    a = mp.mpf(m-1)/2
    return (mp.fsum((-1)**k*mp.rf(a, j-k)*(2*z)**(j-2*k) /
                    (mp.factorial(k)*mp.factorial(j-2*k))
                    for k in range(j//2+1)) / comb(m+j-2, j))


def time(m, n):
    c = mp.sqrt(mp.mpf('0.5'))
    rho = 2*c - 1
    ref = mp.log((m+mp.mpf(3))/((m+1)*rho))/2
    series = []
    for dim in (m, m+2):
        row = []
        for j in range(n):
            d = comb(dim+j, j)-comb(dim+j-2, dim)
            row.append((j*(dim+j-1), d, d*zonal(dim, j, c)))
        series.append(row)

    def cut(t):
        def ratios(row):
            e = [mp.exp(-k*t) for k, _, _ in row]
            for i in (1, 2):
                v = [u*a[i] for u, a in zip(e, row)]
                yield mp.log(mp.fsum(v)/mp.fsum(v[::2]+[-x for x in v[1::2]]))
        h, z = ratios(series[0])
        _, zz = ratios(series[1])
        return (h-z-zz)*mp.exp(m*t)/(m+1)
    t = mp.findroot(cut, mp.mpf('0.432') if m == 2 else ref,
                    tol=mp.eps**mp.mpf('0.75'))
    return t, (t-ref)/(m**2*rho**m)


def main():
    print("dimension  time  normalized correction")
    for m in [2, 3, 4, 5, 12, 24, 25, 32, 64, 128, 256, 512, 1024]:
        with mp.workdps(m+70):
            t, u = time(m, 24)
            v, w = time(m, 30)
            if abs(t-v)+abs(u-w) > mp.mpf('1e-35'):
                raise ArithmeticError((m, t, u, v, w))
            print(m, mp.nstr(t, 18), mp.nstr(u, 16))
    with mp.workdps(50):
        print("Predicted limit", mp.nstr((mp.sqrt(2)-2)/(4*mp.e**2), 16))


if __name__ == "__main__":
    main()
