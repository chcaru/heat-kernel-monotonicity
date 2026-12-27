"""Independent checks of the reflected kernel theorem in su-mean.tex.

Each entry includes an enclosure for all discarded images. These
particular minors are not needed for the analytic proof. Python 3.12
and python-flint 0.9.0 suffice.
"""
from itertools import combinations

from flint import arb, arb_mat, ctx


def reflected_matrix(T, nu, size):
    """Different row and column grids, both including 0 and T."""
    x = [T*i/(size-1) for i in range(size)]
    a = [T*i*i/(size-1)**2 for i in range(size)]
    M = 1
    ratio = (-2*nu*T).exp()
    while not ratio**M < arb(2)**(-ctx.prec):
        M *= 2
    # g(y) <= 4 exp(-|y|). When |j| > M, each of the two image
    # distances is at least 2T(|j|-1). Sum both signs of j.
    tail = 4*arb(4)**nu*ratio**M/(1-ratio)

    def value(s, t):
        z = arb(0, tail)
        for j in range(-M, M+1):
            for y in (s+t+2*T*j, s-t+2*T*j):
                z += (2/(1+y.cosh()))**nu
        return z

    return [[value(s, t) for t in a] for s in x]


def check(T, nu, size):
    mat = reflected_matrix(T, nu, size)
    counts = []
    for d in range(1, size+1):
        total = 0
        for rows in combinations(range(size), d):
            for cols in combinations(range(size), d):
                sub = arb_mat([[mat[i][j] for j in cols] for i in rows])
                det = sub.det()
                if not det > 0:
                    raise ArithmeticError((T, nu, rows, cols, det))
                total += 1
        counts.append(total)
    print("T", T.str(4), "power", nu.str(4), "minors by size", counts)
    return sum(counts)


if __name__ == "__main__":
    ctx.prec = 420
    checked = sum(check(T, nu, 6) for T in (arb(3)/2, arb(5), arb(17))
                  for nu in (arb(1)/2, arb(1), arb(7)/3, arb(4)))
    print("Strictly positive determinants:", checked)
