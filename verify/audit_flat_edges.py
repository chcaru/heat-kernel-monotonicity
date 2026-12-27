"""Numerical cross-checks for A and D in flat-surfaces.tex.

Compare image sums with Fourier sums for derivatives with respect to the
edge variable. These are finite checks of the normalizations and signs.
The all-rank proofs do not use the program. Requires python-flint.
"""
from flint import arb, arb_poly, ctx


def central(m, s, N=56):
    # H_m(j) is a coefficient of the mth power times exp(s*j^2/m).
    # If an image is omitted, some |k_i-j/m| >= N, and the half-strength
    # Gaussian sum on each coordinate is bounded by 1+sqrt(2*pi/s).
    err = (-s*N*N/2).exp()*(1+(2*arb.pi()/s).sqrt())**m
    poly = arb_poly([(-s*j*j).exp() for j in range(-N, N+1)])**m
    v = [poly[m*N+j]*(s*j*j/m).exp()+arb(0, err) for j in range(m//2+1)]
    assert all(x > y for x, y in zip(v[:-1], v[1:]))
    return [v[min(j, m-j)] for j in range(m)]


def slopes(n, s, dual):
    m, pi = n-1, arb.pi()
    alpha = pi*pi/s if dual else s
    c = central(m, alpha)
    # For a dual point project (k_1,...,k_m,0) onto the hyperplane.
    # Writing h=sum k_i gives |xi|^2 = |k-(h/m)1|^2+h^2/(mn).
    # In the direct sum h is the lift index of the last coordinate.
    b = alpha/(m*n) if dual else alpha*n/m
    scale = -2*pi*(pi/s)**(arb(m)/2)/arb(n).sqrt() if dual else -2*s*n
    # The tail sum of h*exp(-b*h^2) from H+1 onward is at most the
    # integral from H. Use both signs and H_m(0) for every residue.
    H = 900 if dual else 56
    assert 2*b*H**2 > 1
    error = c[0]*(-b*H**2).exp()/b
    residual = [arb(0)]*m
    for h in range(1, H+1):
        residual[h % m] += h*(-b*h*h).exp()
    values = []
    for j in range(1, m):
        if dual:
            f = [2*c[k]*(2*pi*j*k/m).sin() for k in range(m)]
        else:
            f = [c[(j-k) % m]-c[(j+k) % m] for k in range(m)]
        values.append(scale*(sum(a*y for a, y in zip(residual, f))+arb(0, error)))
    return values


def direct_D(s, r, N=60):
    # Retain the even and odd shifts separately, with linear moments.
    # Beyond +/-N, |k-x| >= N at the first omitted index for 0<=x<=1.
    # Each ray is bounded by first term plus integral.
    err = arb(0, 4*(-s*N**2).exp()*(N+1+1/s))

    def parity(x):
        v, w = [arb(0)]*2, [arb(0)]*2
        for k in range(-N, N+1):
            f = (-s*(x-k)**2).exp()
            v[k % 2] += f
            w[k % 2] += (x-k)*f
        return [a+err for a in v], [a+err for a in w]

    u = arb(1)/3
    zero = parity(arb(0))
    edge = parity(u)
    z = [arb(1), arb(0)]
    for row in [edge[1], edge[0], edge[0]]+[zero[0]]*(r-3):
        z = [z[0]*row[0]+z[1]*row[1], z[0]*row[1]+z[1]*row[0]]
    # Change 1-u into u. This switches the required parity.
    return -6*s*z[1]


def fourier_D(s, r, N=60):
    # The dual is Z^r union (Z+1/2)^r.
    pi = arb.pi()
    a = pi*pi/s
    err = arb(0, 4*(-a*N**2).exp()*(N+1+1/a))
    result = 0
    for h in (0, 1):
        c, p, z = err, err, err
        for k in range(-N, N+1):
            x = arb(2*k+h)/2
            f = (-a*x*x).exp()
            z += f
            c += f*(2*x/3).cos_pi()
            p += x*f*(2*x/3).sin_pi()
        result -= (-1)**h*6*pi*p*c**2*z**(r-3)
    return result*(pi/s)**(arb(r)/2)/2


def main():
    ctx.prec = 512
    acount = dcount = 0
    for s in map(arb, ("0.5", "1", "2", "3", "4.5", "6", "9", "12", "16")):
        for n in range(4, 18):
            a, b = [slopes(n, s, flag) for flag in (False, True)]
            for k, (x, y) in enumerate(zip(a, b), 1):
                assert x.overlaps(y), (n, s, k, x, y)
                for value in (x, y):
                    if 2*k == n-1:
                        assert value.contains(0)
                    else:
                        assert value*(2*k-n+1) > 0, (n, s, k, value)
                acount += 1
        for r in range(3, 25):
            a, b = direct_D(s, r), fourier_D(s, r)
            assert a.overlaps(b), (s, r, a, b)
            for value in (a, b):
                if r == 4:
                    assert value.contains(0)
                else:
                    assert value*(4-r) > 0
            dcount += 1
    print(f"A: {acount} edge derivatives, D: {dcount} edge derivatives")
    print("Image and dual enclosures agree, including every symmetry zero tested.")


if __name__ == "__main__":
    main()
