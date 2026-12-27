"""Check the three-coordinate test on intermediate A lattices.

Use the same masses in three different sums. In both lattice sums,
group by a common fractional part of the coordinates. Compare with
the single progression used in the proof. These comparisons at selected
times supplement the two proofs for the full interval.
"""
from flint import arb, arb_poly, ctx


def central(t, N):
    # Compute H_m(j) as a Gaussian tilt of a Laurent coefficient.
    # Drop |i|>J and use a product bound for the omitted part.
    J = 32
    assert t >= arb("0.49")
    base = arb_poly([(-t*h*(h-1)).exp() for h in range(-J, J+1)])
    one = 2+2/((2*t).exp()-1)
    missing = 2*(-t*J*(J+1)).exp()/(1-(-t).exp())
    err = arb(0, N*one**(N-1)*missing)
    assert err.abs_upper() < arb("1e-90")
    p = arb_poly([1])
    out = {}
    for m in range(1, N+1):
        p *= base
        first = [(p[m*J+j]+err)*(-t*j*(m-j)/m).exp() for j in range(m//2+1)]
        out[m] = [first[min(j, m-j)] for j in range(m)]
    return out


def derivatives(k, d, t, masses, dual):
    n = k*d
    L = n-3
    h, g = masses[3], masses[L]
    # On the image side the common coordinate offset is -a/d.
    # The first three integer coordinates sum to j. Then the last L
    # sum to ak-j. Poisson exchanges k and d and uses phase j/3.
    c, e = (d, k) if dual else (k, d)
    A = t*n/(3*L)
    assert A > arb("0.16")
    # |j-3a/e|>N-3 for an omitted j. A decreasing first moment
    # summed from the left endpoint is bounded by its preceding integral.
    N = 56
    assert h[0] > h[1] > 0 and all(g[0] > x > 0 for x in g[1:])
    limit = e*h[0]*g[0]*(-A*(N-4)**2).exp()/A
    moment = arb(0, limit)
    three = (0, arb(3).sqrt()/2, -arb(3).sqrt()/2)
    coeffs = [h[j]*three[j] if dual else -h[(1+j) % 3] for j in range(3)]
    for a in range(e):
        shift = arb(3*a)/e
        for j in range(-N, N+1):
            if dual and not j % 3:
                continue
            y = j-shift
            moment += y*(-A*y*y).exp()*coeffs[j % 3]*g[(a*c-j) % L]
    # The progression is j=-1, with a arbitrary. Shifting a by e
    # changes j by 3. Bound the error by that of the two-sided sum.
    reduced = arb(0, 2*limit)
    factor = arb(3).sqrt()*h[1] if dual else h[0]-h[1]
    for a in range(-e*20, e*20):
        y = 1+arb(3*a)/e
        reduced += y*(-A*y*y).exp()*factor*g[(1+c*a) % L]
    assert moment.overlaps(reduced), (n, k, dual, moment, reduced)
    if n in (8, 9):
        assert moment.contains(0) and reduced.contains(0)
    else:
        assert all(x*(n-8) > 0 for x in (moment, reduced))
    if not dual:
        return -2*t*moment
    # The covolume of the original lattice is sqrt(n)/d.
    pi = arb.pi()
    return -2*pi*moment*d/arb(n).sqrt()*(t/pi)**(arb(n-1)/2)


def main():
    ctx.prec = 480
    count = 0
    for s in (arb(1), arb.pi(), arb(8), arb(20)):
        b = arb.pi()**2/s
        alpha = central(s, 157)
        beta = central(b, 157)
        # All 438 pairs, the two A5 tests, the exceptional symmetries
        # in dimensions 7 and 8, and several cases above the cutoff.
        pairs = [(k, n//k) for n in range(6, 143) for k in range(2, n//2+1) if n % k == 0]
        for k, d in pairs+[(11, 13), (13, 11), (2, 80), (80, 2), (4, 40), (40, 4)]:
            x = derivatives(k, d, s, alpha, False)
            y = derivatives(k, d, b, beta, True)
            assert x.overlaps(y), (k, d, s, x, y)
            count += 1
    print(f"Both full sums and both progressions agree in {count} comparisons.")


if __name__ == "__main__":
    main()
