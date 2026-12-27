"""Independent interval checks for the dual root tori of flat-surfaces.tex.

For the two exceptional duals use complete reflection orbits, restricting
to the root lattice for the Fourier series. Supplement the analytic A*, D* and
half-integral D proofs by checks of their sign tests at sample times.
Requires python-flint. Only the exceptional calculations enter the proof.
"""
from collections import Counter, defaultdict

from flint import arb, ctx

from audit_flat_roots import bound_theta, check_poly, diagram, dual_orbits


def exceptional(n):
    graph, c, g = diagram(n)
    q, base = {6: ((1, 2, 0, 0, 0, 1), 6),
               7: ((3, 0, 0, 0, 0, 0, 2), 8)}[n]
    den = 9-n
    z = [sum(x*y for x, y in zip(q, row)) for row in g]
    q2 = sum(x*y for x, y in zip(z, q))
    m = den*base**2
    assert 0 < q2 < m
    images = Counter()
    freq = defaultdict(Counter)
    P = F = 0
    for norm, integral, weights in dual_orbits(n, graph, g):
        for w in weights:
            a = sum(x*y for x, y in zip(w, z))
            b = norm*base**2 - 2*base*a + q2
            if b < 5*m:
                images[b] += base*a-q2
                P += 1
            if integral:
                freq[norm][a % (den*base)] -= a
                F += 1
    assert P == (1152 if n == 6 else 1690)
    assert F == (4159 if n == 6 else 14673)
    # Group by squared lengths, with q2 removed, and expand the sparse powers.
    assert min(images) == q2
    assert all((k-q2) % base == 0 for k in images)
    direct = {(k-q2)//base: arb(v)/m for k, v in images.items()}
    waves = {}
    for norm, row in freq.items():
        if norm == 0:
            continue
        waves[norm] = sum(value*(arb(2*k)/(den*base)).sin_pi()
                          for k, value in row.items())/(den*base)
    alpha = arb(9)/2
    beta = arb.pi()**2/alpha
    first = check_poly(direct, den*base, alpha, arb(1)/50) + arb(q2)/m
    second = check_poly(waves, den, beta, arb(1)/2)
    for b, R, a, t in [(c.inv(), 5, first, alpha), (c, 11, second, beta)]:
        assert bound_theta(b)*arb(R).sqrt()*((a-R)*t + arb(R)/2).exp() < arb(1)/200
    print(f"E{n}*: {P} images, {F} frequencies, 1024 interval checks and both tails.")


def line(s, x, alt=1):
    # Value and ordinary derivative of the periodized line Gaussian,
    # with optional alternating signs. |x|<=1 in all tests.
    N = 24
    assert abs(x) <= 1 and s >= arb(1)/2
    err = arb(0, 10*(1+s)*(N+1)*(-s*N**2).exp())
    f = g = err
    for k in range(-N, N+1):
        a = alt**abs(k)
        y = a*(-s*(x-k)**2).exp()
        f += y
        g -= 2*s*(x-k)*y
    return f, g


def central(m, s):
    # Use the H recursion from the order lemma. Extend the linear sum
    # over all integer a, bounding the omitted terms by the grid maximum.
    h = [arb(1)]
    for r in range(2, m+1):
        old = h
        L = r-1
        t = s*r/L

        def coefficient(j):
            x = arb(j)*L/r
            bound = (1+(arb.pi()/s).sqrt())**L
            error = arb(0, 4*bound*(-t*23**2).exp())
            return sum(old[a % L]*(-t*(x-a)**2).exp() for a in range(j-24, j+25))+error

        h = [coefficient(j) for j in range(r//2+1)]
        h += h[(r+1)//2-1:0:-1]
    return h


def projection(n, s):
    m = n-2
    v = arb(1)/(2*n)
    h = central(m, s)
    b = 2*s*m/n

    def conv(x):
        return sum(y*line(b, x-arb(j)/m)[0] for j, y in enumerate(h))

    # Product identity, folded in the two active coordinates.
    return conv(arb(1)/2)*line(2*s, v)[1]-conv(0)*line(2*s, arb(1)/2-v)[1]


def checks():
    tests = 0
    for s in map(arb, ("0.5", "2", "5", "7.999", "8", "8.001", "10", "16", "48", "100")):
        for n in (4, 5, 6, 7, 8, 10, 13, 20):
            assert projection(n, s) > 0
            tests += 1
        a = line(s, arb(0))[0]
        b = line(s, arb(0), -1)[0]
        c = line(s, arb(1)/2)[0]
        u = arb(1)/3
        f, df = line(s, u)
        g, dg = line(s, u, -1)
        h, dh = line(s, u-arb(1)/2)
        for r in range(3, 29):
            x = arb(r-2)/(4*(r-1))
            y = x-arb(1)/2
            p, dp = line(s, x)
            q, dq = line(s, y)
            sign = c*p**(r-2)*dp + a*q**(r-2)*dq
            if r == 4:
                assert sign.contains(0)
            else:
                assert (4-r)*sign > 0
            tests += 1
            if r >= 6 and r % 2 == 0:
                v = f**2*df*a**(r-3)-g**2*dg*b**(r-3)+h**2*dh*c**(r-3)
                if r == 8:
                    assert v.contains(0)
                else:
                    assert (8-r)*v > 0
                tests += 1
    print(f"{tests} classical derivative checks including symmetry zeros.")


if __name__ == "__main__":
    ctx.prec = 512
    for rank in (6, 7):
        exceptional(rank)
    checks()
