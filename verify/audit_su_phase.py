"""Independent consistency tests of the phase and conditional-mean argument.

Run from the repository root with Python 3.12, python-flint 0.9.0 and
mpmath 1.3.0. This is not an interval proof. Both the lift sums in the
coefficient calculation and all infinite expansions here are truncated.
"""
from audit_su_central_order import coefficients, working_array, mp


def check(n, time, fraction=1):
    T = mp.mpf(time)
    m = n-1
    D = mp.mpf(fraction)/m

    def data(a, angle=D):
        return [mp.mpf(0)]*m+[angle]*a

    Y, X, Z = [working_array(data(a), T)[0] for a in range(3)]
    c = (X(0)+X(1))/2
    for r, array in ((m, Y), (n, X)):
        centers = [array(-i)+array(1+i) for i in range((r+1)//2)]
        assert all(x >= y for x, y in zip(centers, centers[1:]))
    assert max(Z(-i)+Z(1+i) for i in range(n+1)) < 2*c
    assert c > 2*T*(1+D)/n

    length = int(52*n/T)+2*n
    indices = range(-length, length+1)

    def tilted(a, angle=D):
        r = m+a
        values = coefficients(data(a, angle), T)[0]

        def value(k):
            j = k % r
            shift = ((k+angle*a)**2-(j+angle*a)**2)/r
            return values[j]*mp.exp(c*k-T*shift)
        return {k: value(k) for k in indices}

    H, A, V = [tilted(a) for a in range(3)]

    def h(x):
        weights = [H[k]*mp.exp((x-c)*k) for k in indices]
        return mp.fdot(indices, weights)/mp.fsum(weights)

    for b in range(1, n//2+1):
        deficit = mp.fsum(1-h(X(i)) for i in range(1-b, 1+b))
        assert deficit > -mp.mpf('1e-42')
        if 2*b < n:
            assert deficit > 0

    # Extract the coefficient directly by circle quadrature. In the raw
    # determinant convention W(w) = H(-w)V(-w), with all jet factors
    # absorbed, so the denominator gives the mass after normalization.
    def evaluate(p, z):
        return mp.fsum(a*z**k for k, a in p.items())

    EH = {k: k*a for k, a in H.items()}
    def circle(steps):
        numerator, denominator = [], []
        for i in range(steps//2+1):
            z = mp.expjpi(mp.mpf(2*i)/steps)
            v = evaluate(H, z)
            if 0 < i < steps//2:
                assert (v/z).imag < 0
            w = -evaluate(V, z)/(z*evaluate(A, -z))
            w *= 1 if i in (0, steps//2) else 2
            numerator.append((w*evaluate(EH, z)).real)
            denominator.append((w*v).real)
        return (mp.fsum(numerator)/mp.fsum(denominator),
                mp.fsum(denominator)/(steps*A[1]))
    ratio, mass = circle(160)
    assert ratio < 1 and 0 < mass < 1

    # Independently multiply the geometric factors of the reciprocal.
    # Divide out the unknown constant by normalizing the final sum.
    series = {0: mp.mpf(1)}
    for i in range(1, length+1):
        for sign, q in ((1, mp.exp(c-X(i))), (-1, mp.exp(X(1-i)-c))):
            for a in indices:
                k = sign*a
                series[k] = series.get(k, 0)+q*series.get(k-sign, 0)
    law = [H[k]*mp.fsum(v*series.get(2-k-j, 0) for j, v in V.items())
           for k in indices]
    error = abs(mp.fdot(indices, law)/mp.fsum(law)-ratio)
    assert error < mp.mpf('1e-18')

    # Compare the centered expression against the direct mixed derivative.
    # At the foot the two tested biases add up to 1 - E L_1.
    delta = mp.mpf('1e-12')
    def energy(d):
        a, b, _ = coefficients(data(1, d), T)
        return -b[1]/a[1]-d*d
    total = (energy(D+delta)-energy(D-delta))/(4*delta)
    conditional = mass*(1-ratio)
    # Compute the remaining weights by Laurent expansion with fixed tilt.
    U, L = tilted(1, D+delta), tilted(1, D-delta)
    derivative = {k: (U[k]/U[1]-L[k]/L[1])/(2*delta) for k in indices}
    residual = mp.mpf(0)
    weights = mp.mpf(0)
    for i in indices:
        sign = 1 if i >= 1 else -1
        z = -mp.exp(-sign*(X(i)-c))
        d = -sign*mp.fsum(derivative[1-k*sign]*z**k for k in range(1, length))
        assert d > 0
        weights += d
        residual += d*(1-h(X(i)))
    assert abs(mass+weights-1) < mp.mpf('1e-16')
    assert abs(conditional+residual-total) < mp.mpf('1e-16')
    print("n", n, "T", time, "mD", fraction, "error", mp.nstr(error, 3),
          "mass", mp.nstr(mass, 7), "conditional bias", mp.nstr(conditional, 8),
          "residual", mp.nstr(residual, 8), flush=True)


if __name__ == "__main__":
    for degree, t in ((4, 3), (4, 8), (4, 24), (5, 8), (6, 15), (7, 9)):
        check(degree, t)
    check(6, 12, '0.3')
