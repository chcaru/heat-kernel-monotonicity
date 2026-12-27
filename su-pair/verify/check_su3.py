"""Numerical SU(3) checks that also work at repeated eigenangles.

Use the trace recurrence for symmetric powers and the decomposition
Sym^p(V) tensor Sym^q(V*) = (p,q) + Sym^(p-1)(V) tensor Sym^(q-1)(V*).
There is no division by a Weyl denominator. These finite sums are
diagnostics only. See Section 3 for the analytic proof.
"""
import mpmath as mp


def symmetric_powers(a, b, degree):
    """Return h_j and both angular derivatives, in triangle coordinates."""
    u, v = mp.exp(1j*b), mp.exp(-2j*b)
    z = 2*u*mp.cos(a) + v
    za, zb = -2*u*mp.sin(a), 2j*(u*mp.cos(a) - v)
    h = [(mp.mpc(0),)*3, (mp.mpc(0),)*3, (mp.mpc(1), mp.mpc(0), mp.mpc(0))]
    for _ in range(degree):
        x, y, w = h[-1], h[-2], h[-3]
        row = [z*x[i] - z.conjugate()*y[i] + w[i] for i in range(3)]
        for i, dz in enumerate((za, zb), start=1):
            row[i] += dz*x[0] - dz.conjugate()*y[0]
        h.append(tuple(row))
    return h[1:]  # entry p+1 holds h_p, entry 0 holds h_{-1}


def character_gradient(h, p, q):
    # Pair conjugate representations by taking real parts.
    def product_derivative(i, j, k):
        return (h[i][k]*h[j][0].conjugate() + h[i][0]*h[j][k].conjugate()).real

    return tuple(product_derivative(p+1, q+1, k) - product_derivative(p, q, k)
                 for k in (1, 2))


def run():
    degree = 42
    times = [mp.mpf(t) for t in ("0.1", "0.2", "0.736", "1", "4", "60")]
    weights = []
    for p in range(degree+1):
        for q in range(p+1):
            if p == q == 0:
                continue
            dim = (p+1)*(q+1)*(p+q+2)//2
            gap = mp.mpf(2*(p*p + p*q + q*q + 3*p + 3*q)-8)/3
            weights.append((p, q, [dim*(1 if p == q else 2)*mp.exp(-t*gap)
                                   for t in times]))
    # A rational grid in (a/pi, 3b/pi), including all three open sides.
    size = 6
    zeros, negative = 0, 0
    for i in range(size+1):
        for j in range(i+1):
            a, b = mp.pi*i/size, mp.pi*j/(3*size)
            h = symmetric_powers(a, b, degree)
            da, db = [mp.mpf(0)]*len(times), [mp.mpf(0)]*len(times)
            for p, q, coef in weights:
                ga, gb = character_gradient(h, p, q)
                for k, c in enumerate(coef):
                    da[k] += c*ga
                    db[k] += c*gb
            for t, pa, pb in zip(times, da, db):
                radial = a*pa + b*pb
                if (i, j) in ((0, 0), (size, 0), (size, size)):
                    if max(abs(pa), abs(pb)) > mp.mpf("1e-60"):
                        raise ArithmeticError(("vertex", i, j, t, pa, pb))
                    zeros += 1
                else:
                    if radial >= 0 or max(pa, pb) > mp.mpf("1e-60"):
                        raise ArithmeticError(("sign", i, j, t, pa, pb))
                    negative += 1
    print(f"SU(3), {len(times)} times, labels 0..{degree}, {mp.mp.dps} working digits")
    print(f"{negative} negative radial samples, {zeros} vertex samples within 1e-60 of zero")


if __name__ == "__main__":
    with mp.workdps(80):
        run()
