"""Numerical audit of su-feet.tex over both parities.

Run with Python 3.12, python-flint 0.9.0 and mpmath 1.3.0. The separate
check_su_feet_bounds.py checks the exact algebra and the scalar endpoints.
Here the determinants, derivatives and folded kernels are numerical only.
"""
from audit_su_central_order import coefficients, working_array, mp, ctx
from audit_su_mean import check


def blocks(n, time, num, den):
    """Start with an arbitrary D in (0,1/2), independently of the label."""
    mp.dps = 69
    ctx.prec = 580+3*n*time
    e = n % 2
    h = (n-2)//2
    T = mp.mpf(time)
    D = mp.mpf(num)/den
    zero = mp.mpf(0)
    X, V, acc, _, _ = working_array([zero]*(n-1)+[D], T)
    base = working_array([zero]*n, T)[0]
    lower = working_array([zero]*(n-1), T)[0]
    assert all(base(i) < lower(i) < base(i+1) for i in range(n-1))
    assert all(base(i) < X(i) for i in range(n))
    tol = mp.mpf("1e-36")
    assert all(V(i+1) > V(i)-tol for i in range(n))

    c = (X(h)+X(h+e))/2
    L = [c-X(h-l) for l in range(h+1)]
    R = [X(h+e+l)-c for l in range(h+2)]
    w = [l-r for l, r in zip(L, R)]
    G = [R[i]-R[i-1] for i in range(h+2)]
    delta = [w[i]-w[i-1] for i in range(h+1)]
    assert all(delta[s] >= -tol and G[s]+delta[s] <= G[s+1]+tol for s in range(1, h+1))
    u = [V(i)-(2*i+1+2*D)/n for i in range(n)]
    depth = max(3, int(60/T)+1)

    def correction(i):
        return mp.fsum(1/mp.expm1(X(i)-X(i-k))-1/mp.expm1(X(i+k)-X(i))
                       for k in range(1, n*(depth+2)))

    b = [u[i]/2-correction(i)/n for i in range(n)]
    assert abs(mp.fsum(b)) < tol

    def sums(a):
        return [mp.fsum(a[h-s+1:h+e+s]) for s in range(h+2)]

    U, B, dU = map(sums, (u, b, acc))
    tau = mp.pi**2*(n-1)/T
    threshold = 2*mp.log(n)+5
    N = n*n*mp.exp(-tau)
    if N <= mp.exp(-4):
        assert all(abs(X(i)*n/(2*T)-i-D-mp.mpf(".5")) <= N for i in range(n))
    if tau >= threshold:
        assert max(b[:h])*n <= 4*tau*N
    assert min(X(i+1)-X(i) for i in range(n)) >= (16 if n >= 6 else 14)/max(tau, threshold)

    def f(t):
        return mp.cosh(t/2)/mp.sinh(t/2)**3

    def k(t):
        return 1/(mp.cosh(t)+1)

    def cost(s):
        return 3 if s == 1 and not e else 2

    def charge(s):
        z = mp.exp(-G[s])
        a = 2 if z*6 > 1 else mp.mpf("3.5")
        return mp.sqrt(z*(1+a*z)/cost(s))/(1-z)**2

    for s in range(1, h+1):
        g, d = G[s], delta[s]
        assert dU[s] >= f(g)-f(g+d)-tol
        dw = u[h-s+1]+u[h+e+s-1]-u[h-s]-u[h+e+s]
        assert abs(dw-(cost(s)*U[s]-U[s-1]-U[s+1])) < tol
        integral = f(g)*d-1/mp.sinh(g/2)**2+1/mp.sinh((g+d)/2)**2
        assert cost(s)*U[s]**2 >= 2*integral-tol
        assert B[s] >= charge(s)*(-mp.expm1(-d))-tol

    # Force every pair to reverse by evaluating at the central midpoint.
    # Also check intermediate points that only reverse a suffix of the pairs.
    scalar_max = zero
    min_dot = mp.inf
    for fraction in [0, mp.mpf(".6"), 1]:
        y = fraction*w[h]/2
        for s in range(1, h+1):
            z, v = mp.exp(-G[s]), mp.exp(-R[s-1]-y)
            ratio = k(R[s]+y)/(k(R[s-1]+y)-k(R[s]+y))
            majorant = b[h-s]+mp.fsum(b[h-l]*(1+v*z)**2*z**(l-s) for l in range(s+1, h+1))
            load = ratio*majorant/charge(s)
            assert 0 <= load < 1
            scalar_max = max(scalar_max, load)
        for a in [mp.mpf(1), zero, mp.mpf("-.9999")]:
            def kernel(t):
                return mp.fsum(1/(mp.cosh(t+2*k0*T)+a) for k0 in range(-depth, depth+1))

            direct = mp.fdot(b, [kernel(X(i)-c+y) for i in range(n)])
            dr = [kernel(r+y) for r in R]
            gain = [B[s]*(dr[s-1]-dr[s]) for s in range(h+2)]
            diff = [kernel(l-y)-dr[i] for i, l in enumerate(L)]
            grouped = mp.fsum(gain[1:])+mp.fsum(b[h-l]*diff[l] for l in range(1, h+1))
            grouped += e*b[h]*diff[0]
            assert abs(grouped-direct) < tol and direct > 0
            min_dot = min(min_dot, direct)
            spent = [zero]*(h+2)
            for l in range(1, h+1):
                if diff[l] >= 0:
                    continue
                amount = zero
                for s in range(1, l+1):
                    piece = -mp.expm1(-delta[s])*(dr[s-1]-dr[s])*k(R[l]+y)
                    piece /= k(R[s-1]+y)-k(R[s]+y)
                    spent[s] += b[h-l]*piece
                    amount += piece
                assert amount >= -diff[l]-tol
            assert all(spent[s] <= gain[s]+tol for s in range(1, h+1))

    # The uncorrected mixed derivative must reverse sign under inversion.
    eps = mp.mpf("1e-18")

    def derivatives(D0):
        def eval_at(d):
            A, AT, _ = coefficients([zero]*(n-1)+[d], T)
            return [AT[j]/A[j]+(j+d)**2/n for j in range(n)]
        return [(p-m)/(2*eps) for p, m in zip(eval_at(D0+eps), eval_at(D0-eps))]

    left = derivatives(D)
    right = derivatives(1-D)
    assert max(abs(a+b0) for a, b0 in zip(left, reversed(right))) < mp.mpf("1e-29")
    for j in range(1, h+1):
        if D*(n-1) <= j:
            assert left[j]+2*((n-1)*D-j)/n < 0
    if e:
        assert abs(derivatives(mp.mpf(".5"))[h+1]) < mp.mpf("1e-29")

    print("n", n, "T", time, "D", str(num)+"/"+str(den),
          "max load", mp.nstr(scalar_max, 6), "min dot", mp.nstr(min_dot, 6), flush=True)


if __name__ == "__main__":
    for args in ((4, 2, 1, 50), (4, 10, 49, 100), (5, 7, 1, 4),
                 (6, 2, 2, 5), (6, 5, 1, 10), (6, 7, 2, 5), (6, 16, 49, 100),
                 (7, 11, 1, 3), (8, 9, 3, 7), (8, 20, 1, 20), (9, 13, 3, 8),
                 (10, 7, 4, 9), (11, 18, 2, 5), (12, 20, 5, 11), (14, 21, 6, 13)):
        blocks(*args)

    mp.dps = 65
    quad = mp.gauss_quadrature(64, "legendre")
    for n, j, T, den in ((6, 2, 4, 1), (6, 2, 12, 1), (6, 2, 25, 2),
                         (7, 2, 7, 2), (8, 3, 16, 1), (9, 3, 18, 1),
                         (10, 4, 10, 1), (10, 3, 14, 3), (12, 5, 23, 1),
                         (13, 5, 21, 2)):
        check(n, T, *quad, label=j, fraction=mp.mpf(1)/den)
