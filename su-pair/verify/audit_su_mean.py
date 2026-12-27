"""Numerical consistency checks for the all-time argument at a projected point on a central edge.

Run from the root with Python 3.12, python-flint 0.9.0 and mpmath 1.3.0.
The Gaussian lifts, image sums and Fourier integrals are truncated.
No result of the script is used in the proof.
"""
from audit_su_central_order import coefficients, working_array, mp, ctx


def check(n, time, nodes, weights, label=1, fraction=1):
    mp.dps = 65
    ctx.prec = 610+2*n*time
    T = mp.mpf(time)
    m = n-1
    assert 0 < 2*label < m and 0 < fraction <= 1
    D = mp.mpf(label)*fraction/m
    offset = label-1

    def at_center(func):
        return lambda i: func(i+offset)

    jet = [mp.mpf(0)]*m
    X, velocity, _, _, _ = working_array(jet+[D], T)
    q = (X(-1)+X(0))/2
    X, velocity = at_center(X), at_center(velocity)
    c = (X(0)+X(1))/2
    upper = X(1)
    K = int(30*n/T)+2*n
    indices = range(-K, K+1)
    eps = mp.mpf('1e-14')
    tol = mp.mpf('2e-17')

    # Center the Laurent series at the target coefficient. Keep the tilt fixed
    # while changing D. Raw Wronskian coefficients give kappa = 1.
    def data(a, angle=D):
        A, AT, _ = coefficients(jet+[angle]*a, T)
        r = m+a

        def coeff(shift):
            k = label+shift
            j = k % r
            return A[j]*mp.exp(c*shift-T*((k+a*angle)**2-(j+a*angle)**2)/r)

        return {j0: coeff(j0) for j0 in indices}, AT[label]/A[label]

    H, A, V = [data(a)[0] for a in range(3)]
    plus, fplus = data(1, D+eps)
    minus, fminus = data(1, D-eps)
    # j - E[L_j] follows directly from the uncorrected coefficient.
    direct = -((fplus-fminus)/(2*eps)+2*D)/2
    assert direct > 0
    Jp = {j0: (minus[j0]/minus[0]-plus[j0]/plus[0])/(2*eps)
          for j0 in indices if j0}

    # Reconstruct the original mean independently by differencing the
    # Stein kernels. Use the upper sum on the left, lower sum on the right.
    Y = at_center(working_array(jet, T)[0])
    def tau(values, i):
        w = mp.exp(Y(i)-c)
        p = {k: v*w**k for k, v in values.items()}
        center = mp.fsum(k*v for k, v in p.items())/mp.fsum(p.values())
        if i < 1:
            return mp.fsum((k-center)*p[k] for k in range(1, K+1))/p[0]
        return mp.fsum((center-k)*p[k] for k in range(-K, 1))/p[0]

    tail = int(24*m/T)+n
    cdf = [(tau(minus, i)-tau(plus, i))/(2*eps)
           for i in range(1-tail, tail+1)]
    assert all(x < y for x, y in zip([0]+cdf, cdf+[1]))
    law = mp.fsum(cdf)-tail
    assert abs(law-direct) < tol, (law, direct)

    # Conditional contributions by coefficient integrals on a circle.
    def eval_series(values, z):
        return mp.fsum(v*z**j0 for j0, v in values.items())

    # The two angles may vary independently. Use logarithms of the
    # individual factors to avoid a branch choice for the full product.
    def phase(arr, theta, tilt=c):
        z = mp.expj(theta)
        forward = mp.fsum(mp.arg(1+z*mp.exp(tilt-arr(i))) for i in range(1, K+1))
        backward = mp.fsum(mp.arg(1+z*mp.exp(arr(1-i)-tilt)) for i in range(1, K+1))
        return forward-backward

    bound = (2*D-(velocity(0)+velocity(1))/2)/(2*mp.cosh(X(1)-c))
    assert bound < 0
    angles = [mp.pi*s/13 for s in (1, 3, 6, 8, 11, 12)]
    high = [phase(Y, t) for t in angles]
    low = [phase(X, t) for t in angles]
    for t, u in zip(angles, high):
        assert -t < u < 0 and abs(mp.arg(eval_series(H, mp.expj(t)))-u) < tol
        for phi, v0 in zip(angles, low):
            assert v0 > -tol and u/mp.sin(t)+v0/mp.sin(phi) <= bound+tol
    for t, v0 in zip(angles, low):
        assert abs(mp.arg(eval_series(A, mp.expj(t)))-v0) < tol

    # Use the kernel at the far endpoint for both the value and
    # the increment of the left-side normalized phase deficit.
    previous_gap = previous_right = mp.mpf(0)
    for t in angles:
        floor = (2*label-1-(n-2)*D)*T/2*mp.fsum(1/(mp.cosh((2*j+1)*T)+mp.cos(t))
                              for j in range(-K, K))
        gap = (-phase(X, t, q)-t/2)/mp.sin(t)-floor
        right = (phase(X, t, upper)-t/2)/mp.sin(t)
        assert gap >= previous_gap-tol and right >= previous_right-tol
        previous_gap, previous_right = gap, right

    # Test the real-period multiplier and additive drift away from
    # the poles. Jp is J' and P is centered at the target label.
    def P(z):
        return eval_series(A, z)/A[0]

    drift_error = mp.mpf(0)
    for t in angles:
        z = mp.expj(t)
        zp = z*mp.exp(2*T)
        z0 = z*mp.exp(-2*T)
        for u, v in ((z0, z), (z, zp)):
            delta = eval_series(Jp, v)/P(v)-eval_series(Jp, u)/P(u)
            drift_error = max(drift_error, abs(delta-2*T))
    assert drift_error < tol, (n, time, drift_error)

    # Evaluate the undivided minor at each pole of J'/P. The
    # residues are positive and add up to the real-period drift.
    residues = []
    for i in range(n):
        z = -mp.exp(X(i)-c)
        pd = eval_series({j: j*u for j, u in A.items()}, z)/A[0]
        fr = eval_series(Jp, z)
        assert pd*fr > 0
        assert abs(pd*fr/(eval_series(H, -z)*eval_series(V, -z)/A[0]**2)-1) < tol
        residues.append(fr/pd)
    assert abs(mp.fsum(residues)-2*T) < tol

    H1 = {j0: v*j0 for j0, v in H.items()}
    V1 = {j0: v*j0 for j0, v in V.items()}
    eta = hmass = vmass = mp.mpf(0)
    sites = (-1, 0, 1, 2, 3)
    empty = {j: mp.mpf(0) for j in sites}
    minor = {k: mp.mpf(0) for k in range(-3, 4)}
    exponent_cdf = mp.mpf(0)
    Hlow = {k: v for k, v in H.items() if k <= 0}
    steps = 2*(int(70/(X(1)-c))+30)
    for i in range(steps//2+1):
        z = mp.expjpi(mp.mpf(2*i)/steps)
        h = eval_series(H, z)
        v = eval_series(V, z)
        r = 1/eval_series(A, -z)
        if 0 < i < steps//2:
            assert h.imag < 0 and (h*r).imag < 0
        r *= (1 if i in (0, steps//2) else 2)/(steps*A[0])
        eta += (h*v*r).real
        for k in minor:
            minor[k] += (h*v*r/z**k).real
        for j in sites:
            empty[j] += (h*v*r/(1+z*mp.exp(c-Y(j)))).real
        exponent_cdf += (eval_series(Hlow, z)*v*r).real
        hmass += (eval_series(H1, z)*v*r).real
        vmass += (h*eval_series(V1, z)*r).real
    assert 0 < eta < 1 and hmass < 0 < vmass

    # Check Q_* = P + B' + U B at seven Laurent coefficients.
    # Here all four series have the negative tilt used in Lean. Sum
    # every period in the coefficients of U = -E log P exactly.
    def log_term(k):
        if not k:
            return mp.mpf(0)
        block = range(1, n+1) if k > 0 else range(1-n, 1)
        return (mp.sign(k)*mp.fsum(mp.exp(k*(c-X(i))) for i in block)
                / (-mp.expm1(-2*abs(k)*T)))

    U = {k: log_term(k) for k in range(-K-3, K+4)}
    test = {j: -v*(-1)**j for j, v in Jp.items()}
    def rhs(k):
        return (A[k]*(-1)**k/A[0] + k*test.get(k, 0)
                + mp.fsum(v*U[k-j] for j, v in test.items()))

    coefficient_error = max(abs(minor[k]-rhs(k)) for k in minor)
    assert coefficient_error < tol, (n, time, coefficient_error)
    Z = at_center(working_array(jet+[D, D], T)[0])
    assert all((Z(i)+Z(1-i))/2 < c for i in range(n+1))

    # Laurent extraction for d_i and direct regular parts at each zero.
    def weight(i):
        sign = 1 if i >= 1 else -1
        z = -mp.exp(-sign*(X(i)-c))
        return sign*mp.fsum(Jp[-k*sign]*z**k for k in range(1, K+1))

    def b(i):
        correction = mp.fsum(1/mp.expm1(X(i)-X(i-k))
                             - 1/mp.expm1(X(i+k)-X(i)) for k in range(1, K+1))
        return velocity(i)/2-(i+offset+D+mp.mpf('.5')+correction)/n

    B = [b(i) for i in range(n)]
    assert abs(mp.fsum(B)) < tol
    original = [B[(i-offset) % n] for i in range(n)]
    primitive = [mp.fsum(original[:i]) for i in range(n)]
    order = [(-1 if i % 2 else 1)*((i+1)//2) for i in range(n)]
    assert all(primitive[i] <= primitive[j]+tol for i, j in zip(order, order[1:]))
    # The CDF mixture uses single-site vacancies. Its mean agrees
    # with that of an auxiliary mixture of exponent laws. Compare
    # both directly to the differentiated Stein kernel at the target label.
    d = [mp.mpf(0)]*n
    regular = mp.mpf(0)
    for i in indices:
        di = weight(i)
        regular += di*(n*(velocity(i)/2-B[i % n])-D-label)
        d[i % n] += di
        for j in sites:
            empty[j] += di/(1+mp.exp(X(i)-Y(j)))
        scale = mp.exp(X(i)-c)
        exponent_cdf += di*eval_series(Hlow, scale)/eval_series(H, scale)
    cdf_error = max(abs(empty[j]-cdf[j+tail-1]) for j in sites)
    assert cdf_error < tol, (cdf_error, empty)
    discrepancy = abs(exponent_cdf-cdf[tail])
    if n == 4 and time == 7 and fraction == 1:
        assert discrepancy > mp.mpf('1e-8')
    assert abs(mp.fsum(d)+eta-1) < tol
    assert abs(2*regular+hmass+vmass) < tol
    periodic = mp.fdot(B, d)
    assert periodic > 0
    split = (m*vmass-(n+1)*hmass)/(2*n)+periodic
    split += (1-eta)*(label-m*D)/n
    assert abs(direct-split) < tol, (direct, split)

    # Independent integration on the real contour. Use the graph from
    # Lemma 6.3 and check both the phase band and the side bounds.
    sampled = [mp.mpf(0)]*n
    J = {j0: v/j0 for j0, v in Jp.items() if abs(v) > mp.mpf('1e-52')}
    Jsmall = {j0: Jp[j0] for j0 in J}
    logx = mp.mpf(0)
    cuts = [[X(j)-c for j in indices if j % n == i] for i in range(n)]
    for u, weight0 in zip(nodes, weights):
        theta = mp.pi*(1+u)/2
        z = mp.expj(theta)
        for _ in range(12):
            point = z*mp.exp(logx)
            derivative = eval_series(Jsmall, point)
            delta = eval_series(J, point).imag/derivative.imag
            if abs(delta) < mp.mpf('1e-37'):
                break
            logx -= delta
        assert abs(delta) < mp.mpf('1e-35')
        assert q < c+logx < upper and derivative.imag > 0
        # The quotient J'/P is in the upper half-plane. This recovers
        # the actual unwrapped lift, even away from the central band.
        ratio = derivative/eval_series(A, point)
        assert ratio.imag > 0
        lift = phase(X, theta, c+logx)+mp.arg(ratio)
        assert 0 < lift < mp.pi and abs(lift-mp.arg(derivative)) < tol
        if theta >= mp.pi/2:
            slope = eval_series({k: k*v for k, v in Jsmall.items()}, point)
            assert (slope/derivative).imag > 0
        factor = weight0*mp.sin(theta)*abs(derivative)**2/(4*derivative.imag)
        cosine = mp.cos(theta)
        kernel = [mp.fsum(1/(mp.cosh(x-logx)+cosine) for x in row)
                  for row in cuts]
        assert mp.fdot(B, kernel) > 0
        for i in range(n):
            sampled[i] += factor*kernel[i]
    error = max(abs(v-w) for v, w in zip(sampled, d))
    assert error < mp.mpf('1e-13'), error

    # Force the possible adverse ordering at the extreme right boundary.
    # It need not occur on the actual contour.
    if n == 4 and fraction == 1:
        L = X(1)-X(0)
        S = X(2)-X(1)
        k = (3+2*mp.sinh(L/2)**2)/(2*mp.sinh(L/2)**4)
        assert S < L < min(9*S/8, S+mp.log(mp.mpf(13)/9))
        assert B[1] > mp.sqrt(k/12)*(L-S)
        assert mp.sqrt(k/12)*mp.sinh(S) > 17*(B[0]+B[3])/8
        for v in [mp.mpf(1), mp.mpf(0), mp.mpf('-.9')]:
            a = [mp.fsum(1/(mp.cosh(x+c-upper)+v) for x in row)
                 for row in cuts]
            assert a[0] < a[2] < a[1] and mp.fdot(B, a) > 0

    print("n", n, "j", label, "D", mp.nstr(D, 5), "T", time, "deficit", mp.nstr(direct, 10),
          "periodic", mp.nstr(periodic, 8), "law error", mp.nstr(abs(law-direct), 3),
          "contour error", mp.nstr(error, 3), "CDF error", mp.nstr(cdf_error, 3),
          "minor error", mp.nstr(coefficient_error, 3),
          "drift error", mp.nstr(drift_error, 3),
          "auxiliary CDF difference", mp.nstr(discrepancy, 5), flush=True)
    return direct, periodic, eta


if __name__ == "__main__":
    mp.dps = 65
    quadrature = mp.gauss_quadrature(64, "legendre")
    for degree, t in ((4, 2), (4, 7), (4, 20), (5, 5), (6, 12),
                      (7, 9), (8, 25), (10, 18)):
        check(degree, t, *quadrature)
