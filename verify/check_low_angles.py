"""Compare two independent enclosures of low-degree angular derivatives.

Run python verify/check_low_angles.py. Uses python-flint and the Gaussian
column routine from check_heat_normalization. The checks include confluence
at the walls. They are diagnostics for the analytic and Lean proofs.
"""
from flint import acb, arb, ctx, fmpq as Q

from check_heat_normalization import gamma, gaussian


def spectral_data(n, t):
    """Complete shells of width p or p+q with a single tail for all three outputs.

    A weight of Sym^p V tensor Sym^q V* has angular speeds bounded by
    4(p+q) for all the directions below. The irreducible (p,q) is a
    subrepresentation of dimension at most (p+q+1)^3 and Casimir at
    least (p+q)^2/2 + 2(p+q). For SU(2) use q=0, dimension p+1 and
    Casimir p(p+2)/2. Multiply dimension twice
    and allow (L+1)^(n-2) labels in shell L. Successive ratios decrease.
    """
    for L in range(5, 200):
        head = 4*(L+1)**(n*n-1)*(-t*(arb(L*L)/2+(n-1)*L)).exp()
        ratio = (arb(L+2)/(L+1))**(n*n-1)*(-t*(L+n-arb(1)/2)).exp()
        if ratio < 1 and head/(1-ratio) < arb("1e-113"):
            break
    else:
        raise ArithmeticError("spectral cutoff")
    rows = []
    for ell in range(L):
        if n == 2:
            rows.append((ell, 0, (ell+1)*(-t*ell*(ell+2)/2).exp()))
            continue
        for q in range(ell//2 + 1):
            p = ell-q
            dim = (p+1)*(q+1)*(ell+2)//2
            mu = Q(2*(p*p+p*q+q*q+3*ell), 3)
            # The reversed pair gives the complex conjugate.
            rows.append((p, q, dim*(1 if p == q else 2)*(-t*mu).exp()))
    return L, rows, arb(0, head/(1-ratio))


def symmetric(turns, velocity, L):
    """Symmetric powers and the derivative in one direction in radians.

    Multiply the series by the geometric series of each variable in
    succession. No reciprocal eigenvalue differences are needed.
    """
    v = [acb(1)] + [acb(0)]*(L-1)
    d = [acb(0)]*L
    for y, w in zip(turns, velocity, strict=True):
        z = acb(2*y).exp_pi_i()
        dz = acb(0, w)*z
        for j in range(1, L):
            d[j] += dz*v[j-1]+z*d[j-1]
            v[j] += z*v[j-1]
    return v, d


def spectral(turns, velocity, data):
    L, rows, err = data
    assert max(map(abs, velocity)) <= 4
    v, d = symmetric(turns, velocity, L)

    def tensor(p, q):
        a, b = v[q].conjugate(), d[q].conjugate()
        return (v[p]*a).real, (d[p]*a + v[p]*b).real

    value = slope = arb(0)
    for p, q, coef in rows:
        z, dz = tensor(p, q)
        if q:
            # Take the kernel of contraction in bidegree (p,q).
            c, dc = tensor(p-1, q-1)
            z, dz = z-c, dz-dc
        value += coef*z
        slope += coef*dz
    return value+err, slope+err


def lift_data(turns, T):
    """Differentiate the regularized determinant, then its denominator.

    Only the first column of each cluster contributes since it has
    highest derivative order. A differentiated lower-order column
    duplicates a column up to a sign after an integral change of lift.
    """
    args = turns, 0, T
    normal = gamma(len(turns), T)
    raw = gaussian(*args, target="1e-143", max_cut=40)[0]
    first = {}
    for i, u in enumerate(turns):
        if all((u-v).denom() != 1 for v in turns[:i]):
            first[i] = gaussian(*args, column_deriv=i, target="1e-143", max_cut=40)[0]
    value = raw/normal

    def along(velocity):
        assert sum(velocity) == 0
        pole = arb(0)
        for i, u in enumerate(turns):
            for j in range(i):
                r = u-turns[j]
                if r.denom() == 1:
                    assert velocity[i] == velocity[j]
                else:
                    pole += (velocity[i]-velocity[j])*(arb.pi()*r).cot()/2
        slope = sum(velocity[i]*d for i, d in first.items())/(2*arb.pi())
        return value, (slope-raw*pole)/normal

    return along


def points(n):
    for i in range(10):
        for j in range(i+1 if n == 3 else 1):
            yield Q(i, 9), Q(j, 9)
    for b in (Q(1, 10**8), Q(1, 10**17)):
        yield b, b/2 if n == 3 else Q(0)
        yield 1-b, 1-2*b if n == 3 else Q(0)
        if n == 3:
            yield 1-b, b
            yield 1-b, 1-b
            yield Q(1), 1-b


def tight(x):
    assert x.contains(0) and abs(x) < arb("1e-78"), x


def check(n, t):
    data = spectral_data(n, t)
    values = directions = zeros = 0
    for x, y in points(n):
        # x=a/pi, y=3b/pi. Differentiate with respect to a,b in radians.
        assert 0 <= y <= x <= 1
        if n == 2:
            turns = [x/2, -x/2]
            unit = [(1, -1)]
        else:
            turns = [(x+y/3)/2, -y/3, (y/3-x)/2]
            unit = [(1, 0, -1), (1, -2, 1)]
        assert sum(turns) == 0
        lift = lift_data(turns, arb.pi()**2/t)
        lv = lift((0,)*n)[0]
        assert lv > 0, (n, t, x, y, lv)
        values += 1
        gradient = []
        for v in unit:
            sv, ds = spectral(turns, v, data)
            assert sv > 0
            tight(lv-sv)
            gradient.append(ds)
        if x == 0 or (x == 1 and y in (0, 1)):
            for d in gradient:
                tight(d)
                zeros += 1
            continue
        if n == 3 and x == y:
            # At the repeated pair the tangential derivative is 3p+q.
            # The normal derivative p-q vanishes.
            p, q = gradient
            tight(p-q)
            along = [((4, -2, -2), 3*p+q)]
            zeros += 1
        elif n == 3 and x == 1:
            tight(gradient[0])
            along = [(unit[1], gradient[1])]
            zeros += 1
        elif n == 3 and y == 0:
            tight(gradient[1])
            along = [(unit[0], gradient[0])]
            zeros += 1
        else:
            along = zip(unit, gradient, strict=True)
        for v, ds in along:
            dl = lift(v)[1]
            assert dl < 0 and ds < 0, (n, t, x, y, v, dl, ds)
            tight(ds-dl)
            directions += 1
    print(f"n={n} t={t.str(7)} L={data[0]} values={values} "
          f"negative derivatives={directions} symmetry checks={zeros}", flush=True)
    return values, directions, zeros


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 768
    totals = [0, 0, 0]
    for n in (2, 3):
        for num, den in ((1, 16), (1, 5), (92, 125), (1, 1), (3, 2), (4, 1), (16, 1)):
            out = check(n, arb(num)/den)
            totals = [a+b for a, b in zip(totals, out, strict=True)]
    assert totals == [553, 756, 252]
    print(*totals, "values, negative derivatives and symmetry checks")
    print("All residuals contain zero and have magnitude below 1e-78.")


if __name__ == "__main__":
    main()
