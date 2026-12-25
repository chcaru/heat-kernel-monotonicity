"""Certify the coordinates in the SU(4) plot in su-motion.tex.

At each time bracket both locations to less than 1e-6 using the
lift sum with its Cauchy tail. All quoted digits are checked.
"""

from flint import arb, ctx
from check_su_motion import rec_coef, norm_data, base_data, jets, shell_tail


def figure():
    n, j, k = 4, 1, 18
    data = norm_data(n, j, rec_coef(n, k), k)
    b, c, _ = data
    table = base_data(n, j, data, k)
    for h in [*range(8, 25), *range(26, 41, 2), *range(44, 73, 4)]:
        T = arb(h) / 2
        er = shell_tail(n, b, c, k, n / T, 1)
        rad = arb(0, er.upper())

        def bracket(q):
            def value(r):
                D = arb(r) / 10_000_000
                # The slope and its Euler derivative have positive
                # denominators W and W^2, respectively.
                W, U, _, V, Z, *_ = [x + rad for x in next(jets(n, T, table, [D]))]
                assert W > 0
                if q:
                    return Z * W - V * U
                return V - 3 * arb.pi() * D.cos_pi() / D.sin_pi() * W

            lo = 3333334
            hi = 5000000
            assert value(lo) < 0 and value(hi) > 0
            while hi - lo > 1:
                mid = (lo + hi) // 2
                v = value(mid)
                if v < 0:
                    lo = mid
                else:
                    assert v > 0
                    hi = mid
            return (lo + 5) // 10

        print(h, bracket(0), bracket(1), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    ctx.prec = 270
    figure()
