r"""Exploratory SU(N) heat-kernel calculations.

This script samples points and uses truncated series. A negative sample
maximum cannot establish monotonicity. At repeated angles the routine
evaluates a perturbed point, which can change the sign. The paper estimates
the derivative on the edge analytically. See check_bounds.py for checks.

------------------------------------------------------------------------------
THE REFORMULATION THIS SCRIPT RESTS ON
------------------------------------------------------------------------------
Let T = {diag(e^{i t_1},...,e^{i t_N}) : sum t = 0} be the maximal torus of SU(N)
and identify the Cartan subalgebra with V = {x in R^N : sum x = 0}, so that
exp(i x) is the torus element with angles x.  The kernel of exp on V is the
coroot lattice 2*pi*Q, Q = {n in Z^N : sum n = 0}, and G is bi-invariantly
Riemannian with |x| the Frobenius/trace norm.

    t |-> exp(i t x),  t in [0,1]

is a *minimal* geodesic from the identity to exp(i x) iff x is a shortest vector
in its affine-Weyl orbit, i.e. iff

    M := { x in V : |x| <= |w x - 2*pi*n|  for all w in S_N, n in Q }.

For fixed (w, n) the condition |x|^2 <= |w x - 2 pi n|^2 simplifies (using
|w x| = |x|) to the *linear* condition <w x, n> <= pi |n|^2.  Hence

    M is an intersection of closed half-spaces each containing 0,

so M is convex and star-shaped about 0: x in M implies t x in M for t in [0,1].
Therefore

    K_s decreases along every minimal geodesic from 1
      <=>  d/dt K_s(exp(i t x)) <= 0 for every x in M and every t in (0,1]
      <=>  <grad K_s(exp(i . )), x> <= 0 for every x in M,           (RAD)

because {t x : x in M, t in (0,1]} = M.  So the whole question is the sign
of a single scalar field on a convex polytope -- no t-grid, and (crucially) the
trivial representation drops out of the derivative, which removes the
catastrophic "K_s -> 1" cancellation that plagues a direct evaluation of K_s.

------------------------------------------------------------------------------
EVALUATION
------------------------------------------------------------------------------
Weyl character formula, with l = lambda + rho (strictly decreasing nonneg
integers, l_N = 0) and rho = (N-1, N-2, ..., 0):

    chi_l(x) = A_l(x) / A_rho(x),   A_l(x) = sum_w sgn(w) exp(i <w l, x>).

Scaling x -> t x scales every phase by t, so

    d/dt A_l(t x)|_{t=1} = sum_w sgn(w) * i<w l, x> * exp(i <w l, x>)

and the radial derivative of chi is (A_l' - chi_l A_rho') / A_rho.  Then

    K_s = sum_l d_l e^{-s C_l} chi_l,   R_s := radial derivative of K_s.

We use the trace-form Casimir C = <l,l> - <rho,rho> with <x,y> = sum x y -
(sum x)(sum y)/N.  This is exactly twice the "physics" normalisation (C_fund =
8/3 at N = 3 rather than 4/3); since it only rescales s, no statement below is
affected.  Everything is multiplied through by e^{+s C_min} so that the answer
is O(1) at large s instead of underflowing.

------------------------------------------------------------------------------
RUNNING THE EXPLORATION
------------------------------------------------------------------------------
python verify/monotone.py --quick   # focused checks, including t=0.2
python verify/monotone.py           # also run the longer GPU/CPU searches

The numerical R values include exp(s*C_min). The search objective further
divides them by |x|^2. Compare the signs, not the magnitudes, with unscaled
values. The earlier bisection was invalid and has been removed.
"""

from __future__ import annotations

import argparse
import itertools
import math
import sys
import time

import torch

# ----------------------------------------------------------------------------
# setup
# ----------------------------------------------------------------------------

DEV = torch.device("cuda" if torch.cuda.is_available() else "cpu")
RD = torch.float64
CD = torch.complex128

FAIL: list[str] = []


def check(cond: bool, msg: str) -> None:
    print(("   [ok]   " if cond else "   [FAIL] ") + msg)
    if not cond:
        FAIL.append(msg)


# ----------------------------------------------------------------------------
# representation theory of SU(N)
# ----------------------------------------------------------------------------


def perms_with_sign(n: int):
    out = []
    for p in itertools.permutations(range(n)):
        s = 1
        seen = [False] * n
        for i in range(n):
            if seen[i]:
                continue
            ln = 0
            j = i
            while not seen[j]:
                seen[j] = True
                j = p[j]
                ln += 1
            if ln % 2 == 0:
                s = -s
        out.append((p, s))
    return out


def inner(a, b, N):
    return sum(x * y for x, y in zip(a, b)) - sum(a) * sum(b) / N


def _irrep_data(N: int, cmax: float, lmax: int):
    """Exact integer enumeration of the irreps with C(lambda) <= cmax.

    Returns (ls, cnums, dims) as *Python integers*, where the Casimir is the
    exact rational  C = cnum / N.

    Doing this in floating point is a genuine correctness bug, not a nicety.
    C = sum l^2 - (sum l)^2 / N is exactly representable in binary only when
    N is a power of two -- so for N = 2 a float64 table is exact and for
    N = 3, 5, 6, ... it carries a relative error ~1e-16.  The character sum
    Sum_r d_r e^{-s C_r} chi_r has terms of size ~1e5 and a total of size
    e^{-|x|^2/4s} (~1e-27 at s = 0.1), so a 1e-16 relative error in the
    weights puts a *floor* of ~1e-11 under the answer.  That floor is
    invisible to any increase in mpmath's working precision -- the damage is
    already baked into the table -- and it manifests as a negative "heat
    kernel", which is impossible.  Hence exact integers here.
    """
    rho = tuple(range(N - 1, -1, -1))
    srho = sum(rho)
    rho_num = N * sum(r * r for r in rho) - srho * srho  # N * <rho,rho>
    denom = 1
    for j in range(N):
        for k in range(j + 1, N):
            denom *= rho[j] - rho[k]
    lim = cmax * N
    ls, cs, ds = [], [], []
    # l_N = 0 < l_{N-1} < ... < l_1, all integers
    for combo in itertools.combinations(range(1, lmax + 1), N - 1):
        l = tuple(sorted(combo, reverse=True)) + (0,)
        sl = sum(l)
        cnum = N * sum(v * v for v in l) - sl * sl - rho_num  # = N * C, exact
        if cnum > lim:
            continue
        num = 1
        for j in range(N):
            for k in range(j + 1, N):
                num *= l[j] - l[k]
        d, rem = divmod(num, denom)
        assert rem == 0, "Weyl dimension formula must divide exactly"
        ls.append(l)
        cs.append(cnum)
        ds.append(d)
    order = sorted(range(len(cs)), key=lambda i: cs[i])
    return ([ls[i] for i in order], [cs[i] for i in order], [ds[i] for i in order])


def irreps(N: int, cmax: float, lmax: int = 200):
    """All l = lambda + rho with C(lambda) <= cmax.  Returns (l, C, dim)."""
    ls, cs, ds = _irrep_data(N, cmax, lmax)
    return (
        torch.tensor(ls, dtype=RD, device=DEV),
        torch.tensor([c / N for c in cs], dtype=RD, device=DEV),
        torch.tensor([float(v) for v in ds], dtype=RD, device=DEV),
    )


def _lmax_for(N: int, cmax: float) -> int:
    """An l_1 bound capturing every irrep with C <= cmax.

    Minimising |l - (sum l / N) 1|^2 subject to l_1 = L and l_N = 0 is a
    least-norm problem with the single constraint <l_perp, e_1 - e_N> = L,
    whose value is L^2 / |e_1 - e_N|^2 = L^2 / 2, independent of N.  So
    C >= L^2/2 - <rho,rho> and L <= sqrt(2 (cmax + <rho,rho>)).
    """
    rho2 = N * (N * N - 1) / 12.0  # <rho,rho>
    return int(math.ceil(math.sqrt(2.0 * (cmax + rho2)))) + 2


def _cmax_for(N: int, s: float) -> float:
    """Heuristic cutoff for small s. The distance from the pole is at
    most pi sqrt(N), so the small Gaussian scale suggests a 1/s^2 term."""
    return max(30.0, 55.0 / s, math.pi**2 * N / (4.0 * s * s) + 60.0 / s)


class Kernel:
    """Heat kernel and its radial derivative on the Cartan of SU(N)."""

    def __init__(self, N: int, s: float, cmax: float | None = None):
        self.N = N
        self.s = s
        # The tail beyond cmax is ~e^{-s cmax}; see _cmax_for.
        self.cmax = cmax if cmax is not None else _cmax_for(N, s)
        lam, C, d = irreps(N, self.cmax, _lmax_for(N, self.cmax))
        self.lam_all, self.C_all, self.d_all = lam, C, d
        nz = C > 1e-9
        cmin = float(C[nz].min()) if int(nz.sum()) else 0.0
        self.cmin = cmin
        # The trivial representation is DROPPED, not merely subtracted.  It
        # contributes exactly 0 to the radial derivative, but its rescaled
        # weight is e^{+s C_min} (~1e32 at s = 20), which would amplify its
        # roundoff into the dominant term.  Dropping it also makes value()
        # cancellation-free.
        self.l = lam[nz]
        self.C = C[nz]
        self.d = d[nz]
        self.R = int(self.l.shape[0])
        self.perms = perms_with_sign(N)
        self.coef = self.d * torch.exp(-s * (self.C - cmin))  # (R,)
        self.rho = torch.tensor(
            [list(range(N - 1, -1, -1))], dtype=RD, device=DEV
        )  # (1,N)
        self.rho1 = float(sum(range(N)))
        self._iu = torch.triu_indices(N, N, offset=1).tolist()

    def _A(self, l, x):
        """A_l(x) and its radial derivative.  l:(R,N)  x:(P,N) -> (R,P) each."""
        num = torch.zeros(l.shape[0], x.shape[0], dtype=CD, device=DEV)
        dnum = torch.zeros_like(num)
        for p, sg in self.perms:
            ph = l[:, list(p)] @ x.T  # (R,P) real
            e = torch.exp(1j * ph.to(CD))
            num = num + sg * e
            dnum = dnum + sg * (1j * ph.to(CD)) * e
        return num, dnum

    def _den_G(self, x):
        """Weyl denominator A_rho(x) and its logarithmic radial derivative
        G = (d/du) log A_rho(u x) at u = 1, both in closed form.

        A_rho(x) = prod_{j<k} (z_j - z_k) with z_j = e^{i x_j}  (Vandermonde),
        and each factor is written as e^{i(x_j+x_k)/2} * 2i sin((x_j-x_k)/2)
        so that no cancellation occurs when x_j -> x_k.  Differentiating,

            G = sum_{j<k} [ (d/2) cot(d/2) + i (x_j + x_k)/2 ],  d = x_j - x_k,

        which is finite and cancellation-free at d -> 0 (the summand -> 1).
        """
        a, b = self._iu
        d = x[:, a] - x[:, b]
        sm = x[:, a] + x[:, b]
        h = d / 2
        fac = torch.exp(1j * sm.to(CD) / 2) * (2j * torch.sin(h.to(CD)))
        den = fac.prod(1)
        tn = torch.tan(h)
        ratio = torch.where(h.abs() < 1e-12, torch.ones_like(h), h / tn)
        G = ratio.to(CD).sum(1) + 1j * (sm.to(CD) / 2).sum(1)
        return den, G

    def radial(self, x):
        """Radial derivative of e^{s C_min} K_s at the points x:(P,N).

        Returns (value, |A_rho|, roundoff estimate).  The Weyl denominator
        vanishes on the Weyl walls x_j = x_k AND on the far face of the
        alcove x_1 - x_N = 2 pi; the estimate is essential, and candidates
        that fail it must be adjudicated in higher precision (mp_radial).
        """
        x = x - x.mean(1, keepdim=True)  # enforce sum(x) = 0; see _mp_eval
        den, G = self._den_G(x)  # (P,), (P,)
        num, dnum = self._A(self.l, x)  # (R,P)
        chi = num / den[None, :]
        dchi = dnum / den[None, :] - chi * G[None, :]
        out = (self.coef[:, None] * dchi).sum(0)
        # Error model.  A_l is a sum of N! unit-modulus terms, so it carries
        # absolute error ~ N! eps.  chi therefore has error N! eps / |A_rho|,
        # and chi*G has error N! eps |G| / |A_rho|: near a wall |G| ~ 1/|A_rho|,
        # giving the 1/|A_rho|^2 growth that dominates everything.
        nfac = float(math.factorial(self.N))
        xm = x.abs().max(1).values[None, :]
        ph = self.l.abs().sum(1)[:, None] * xm  # (R,P)
        dn = den.abs()[None, :]
        gm = G.abs()[None, :]
        amp = (self.coef[:, None] * ((1.0 + ph) + (1.0 + self.d[:, None]) * gm)).sum(0)
        noise = 2.3e-16 * nfac * amp / dn[0]
        return out.real, den.abs(), noise

    def value(self, x):
        """e^{s C_min} (K_s - 1) at x.  Cancellation-free: the trivial
        representation is absent from self.l by construction."""
        x = x - x.mean(1, keepdim=True)
        den, _ = self._den_G(x)
        num, _ = self._A(self.l, x)
        chi = (num / den[None, :]).real
        return (self.coef[:, None] * chi).sum(0)


# ----------------------------------------------------------------------------
# the polytope M of minimal-geodesic endpoints
# ----------------------------------------------------------------------------


def minimal_margin(x, N):
    """Slack in the sharp spread bound, scaled to the shortest root gap."""
    if x.shape[1] != N:
        raise ValueError("unexpected number of angles")
    return 4 * math.pi * (2 * math.pi - (x.amax(1) - x.amin(1)))


def alcove_vertices(N: int):
    """0 and v_k = 2 pi (e_1+...+e_k - (k/N) 1), k = 1..N-1."""
    vs = []
    for k in range(1, N):
        v = [1.0] * k + [0.0] * (N - k)
        v = [2 * math.pi * (a - k / N) for a in v]
        vs.append(v)
    return torch.tensor(vs, dtype=RD, device=DEV)  # (N-1, N)


def sample_alcove(N: int, P: int, gen, conc: float = 1.0):
    """Sampling of the closed fundamental alcove, in barycentric coordinates
    over the vertices (0, v_1, ..., v_{N-1}).

    conc = 1 gives the uniform (Dirichlet(1,...,1)) distribution.  conc < 1
    pushes mass toward the faces of the simplex -- which matters, because the
    violations of monotonicity live near the walls, not in the interior.

    NOTE: the obvious "g = -log(U) * conc" is a no-op, because the subsequent
    normalisation g / sum(g) is scale-invariant.  The concentration has to be
    applied to the *normalised* coordinates, as it is here.
    """
    V = alcove_vertices(N)
    g = -torch.rand(P, N, generator=gen, dtype=RD, device=DEV).log()
    c = g / g.sum(1, keepdim=True)  # Dirichlet(1,...,1) on N vertices
    if conc != 1.0:
        c = c.pow(1.0 / conc)  # conc < 1: small coordinates get smaller
        c = c / c.sum(1, keepdim=True)
    return c[:, 1:] @ V


def ascend(N: int, s: float, ker: Kernel, starts: int, steps: int, gen,
           seed_u=None, pessimistic: bool = True):
    """Parallel Adam ascent over the interior of the alcove, parameterised so
    the constraint can never be violated.

    With pessimistic=True the objective is (r - noise)/|x|^2, which both finds
    genuine maxima and repels the iterates from the Weyl walls, where r itself
    is meaningless.  That repulsion is a liability as well as an asset -- the
    known SU(4) violations sit ON a wall -- so the plain objective r/|x|^2 is
    run as well and its candidates are adjudicated in mpmath like any other.
    """
    if seed_u is None:
        u = torch.randn(starts, N - 1, generator=gen, dtype=RD, device=DEV) * 1.5
    else:
        u = seed_u.clone()
    u.requires_grad_(True)
    V = alcove_vertices(N)
    opt = torch.optim.Adam([u], lr=0.06)
    best_val = torch.full((starts,), -float("inf"), dtype=RD, device=DEV)
    best_x = torch.zeros(starts, N, dtype=RD, device=DEV)
    for _ in range(steps):
        opt.zero_grad(set_to_none=True)
        e = torch.exp(u)
        c = e / (1.0 + e.sum(1, keepdim=True))  # interior of the simplex
        x = c @ V
        r, _, ns = ker.radial(x)
        obj = ((r - ns) if pessimistic else r) / (x * x).sum(1).clamp_min(1e-300)
        (-obj.sum()).backward()
        opt.step()
        with torch.no_grad():
            upd = obj > best_val
            best_val = torch.where(upd, obj.detach(), best_val)
            best_x[upd] = x.detach()[upd]
    return best_val, best_x


# ----------------------------------------------------------------------------
# arbitrary-precision arbiter
# ----------------------------------------------------------------------------


def _mp_tables(N, s, cmax):
    """Exact tables for the arbiter: integer l, integer N*C, integer dim."""
    ls, cs, ds = _irrep_data(N, cmax, _lmax_for(N, cmax))
    keep = [i for i in range(len(cs)) if cs[i] > 0]  # drop the trivial rep
    lam = [ls[i] for i in keep]
    cnum = [cs[i] for i in keep]
    dim = [ds[i] for i in keep]
    return lam, cnum, dim, min(cnum)


def _margin_scale(xv, N):
    """Largest t <= 1 with t*x in M, by the spread criterion."""
    if len(xv) != N:
        raise ValueError("unexpected number of angles")
    return 2 * math.pi / max(2 * math.pi, max(xv) - min(xv))


def _split_degenerate(xv, N, tol=1e-9, eps=1e-6):
    """Nudge coincident coordinates apart, then put the point back inside M.

    The Weyl quotient is 0/0 at equal coordinates. Moving the input makes
    the quotient evaluable but does not compute a confluent limit. This
    matters near exact zeros, including the central elements in SU(3).
    """
    x = [float(v) for v in xv]
    n = len(x)
    idx = sorted(range(n), key=lambda i: x[i])
    changed = False
    for a in range(1, n):
        i, p = idx[a], idx[a - 1]
        if x[i] - x[p] < tol:
            x[i] = x[p] + eps
            changed = True
    # Keep the evaluated log inside the cut even after decimal conversion.
    if not changed and max(x) - min(x) < 2 * math.pi - 1e-12:
        return x
    m = sum(x) / n
    x = [v - m for v in x]
    t = _margin_scale(x, N)
    if max(x) - min(x) >= 2 * math.pi - 1e-12:
        x = [v * t * (1 - 1e-12) for v in x]
    return x


def mp_radial_many(pts, N: int, s: float, cmax: float | None = None, rtol=1e-6):
    """Radial derivative of e^{s C_min} K_s at each point, in mpmath.

    Three separate sources of error have to be paid for:

      (1) the Weyl denominator.  A_rho vanishes on the walls x_j = x_k and on
          the far face x_1 - x_N = 2 pi, and it is divided out twice, costing
          ~2 log10(1/|A_rho|) digits;

      (2) the character sum itself.  At small s the individual terms are
          O(d^2 |l| |x|) while the total is O(e^{-|x|^2/4s}); at s = 0.1 and
          |x| = 5 that is a cancellation of THIRTY-ONE orders of magnitude.
          Ignoring this is what makes a naive float64 evaluation report
          spurious positive values;

      (3) the Casimir table.  C = sum l^2 - (sum l)^2 / N is exact in binary
          only for N a power of two, so a float64 table silently puts a floor
          of ~1e-16 * (largest term) under the answer -- which no amount of
          working precision can lift.  See _irrep_data.

    Agreement at two working precisions checks numerical stability only.
    The truncation and any perturbation of the input remain sources of error.
    """
    import mpmath as mp

    if cmax is None:
        cmax = _cmax_for(N, s)
    lam, cnum, dim, cmin_num = _mp_tables(N, s, cmax)
    P = perms_with_sign(N)
    ph_scale = max(1.0, float(max(sum(abs(v) for v in l) for l in lam)))
    out = []
    for xv0 in pts:
        xv = _split_degenerate(xv0, N)
        xmax = max(abs(float(v)) for v in xv)
        with mp.workdps(30):
            xs = [mp.mpf(repr(float(v))) for v in xv]
            ad = mp.mpf(1)
            for j in range(N):
                for k in range(j + 1, N):
                    ad *= abs(2 * mp.sin((xs[j] - xs[k]) / 2))
            wall = 2 * max(0, int(-mp.log10(ad + mp.mpf("1e-300"))))
        # largest single term in the character sum, i.e. the cancellation scale
        big = max(
            dim[r] * dim[r] * (1.0 + ph_scale * xmax)
            * math.exp(-s * (cnum[r] - cmin_num) / N)
            for r in range(len(cnum))
        )
        base = 30 + wall + max(0, int(math.log10(big) + 1))
        prev = None
        for dps in (base, base + 40, base + 120, base + 300):
            v, kv = _mp_eval(xv, N, s, lam, cnum, dim, cmin_num, P, min(dps, 900))
            ok = kv > 0.0 and math.isfinite(kv) and math.isfinite(v)
            if (prev is not None and ok
                    and (abs(v - prev) <= rtol * max(abs(v), abs(prev))
                         or (v == 0.0 and prev == 0.0))):
                break
            prev = v
        else:
            raise RuntimeError(f"no precision agreement at N={N} s={s} x={xv}")
        out.append((v, float(ad), dps))
    return out


def _mp_eval(xv, N, s, lam, cnum, dim, cmin_num, P, dps):
    """Returns (radial derivative of e^{s C_min} K_s,  K_s itself)."""
    import mpmath as mp

    with mp.workdps(dps):
        xs = [mp.mpf(repr(float(t))) for t in xv]
        # Enforce the Cartan constraint sum(x) = 0 at working precision.
        # This is NOT cosmetic.  Shifting x by c*(1,...,1) multiplies chi_l by
        # e^{i c (sum l - sum rho)} = e^{i c |lambda|}, and |lambda| runs up to
        # ~10^2 for the irreps needed at small s.  A float64 point typically
        # has sum(x) ~ 1e-16 -- and note that the float64 sum can *round to
        # exactly zero* while the exact sum of the doubles does not -- so every
        # character acquires a spurious phase ~1e-14.  Against thirty orders of
        # cancellation that dominates the answer and even flips its sign: at
        # s = 0.1 near the alcove vertex it turns K_s = +2.2e-21 into
        # -3.8e-18.  Like the float64 Casimir table, this is an error in the
        # *input*, so no amount of working precision can remove it.
        mu = sum(xs) / N
        xs = [v - mu for v in xs]
        den = mp.mpc(1)
        G = mp.mpc(0)
        for j in range(N):
            for k in range(j + 1, N):
                dd = xs[j] - xs[k]
                sm = xs[j] + xs[k]
                den *= mp.exp(mp.mpc(0, sm / 2)) * mp.mpc(0, 2) * mp.sin(dd / 2)
                h = dd / 2
                G += mp.mpf(1) if abs(h) < mp.mpf(10) ** (-dps + 5) else h / mp.tan(h)
                G += mp.mpc(0, sm / 2)
        sv = mp.mpf(repr(s))
        nn = mp.mpf(N)
        tot = mp.mpf(0)
        val = mp.mpf(0)
        for r in range(len(cnum)):
            w = mp.mpf(dim[r]) * mp.exp(-sv * mp.mpf(cnum[r] - cmin_num) / nn)
            if w < mp.mpf(10) ** (-dps + 5):
                continue
            num = mp.mpc(0)
            dnum = mp.mpc(0)
            for p, sg in P:
                ph = sum(lam[r][p[j]] * xs[j] for j in range(N))
                e = mp.exp(mp.mpc(0, ph))
                num += sg * e
                dnum += sg * mp.mpc(0, ph) * e
            tot += w * (dnum / den - (num / den) * G).real
            val += w * (num / den).real
        # Reconstruct K_s as a consistency check.
        ks = 1 + val * mp.exp(-sv * mp.mpf(cmin_num) / nn)
        return float(tot), float(ks)


def mp_radial(xv, N: int, s: float, cmax: float | None = None):
    v, ad, _ = mp_radial_many([xv], N, s, cmax)[0]
    return v, ad


# ----------------------------------------------------------------------------
# parts
# ----------------------------------------------------------------------------


def weyl_denom_abs(x):
    """|A_rho(x)| = prod_{j<k} |2 sin((x_j - x_k)/2)| -- vanishes on Weyl walls."""
    d = x[:, :, None] - x[:, None, :]
    iu = torch.triu_indices(x.shape[1], x.shape[1], offset=1)
    return (2 * torch.sin(d[:, iu[0], iu[1]] / 2)).abs().prod(1)


def part_setup():
    print("\n" + "=" * 78)
    print("(0) validation of the character / heat-kernel machinery")
    print("=" * 78)
    gen = torch.Generator(device=DEV).manual_seed(7)
    for N in (2, 3, 4, 5):
        ker = Kernel(N, 1.0, cmax=40.0)
        # (i) every Weyl dimension must be a positive integer
        d = ker.d
        interr = float((d - d.round()).abs().max())
        check(
            interr < 1e-9 and float(d.min()) > 0,
            f"N={N}: all {ker.R} Weyl dimensions are positive integers (max defect {interr:.1e})",
        )
        # (ii) known low-lying dimensions, ordered by Casimir (trivial excluded)
        want = {2: [2, 3, 4, 5], 3: [3, 3, 8, 6, 6], 4: [4, 4, 6, 15, 10],
                5: [5, 5, 10, 10, 24]}[N]
        got = sorted(int(round(v)) for v in d[: len(want)].tolist())
        check(got == sorted(want), f"N={N}: lowest dimensions {got} == {sorted(want)}")

        x = sample_alcove(N, 512, gen)
        x = x[minimal_margin(x, N) > 0]
        x = x[weyl_denom_abs(x) > 0.05][:96]  # stay off the Weyl walls
        ker2 = Kernel(N, 0.8)
        # (iii) heat kernel must be strictly positive
        v = ker2.value(x) * math.exp(-0.8 * ker2.cmin) + 1.0
        check(float(v.min()) > 0, f"N={N}: K_s > 0 on all {x.shape[0]} sampled points")
        # (iv) analytic radial derivative == centred finite difference of the value
        h = 1e-5
        r, den, noise = ker2.radial(x)
        fd = (ker2.value(x * (1 + h)) - ker2.value(x * (1 - h))) / (2 * h)
        rel = float(((r - fd).abs() / (1e-9 + fd.abs())).max())
        check(rel < 1e-5, f"N={N}: analytic radial derivative == finite difference (max rel {rel:.2e})")
        # (v) large-s limit: only the minimal-Casimir reps (fund + antifund)
        #     survive, giving  R_s -> -2 N sum_j x_j sin x_j  (-N at N = 2,
        #     where the fundamental is self-conjugate)
        big = Kernel(N, 60.0, cmax=40.0)
        rb, _, _ = big.radial(x)
        lim = -(2 if N > 2 else 1) * N * (x * torch.sin(x)).sum(1)
        rel = float(((rb - lim).abs() / (1e-9 + lim.abs())).max())
        check(rel < 1e-6, f"N={N}: leading term agrees with the character sum (max rel {rel:.2e})")
        # (vi) the trivial representation is invisible to the radial derivative
        k0 = Kernel(N, 1.0, cmax=0.5)
        r0, _, _ = k0.radial(x)
        check(float(r0.abs().max()) < 1e-9, f"N={N}: trivial rep contributes 0 to R_s")

    # (vii) regression guards for the two INPUT-precision bugs.  Both produce
    #       answers that are stable under any increase of the working
    #       precision, so neither is detectable by convergence testing.
    check(
        all(v == int(v) and v > 0 for v in _irrep_data(4, 200.0, _lmax_for(4, 200.0))[2]),
        "Weyl dimensions are exact integers (not a float64 division)",
    )
    lam, cnum, dim, c0 = _mp_tables(3, 0.1, 300.0)
    check(
        all(isinstance(c, int) for c in cnum),
        "Casimir table is exact integers N*C (float64 C is inexact for N != 2^k)",
    )
    # a point whose float64 coordinate sum is exactly 0.0 but whose *exact*
    # sum is not: the arbiter must be insensitive to the residual
    xb = [2.0778725325429237, 2.077873532542924, -4.1557460650858475]
    ra = mp_radial_many([xb], 3, 0.1)[0][0]
    shift = 1e-15
    rb = mp_radial_many([[v + shift for v in xb]], 3, 0.1)[0][0]
    rel = abs(ra - rb) / max(1e-300, abs(ra))
    check(
        rel < 1e-6,
        f"arbiter is invariant under a constant shift of x (rel {rel:.2e}) -- "
        "the Cartan constraint sum(x) = 0 is enforced at working precision",
    )
    check(ra < 0, f"negative sampled derivative (scaled R = {ra:.3e})")


def part_su4_witness():
    print("\n" + "=" * 78)
    print("(A) SU(4) test points evaluated via the character sum")
    print("=" * 78)
    print("   An earlier numerical test point (4.37, -0.56, -1.905, -1.905) lies ON a Weyl")
    print("   wall (x_3 = x_4), where A_rho = 0 and chi = 0/0.  We split the pair")
    print("   by +-delta and check the answer is stable as delta -> 0.")
    base = [4.37, -0.56, -1.905, -1.905]
    rows = []
    for delta in (3e-3, 1e-3, 3e-4, 1e-4):
        v = [base[0], base[1], base[2] + delta, base[3] - delta]
        x = torch.tensor([v], dtype=RD, device=DEV)
        x = x - x.mean()
        marg = float(minimal_margin(x, 4)[0])
        f = float((x[0] * torch.sin(x[0])).sum())
        ker = Kernel(4, 20.0)
        r, den, noise = ker.radial(x)
        exact = mp_radial_many([x[0].tolist()], 4, 20.0, ker.cmax)[0][0]
        rows.append((delta, marg, f, exact, float(den[0]), float(noise[0])))
    print(f"\n   {'delta':>8} {'min margin':>12} {'sum x sin x':>14} {'R_s (s=20)':>13} "
          f"{'|A_rho|':>10} {'f64 noise':>10}")
    for d_, m_, f_, r_, dn_, ns_ in rows:
        print(f"   {d_:8.0e} {m_:+12.6f} {f_:+14.8f} {r_:+13.6f} {dn_:10.2e} {ns_:10.2e}")
    check(all(m > 0 for _, m, _, _, _, _ in rows), "witness lies in M (geodesic strictly minimal)")
    check(all(f < 0 for _, _, f, _, _, _ in rows), "sum x_j sin x_j < 0 -- the (B-inf) violation")
    check(
        all(r > 0 for _, _, _, r, _, _ in rows),
        "positive mpmath estimates at these perturbed points",
    )
    lim = -8 * rows[-1][2]
    check(
        abs(rows[-1][3] - lim) < 1e-3 * abs(lim),
        f"and matches the analytic large-s limit -2N*sum(x sin x) = {lim:+.6f}",
    )
    # scale dependence of the same (off-wall) witness
    v = [base[0], base[1], base[2] + 1e-3, base[3] - 1e-3]
    x = torch.tensor([v], dtype=RD, device=DEV)
    x = x - x.mean()
    print(f"\n   {'s':>7} {'R_s (f64)':>16} {'R_s (mpmath)':>16} {'noise':>10}   sign")
    vals = {}
    for s in (0.25, 0.5, 1.0, 1.5, 2.0, 4.0, 8.0, 20.0, 40.0):
        ker = Kernel(4, s)
        r, den, noise = ker.radial(x)
        exact, _, dps = mp_radial_many([x[0].tolist()], 4, s, ker.cmax)[0]
        vals[s] = exact
        print(f"   {s:7.2f} {float(r[0]):16.8f} {exact:16.8f} {float(noise[0]):10.2e}   "
              f"{'RISES' if exact > 0 else 'falls'}")
    check(
        all(vals[s] > 0 for s in (2.0, 4.0, 8.0, 20.0, 40.0)),
        "the increase is present at every s >= 2 tested",
    )
    check(
        vals[0.25] < 0 and vals[1.0] < 0,
        "the older test point has negative derivative at 0.25 and 1.0",
    )


def near_edge_point(N):
    """Regular interior point near u0 on the edge of Lemma 4.2 (N = 4..6)."""
    m = N - 1
    a = 2 * math.pi * (1/m - 0.0007)
    eps = 1e-6
    group = [a + (m - 2 - 2*j) * eps for j in range(m-1)]
    return group + [a - 2*math.pi + m*eps, 2*math.pi - m*a - m*eps]


def part_short_time():
    print("\n(A2) SU(4) strictly interior point near the edge")
    x = near_edge_point(4)
    check(abs(sum(x)) < 1e-13 and max(x)-min(x) < 2*math.pi,
          f"zero sum within rounding, interior slack {2*math.pi-max(x)+min(x):.2e}")
    for s in (0.2, 0.6, 0.725):
        v, _, dps = mp_radial_many([x], 4, s)[0]
        check(v > 0, f"s={s}: scaled R = {v:.10e} at {dps} working digits")


def to_boundary(x, N):
    """Radially project nonzero rows to spread 2*pi. Leave zero rows zero."""
    if x.shape[1] != N:
        raise ValueError("unexpected number of angles")
    spread = x.amax(1) - x.amin(1)
    return x * torch.where(spread > 0, 2 * math.pi / spread, 1.0)[:, None]


def drop_tiny(x, tol=1e-8):
    """Remove rows with |x| ~ 0.  R_s and the large-s limit both vanish there,
    so R/|x|^2 is 0/0; the origin carries no information about monotonicity."""
    return x[(x * x).sum(1) > tol]


def wall_points(x):
    """Project onto the Weyl walls by averaging adjacent sorted coordinates.

    Averaging adjacent coordinates in sorted order cannot increase spread.
    """
    y, _ = torch.sort(x, dim=1, descending=True)
    out = []
    for a in range(x.shape[1] - 1):
        z = y.clone()
        mid = 0.5 * (z[:, a] + z[:, a + 1])
        z[:, a] = mid
        z[:, a + 1] = mid
        out.append(z)
    return torch.cat(out, 0)


def _rank_keys(r, ns, n2):
    """Sanitised ranking keys.  Points on a Weyl wall give A_rho = 0 and hence
    inf/nan in float64; torch.topk sorts nan as largest, so unsanitised keys
    fill the candidate list with garbage and crowd out real maxima."""
    q, nq = r / n2, ns / n2
    keys = []
    for k in (q, q + nq, q - nq):
        keys.append(torch.where(torch.isfinite(k), k, torch.full_like(k, -float("inf"))))
    return keys


def _f64_bound(r, ns, n2):
    """Roundoff diagnostic for a subset of samples. No rigorous bound."""
    q, nq = r / n2, ns / n2
    ok = torch.isfinite(q) & torch.isfinite(nq) & (nq < 1.0)
    return float((q + nq)[ok].max()) if bool(ok.any()) else float("inf")


def scan_max(N: int, ker: Kernel, X, starts: int, steps: int, gen, topk: int):
    """float64 sweep + gradient ascent to nominate candidates, then mpmath to
    decide.  Everything is normalised by |x|^2.

    The normalisation is not cosmetic.  R_s vanishes at the origin -- it is
    O(|x|^2) there, with a negative-definite Hessian -- so sup_M R_s = 0 is
    attained trivially at x = 0 and a gradient ascent on R_s alone simply
    collapses onto the origin, reporting maxima like -1e-77 while never
    visiting the region where a violation could occur.  R_s/|x|^2 tends to a
    strictly negative constant at the origin, has the same sign as R_s
    everywhere, and so tests exactly the same statement without the
    degeneracy.

    Three rankings trade off estimated noise and signal. They can miss
    even genuine positive values. The near-edge test point is added explicitly.
    """
    def norm(x):
        return (x * x).sum(1).clamp_min(1e-300)

    cx = []
    for i in range(0, X.shape[0], 20000):
        xc = X[i : i + 20000]
        r, dn, ns = ker.radial(xc)
        for key in _rank_keys(r, ns, norm(xc)):
            k = min(topk, key.shape[0])
            cx.append(xc[torch.topk(key, k).indices])
    # ascent under both objectives: the pessimistic one finds well-conditioned
    # interior maxima, the plain one is allowed to walk onto the walls
    for pess in (True, False):
        bv, bxa = ascend(N, ker.s, ker, starts, steps, gen, pessimistic=pess)
        ok = minimal_margin(bxa, N) > -1e-9
        if bool(ok.any()):
            b = bxa[ok]
            cx.append(b[torch.topk(bv[ok], min(topk, int(ok.sum()))).indices])
    xs = torch.cat(cx)
    xs = torch.cat([xs, to_boundary(xs, N), wall_points(xs),
                    to_boundary(wall_points(xs), N)])
    xs = drop_tiny(xs[minimal_margin(xs, N) > -1e-9])
    # re-rank the pooled candidates and keep a manageable number of each kind
    r, dn, ns = ker.radial(xs)
    keys = _rank_keys(r, ns, norm(xs))
    ub = _f64_bound(r, ns, norm(xs))
    keep = torch.cat([torch.topk(k, min(topk, k.shape[0])).indices
                      for k in keys]).unique()
    candidates = xs[keep].tolist()
    if 4 <= N <= 6:
        candidates.append(near_edge_point(N))
    # Report the actual perturbed points used in the evaluation.
    candidates = [_split_degenerate(x, N) for x in candidates]
    xs = torch.tensor(candidates, dtype=RD, device=DEV)
    n2 = norm(xs)
    res = mp_radial_many(candidates, N, ker.s, ker.cmax)
    qq = [res[i][0] / float(n2[i]) for i in range(len(res))]
    j = max(range(len(qq)), key=lambda i: qq[i])
    return qq[j], xs[j], max(t[2] for t in res), ub


def part_largetime():
    """Sample the leading coefficient in the large-time expansion.

    A zero coefficient alone gives no sign information at finite times.
    """
    print("\n" + "=" * 78)
    print("(E) the large-time limit is elementary: sign of S(x) = sum x_j sin x_j")
    print("=" * 78)
    okall = True

    def S(x):
        return sum(t * math.sin(t) for t in x)

    print("   closed forms on the principal edge (verified against the raw sum):")
    e = 0.0
    for a in (2.0, 2.3, 2.7, 3.0, 3.4, 3.9):
        x3 = [a, 2 * math.pi - 2 * a, a - 2 * math.pi]
        f3 = 2 * (a - math.pi) * math.sin(a) * (1 + 2 * math.cos(a))
        x4 = [a, a, 2 * math.pi - 3 * a, a - 2 * math.pi]
        f4 = 2 * (3 * a - 2 * math.pi) * math.sin(2 * a) * math.cos(a)
        e = max(e, abs(S(x3) - f3), abs(S(x4) - f4))
    print(f"      max |S - closed form| over 6 values of a = {e:.2e}")
    ok = e < 1e-12
    okall &= ok
    print(f"      [{'OK' if ok else 'FAIL'}] N=3: 2(a-pi) sin(a)(1+2cos a);  "
          f"N=4: 2(3a-2pi) sin(2a) cos(a)")

    print("\n   N=3 edge, a in [2pi/3, 4pi/3]: the three factors and their product")
    print(f"      {'a':>9} {'a-pi':>9} {'sin a':>9} {'1+2cos a':>10} {'S':>13}")
    lo = float("inf")
    for k in range(41):
        a = 2 * math.pi / 3 + k * (2 * math.pi / 3) / 40
        v = 2 * (a - math.pi) * math.sin(a) * (1 + 2 * math.cos(a))
        lo = min(lo, v)
        if k % 8 == 0:
            print(f"      {a:9.5f} {a-math.pi:+9.4f} {math.sin(a):+9.4f} "
                  f"{1+2*math.cos(a):+10.4f} {v:+13.6e}")
    ok = lo > -1e-15
    okall &= ok
    print(f"      [{'OK' if ok else 'FAIL'}] min S over the edge = {lo:+.3e} >= 0")

    print("\n   largest sampled -c_N S(x)/|x|^2 (samples + radial boundary + Weyl walls)")
    print(f"      {'N':>3} {'#points':>10} {'max':>14} {'verdict':>10}   argmax")
    gen = torch.Generator(device=DEV).manual_seed(20260803)
    exp = {2: False, 3: False, 4: True, 5: True, 6: True}
    for N in range(2, 7):
        P = 60000 if N <= 4 else 15000
        X = torch.cat([sample_alcove(N, P, gen, c) for c in (1.0, 0.3)], 0)
        X = torch.cat([X, to_boundary(X, N), wall_points(X),
                       to_boundary(wall_points(X), N)])
        X = drop_tiny(X[minimal_margin(X, N) > -1e-12])
        c = -2 * N if N >= 3 else -N
        v = c * (X * torch.sin(X)).sum(1) / (X * X).sum(1)
        i = int(v.argmax())
        mx = float(v[i])
        bad = mx > 1e-6
        ok = bad == exp[N]
        okall &= ok
        print(f"      {N:3d} {X.shape[0]:10d} {mx:+14.6e} "
              f"{'VIOLATED' if bad else 'ok':>10}   "
              f"{[round(t, 4) for t in X[i].tolist()]}  [{'OK' if ok else 'FAIL'}]")
    print("\n   Expected leading signs: nonpositive for N=2,3 and rises for N>=4.")
    print("      For N = 3 the bound is SATURATED (max = 0, at central elements and")
    print("      at (pi, 0, -pi)), so SU(3) is the marginal case.")
    return okall


def part_closed_form():
    r"""The counterexample family in closed form -- no numerics required.

    A useful family of test points is found on one-parameter edges of
    the alcove: the top k coordinates coincide, the next N-1-k coincide, and
    the last is x_1 - 2 pi (so the point is on the affine face x_1 - x_N = 2pi
    of M).  Write

        x(a) = (a^k, c^(N-1-k), a - 2 pi),   m = (k+1) a - 2 pi,
                                             c = -m / (N-1-k)   [forces sum = 0]

    Then, using sin(a - 2pi) = sin(a) and (N-1-k) c = -m,

        S(x) = m (sin a - sin c) = 2 m cos((a+c)/2) sin((a-c)/2).

    Two specialisations illustrate the large-time sign change:

        N = 3, k = 1:  S = 4 (a - pi) cos(a/2) sin(3a/2),  a in [2pi/3, 4pi/3]
        N = 4, k = 2:  S = 2 (3a - 2pi) cos(a) sin(2a),    a in [pi/2, pi]

    For N = 3 the first two factors vanish at the *same* point a = pi, so
    (a - pi) cos(a/2) <= 0 throughout, while sin(3a/2) <= 0 because
    3a/2 ranges over [pi, 2pi].  Hence S >= 0 -- a two-line proof.

    For N = 4 the analogous factors are (3a - 2pi), vanishing at a = 2pi/3, and
    cos(a), vanishing at a = pi/2.  They vanish at *different* points, so on the
    gap a in (pi/2, 2pi/3) all three factors are negative and S < 0.  That is an
    explicit, hand-checkable counterexample interval, and it supersedes any
    numerical witness.
    """
    print("\n" + "=" * 78)
    print("(F) the counterexample in closed form: an explicit one-parameter family")
    print("=" * 78)
    okall = True
    pi = math.pi

    def S(x):
        return sum(t * math.sin(t) for t in x)

    e = 0.0
    for N in range(3, 9):
        for k in range(1, N - 1):
            for j in range(1, 20):
                a = pi / 2 + j * (5 * pi / 6) / 20
                m = (k + 1) * a - 2 * pi
                c = -m / (N - 1 - k)
                x = [a] * k + [c] * (N - 1 - k) + [a - 2 * pi]
                e = max(e, abs(S(x) - m * (math.sin(a) - math.sin(c))),
                        abs(S(x) - 2 * m * math.cos((a + c) / 2) * math.sin((a - c) / 2)))
    ok = e < 1e-12
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   S = m(sin a - sin c) = 2m cos((a+c)/2) sin((a-c)/2)"
          f"  over 6 N x k x a  (max err {e:.2e})")

    e3 = e4 = 0.0
    for j in range(400):
        a3 = 2 * pi / 3 + j * (2 * pi / 3) / 399
        e3 = max(e3, abs(S([a3, 2 * pi - 2 * a3, a3 - 2 * pi])
                         - 4 * (a3 - pi) * math.cos(a3 / 2) * math.sin(1.5 * a3)))
        a4 = pi / 2 + j * (pi / 2) / 399
        e4 = max(e4, abs(S([a4, a4, 2 * pi - 3 * a4, a4 - 2 * pi])
                         - 2 * (3 * a4 - 2 * pi) * math.cos(a4) * math.sin(2 * a4)))
    ok = max(e3, e4) < 1e-12
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   N=3: S = 4(a-pi)cos(a/2)sin(3a/2)   "
          f"N=4: S = 2(3a-2pi)cos(a)sin(2a)  (err {e3:.1e}, {e4:.1e})")

    g3 = [4 * (a - pi) * math.cos(a / 2) * math.sin(1.5 * a)
          for a in [2 * pi / 3 + j * (2 * pi / 3) / 8000 for j in range(8001)]]
    ok = min(g3) > -1e-14
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   N=3 edge: S >= 0, min = {min(g3):+.2e}   "
          "-- (a-pi) and cos(a/2) vanish together at a = pi")

    av = [pi / 2 + j * (pi / 2) / 8000 for j in range(8001)]
    g4 = [(a, 2 * (3 * a - 2 * pi) * math.cos(a) * math.sin(2 * a)) for a in av]
    neg = [v for v in g4 if v[1] < -1e-14]
    lo, hi = min(v[0] for v in neg), max(v[0] for v in neg)
    ok = abs(lo - pi / 2) < 1e-3 and abs(hi - 2 * pi / 3) < 1e-3
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   N=4 edge: sampled S < 0 from "
          f"{lo:.5f} to {hi:.5f}, inside (pi/2, 2pi/3)")

    best = max(g4, key=lambda v: -8 * v[1]
               / (2 * v[0] ** 2 + (2 * pi - 3 * v[0]) ** 2 + (v[0] - 2 * pi) ** 2))
    a = best[0]
    x = [a, a, 2 * pi - 3 * a, a - 2 * pi]
    val = -8 * best[1] / sum(t * t for t in x)
    print(f"\n   the SU(4) counterexample, explicitly:")
    print(f"      x(a) = (a, a, 2pi - 3a, a - 2pi),   a in (pi/2, 2pi/3)")
    print(f"      best on the grid at a = {a:.6f}:  x = {[round(t, 6) for t in x]}")
    print(f"      sum x_j sin x_j = {best[1]:+.8f} < 0,  -c_N S/|x|^2 = {val:+.8f} > 0")
    xt = torch.tensor([x], dtype=RD, device=DEV)
    mm = float(minimal_margin(xt, 4)[0])
    ok = mm > -1e-9
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   and it lies in M (minimality margin {mm:+.3e})")
    r = mp_radial_many([x], 4, 20.0)[0][0]
    ok = r > 0
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   nearby perturbed point: scaled R_(s=20) = {r:+.6f}")

    # The family sits exactly on the face x_1 - x_N = 2 pi, so its minimality
    # margin is 0: the geodesic is minimal but tied.  Shrinking radially makes
    # it strictly minimal.  S is not homogeneous, so it eventually turns
    # positive -- but there is an interval of t just below 1 on which the
    # witness is both strictly minimal and still a counterexample.
    print("\n   strictly interior witnesses (M is star-shaped about 0, so t*x is in M):")
    print(f"      {'t':>6} {'margin':>12} {'S(t x)':>14} {'verdict':>14}")
    okt = False
    xstrict = None
    for t in (0.999, 0.995, 0.99, 0.98, 0.95, 0.90):
        xs2 = [t * v for v in x]
        mg = float(minimal_margin(torch.tensor([xs2], dtype=RD, device=DEV), 4)[0])
        sv = S(xs2)
        good = mg > 1e-3 and sv < 0
        if good and xstrict is None:
            xstrict = xs2
        okt |= good
        print(f"      {t:6.3f} {mg:12.6f} {sv:+14.8f} "
              f"{'strict, S<0' if good else ('S>0' if mg > 1e-3 else 'on boundary'):>14}")
    okall &= okt
    print(f"   [{'ok' if okt else 'FAIL'}]   strictly interior counterexamples exist")

    # Why SU(3) is protected: on the edge with the top N-2 coordinates equal,
    #     S = 2((N-1)a - 2pi) sin(N a / 2) cos((N-2) a / 2),
    # whose first and third factors vanish at a = 2pi/(N-1) and a = pi/(N-2).
    # Those coincide iff 2(N-2) = N-1, i.e. iff N = 3.  For every other N the
    # two zeros are distinct and S changes sign on the gap between them.
    print("\n   why SU(3) and nothing else -- an integer coincidence:")
    e = 0.0
    for N in range(3, 9):
        for j in range(1, 30):
            a = 2 * pi / N + j * (2 * pi / N) / 30
            xx = [a] * (N - 2) + [2 * pi - (N - 1) * a, a - 2 * pi]
            e = max(e, abs(S(xx) - 2 * ((N - 1) * a - 2 * pi)
                           * math.sin(N * a / 2) * math.cos((N - 2) * a / 2)))
    ok = e < 1e-12
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   S = 2((N-1)a - 2pi) sin(Na/2) cos((N-2)a/2)"
          f"  on the top-(N-2) edge (err {e:.1e})")
    print(f"      {'N':>3} {'2pi/(N-1)':>11} {'pi/(N-2)':>11}   outer zeros")
    for N in range(3, 8):
        z1, z3 = 2 * pi / (N - 1), pi / (N - 2)
        print(f"      {N:3d} {z1:11.6f} {z3:11.6f}   "
              f"{'COINCIDE -- sign protected' if abs(z1 - z3) < 1e-12 else 'distinct -- sign changes on the gap'}")
    ok = abs(2 * pi / 2 - pi / 1) < 1e-12 and all(
        abs(2 * pi / (N - 1) - pi / (N - 2)) > 1e-3 for N in range(4, 12))
    okall &= ok
    print(f"   [{'ok' if ok else 'FAIL'}]   2(N-2) = N-1 has the unique solution N = 3")

    # And a single SU(4) witness suffices for every larger N: padding with
    # zeros leaves S unchanged (0 sin 0 = 0) and stays inside M.  Done with the
    # strictly interior witness, so the conclusion does not rest on a tie.
    xp0 = xstrict if xstrict is not None else x
    print(f"\n   the strictly interior SU(4) witness padded with zeros:")
    print(f"      x = {[round(t, 6) for t in xp0]}")
    print(f"      {'N':>3} {'S':>14} {'margin':>12} {'verdict':>22}")
    okp = True
    for N in range(4, 10):
        xp = xp0 + [0.0] * (N - 4)
        mg = float(minimal_margin(torch.tensor([xp], dtype=RD, device=DEV), N)[0])
        good = mg > 1e-3 and S(xp) < 0
        okp &= good
        print(f"      {N:3d} {S(xp):+14.8f} {mg:12.6f} "
              f"{'strictly in M -> fails' if good else 'no':>22}")
    okall &= okp
    print(f"   [{'ok' if okp else 'FAIL'}]   one SU(4) witness gives failure for every N >= 4")
    return okall


def part_scan(N: int, s_list, P: int, starts: int, steps: int, label: str, topk: int = 32):
    print("\n" + "=" * 78)
    print(f"({label}) SU({N}): largest sampled exp(s C_min) R_s / |x|^2")
    print("=" * 78)
    gen = torch.Generator(device=DEV).manual_seed(20260802 + N)
    X = torch.cat([sample_alcove(N, P, gen, c) for c in (1.0, 0.35, 0.12)], 0)
    X = X[minimal_margin(X, N) > -1e-12]
    print(f"   {X.shape[0]} sampled points of M, plus {starts} starts per objective per scale")
    print(f"   up to {topk} points per ranking, plus a near-edge point for N=4,5,6.")
    print(f"   {'s':>7} {'#irrep':>7} {'f64 estimate':>14} {'sample best':>15} {'dps':>5} {'verdict':>10}")
    worst, worst_s, worst_x = -float("inf"), None, None
    for s in s_list:
        ker = Kernel(N, s)
        v, x, dps, ub = scan_max(N, ker, X, starts, steps, gen, topk)
        if v > worst:
            worst, worst_s, worst_x = v, s, x
        print(f"   {s:7.2f} {ker.R:7d} {ub:14.3e} {v:15.6e} {dps:5d} "
              f"{'RISES' if v > 0 else 'no rise':>10}")
    return worst, worst_s, worst_x


def part_multiplicity():
    print("\n" + "=" * 78)
    print("(D) multiplicity of the lowest nontrivial Laplace eigenvalue on SU(N)")
    print("=" * 78)
    print(f"   {'N':>3} {'C_min':>10} {'#irreps at C_min':>18} {'real multiplicity':>18}")
    for N in (2, 3, 4, 5):
        ker = Kernel(N, 1.0, cmax=30.0)
        C = ker.C
        d = ker.d
        cmin = float(C.min())
        sel = (C - cmin).abs() < 1e-9
        mult = float((d[sel] ** 2).sum())  # Peter-Weyl: each irrep gives d^2
        print(f"   {N:3d} {cmin:10.4f} {int(sel.sum()):18d} {int(round(mult)):18d}")
        check(
            mult >= 4 - 1e-9,
            f"N={N}: lambda_1 has real multiplicity {int(round(mult))} >= 4 "
            "(so BM's 'simple lambda_1' obstruction cannot apply)",
        )


def part_bm_condition():
    """Burchard-Martinez's necessary condition for geodesic monotonicity
    (Trans. AMS 2025, Lemma 5.2 / Thm 2.4) is

        sum_i phi_i(x)^2  =  m / vol(M)        (constant on M)

    for a real orthonormal basis of each Laplace eigenspace. This condition
    is automatic on a homogeneous space and by itself cannot detect failure.

    The left-hand side is the diagonal of the spectral projection kernel, which
    is basis-independent.  By Peter-Weyl the eigenspace for a given Casimir
    value is the span of the matrix coefficients of the irreps at that value,
    an orthonormal basis being sqrt(d_lam/vol) * pi^lam_{ij}, so

        sum_i phi_i(x)^2 = sum_lam (d_lam/vol) sum_{ij} |pi^lam_{ij}(x)|^2
                         = sum_lam (d_lam/vol) tr(pi(x) pi(x)^*)
                         = sum_lam d_lam^2 / vol  =  m / vol,

    using only that pi is unitary.  (More generally the diagonal of the
    reproducing kernel of any isometry-invariant subspace is constant on any
    compact homogeneous space -- SU(N) is far from special here.)

    We verify the middle step numerically at random group elements, in two
    genuinely different irreps built as explicit matrices, with no character
    theory involved: the fundamental (d = N) and the adjoint (d = N^2 - 1).
    """
    print("\n" + "=" * 78)
    print("(G) Burchard-Martinez's necessary condition is VACUOUS on SU(N)")
    print("=" * 78)
    print("   sum_i phi_i^2 = m/vol is forced by unitarity of the irreps, so it")
    print("   holds for EVERY eigenvalue and cannot obstruct anything.")
    print(f"   {'N':>3} {'irrep':>12} {'d':>5} {'sum_ij |pi_ij|^2':>18} {'d (exact)':>10} {'max dev':>10}")
    okall = True
    g0 = torch.Generator().manual_seed(90210)
    for N in (2, 3, 4, 5):
        # Haar-random SU(N) via QR of a complex Gaussian, then fix the phase.
        A = (torch.randn(64, N, N, generator=g0, dtype=torch.float64)
             + 1j * torch.randn(64, N, N, generator=g0, dtype=torch.float64))
        Q, R = torch.linalg.qr(A)
        Q = Q * (torch.diagonal(R, dim1=-2, dim2=-1) / torch.diagonal(R, dim1=-2, dim2=-1).abs()).unsqueeze(-2)
        Q = Q / torch.linalg.det(Q).pow(1.0 / N).unsqueeze(-1).unsqueeze(-1)
        uni = (Q @ Q.mH - torch.eye(N, dtype=Q.dtype)).abs().max().item()
        det = (torch.linalg.det(Q) - 1).abs().max().item()
        ok = uni < 1e-10 and det < 1e-8
        okall &= ok
        check(ok, f"N={N}: sampled matrices are in SU(N) (unitarity {uni:.1e}, det {det:.1e})")

        # fundamental
        f = (Q.abs() ** 2).sum(dim=(-2, -1))
        dev = (f - N).abs().max().item()
        print(f"   {N:3d} {'fundamental':>12} {N:5d} {f.mean().item():18.12f} {N:10d} {dev:10.2e}")
        okall &= dev < 1e-10

        # adjoint: Ad(g)X = g X g^*, in an orthonormal basis of su(N)
        B = []
        for i in range(N):
            for j in range(i + 1, N):
                E = torch.zeros(N, N, dtype=Q.dtype)
                E[i, j], E[j, i] = 1.0, -1.0
                B.append(E / math.sqrt(2.0))
                E = torch.zeros(N, N, dtype=Q.dtype)
                E[i, j], E[j, i] = 1j, 1j
                B.append(E / math.sqrt(2.0))
        for k in range(1, N):
            v = torch.zeros(N, dtype=Q.dtype)
            v[:k], v[k] = 1j, -1j * k
            B.append(torch.diag(v) / math.sqrt(k * k + k))
        B = torch.stack(B)                                   # (N^2-1, N, N)
        dA = B.shape[0]
        gram = torch.einsum('aij,bij->ab', B.conj(), B).real  # <X,Y> = tr(X^* Y)
        gdev = (gram - torch.eye(dA, dtype=gram.dtype)).abs().max().item()
        check(gdev < 1e-12, f"N={N}: su(N) basis is orthonormal for tr(X^* Y) (dev {gdev:.1e})")
        AdB = torch.einsum('nij,ajk,nlk->nail', Q, B, Q.conj())
        Ad = torch.einsum('bil,nail->nab', B.conj(), AdB)
        a = (Ad.abs() ** 2).sum(dim=(-2, -1))
        dev = (a - dA).abs().max().item()
        print(f"   {N:3d} {'adjoint':>12} {dA:5d} {a.mean().item():18.12f} {dA:10d} {dev:10.2e}")
        okall &= dev < 1e-9
        imag = Ad.imag.abs().max().item()
        check(imag < 1e-10, f"N={N}: adjoint matrix is real (max |Im| {imag:.1e})")

    check(okall,
          "sum_{ij} |pi_ij(g)|^2 = d for every g and both irreps, so "
          "sum_i phi_i^2 = m/vol holds identically on SU(N): BM's Thm 2.4 "
          "(and hence Thm 2.2) is vacuous here and cannot see the N >= 4 failure")
    return okall


def part_su2_is_s3():
    """SU(2) is the round S^3, so its monotonicity is NOT a new result -- it is
    the sphere case of Cheeger-Yau / AOCMM.  We verify the identification
    directly, which doubles as an independent check of the whole machinery
    against a closed form derived by a completely different route.

    Set-up.  In the shifted labels used by _irrep_data, SU(2) has l = (m, 0),
    m = 2j+1, dimension m and Casimir C = (m^2 - 1)/2 = 2j(j+1).  On the UNIT
    round S^3 the Laplace eigenvalues are k(k+2) with multiplicity (k+1)^2;
    putting k = m - 1 gives eigenvalue m^2 - 1 = 2C and multiplicity m^2 = d^2.
    So the spectra agree with

        Laplace eigenvalue = 2C        <=>        t = s/2 .

    Geometry.  x = (a, -a) exponentiates to diag(e^{ia}, e^{-ia}), which as a
    unit quaternion sits at angle theta = a from the identity, so the S^3
    geodesic distance is theta = a and the cut locus theta = pi is exactly the
    alcove wall x_1 - x_2 = 2pi.  The radial derivative is theta d/dtheta.

    The closed form.  By Poisson summation (Jacobi's transformation), with
    chi_m(theta) = sin(m theta)/sin(theta),

        K = sum_m m e^{-(m^2-1)t} sin(m theta)/sin(theta)
          ∝ (1/sin theta) sum_{n in Z} u_n e^{-u_n^2/(4t)},   u_n = theta + 2 pi n,

    so, with all normalisation constants dropping out of the log-derivative,

        R/K = theta * d/dtheta log K = theta * ( -cot(theta) + S'/S ),
        S  = sum_n u_n e^{-u_n^2/(4t)},
        S' = sum_n (1 - u_n^2/(2t)) e^{-u_n^2/(4t)} .

    Nothing on the right refers to characters, the Weyl formula, or the irrep
    enumeration -- it is a theta function.  Agreement is therefore a genuine
    cross-check.
    """
    print("\n" + "=" * 78)
    print("(H) SU(2) is the round S^3: character sum vs. the classical theta form")
    print("=" * 78)
    import mpmath as mp
    mp.mp.dps = 40
    okall = True
    print(f"   {'s':>6} {'theta':>8} {'R/K (characters)':>20} {'R/K (theta fn)':>20} {'rel':>10}")
    for s in (0.5, 1.0, 2.0, 5.0):
        ker = Kernel(2, s)
        cmin = float(ker.cmin)
        th = [0.4, 0.9, 1.4, 2.0, 2.6]
        X = torch.tensor([[t, -t] for t in th], dtype=RD, device=DEV)
        r, _, noise = ker.radial(X)
        v = ker.value(X)
        t = mp.mpf(s) / 2
        for i, a in enumerate(th):
            mine = float(r[i]) * math.exp(-cmin * s) / (1.0 + float(v[i]) * math.exp(-cmin * s))
            S = mp.mpf(0)
            Sp = mp.mpf(0)
            for n in range(-6, 7):
                u = mp.mpf(a) + 2 * mp.pi * n
                e = mp.e ** (-u * u / (4 * t))
                S += u * e
                Sp += (1 - u * u / (2 * t)) * e
            ref = float(mp.mpf(a) * (-mp.cot(mp.mpf(a)) + Sp / S))
            rel = abs(mine - ref) / max(abs(ref), 1e-30)
            ok = rel < 1e-9 and float(noise[i]) < 1e-9
            okall &= ok
            print(f"   {s:6.2f} {a:8.3f} {mine:20.14f} {ref:20.14f} {rel:10.2e}"
                  + ("" if ok else "   <-- MISMATCH"))
    check(okall,
          "SU(2) radial log-derivative matches the classical S^3 theta-function "
          "heat kernel at t = s/2 -- SU(2) IS the round S^3, so its monotonicity "
          "is the known sphere case and must not be claimed as new")
    return okall


def main():
    parser = argparse.ArgumentParser(description="SU(N) numerical spot checks")
    parser.add_argument("--quick", action="store_true", help="omit the slow exploratory scans")
    args = parser.parse_args()
    t0 = time.time()
    print("Exploratory truncated character sums. R includes exp(s*C_min).")
    print("A negative sample maximum cannot establish geodesic decrease.")
    print(f"device = {DEV}  ({torch.cuda.get_device_name(0) if DEV.type=='cuda' else 'cpu'})")

    part_setup()
    part_su2_is_s3()
    part_su4_witness()
    part_short_time()
    check(part_largetime(), "sampled leading signs agree with the large-time predictions")
    check(part_closed_form(), "edge identities and signs for the leading term")
    if not args.quick:
        run_scans()
    part_multiplicity()
    part_bm_condition()

    print("\n" + "=" * 78)
    print(f"{len(FAIL)} NUMERICAL CHECK(S) FAILED" if FAIL else "NUMERICAL CHECKS PASSED")
    for message in FAIL:
        print("  - " + message)
    print(f"elapsed {time.time() - t0:.1f} s")
    return 1 if FAIL else 0


def run_scans():
    S_ALL = (0.10, 0.20, 0.35, 0.60, 1.0, 1.4, 1.8, 2.4, 3.0, 6.0, 12.0, 25.0, 60.0)
    # The Casimir cutoff grows like 1/s^2. Limit small times at higher rank.
    S_MIN = {2: 0.0, 3: 0.0, 4: 0.20, 5: 1.4, 6: 2.4}
    sched = {N: tuple(s for s in S_ALL if s >= S_MIN[N]) for N in (2, 3, 4, 5, 6)}

    w2 = part_scan(2, sched[2], 20000, 512, 200, "B1", topk=24)
    check(w2[0] <= 0.0, f"SU(2) largest sampled value {w2[0]:.3e} <= 0")
    w3 = part_scan(3, sched[3], 40000, 2048, 240, "B2", topk=40)
    check(w3[0] <= 0.0, f"SU(3) largest sampled value {w3[0]:.3e} <= 0")
    for N in (4, 5, 6):
        wN = part_scan(N, sched[N], 20000, 512 if N < 6 else 160,
                       200 if N < 6 else 110, f"C{N}", topk=16 if N < 6 else 8)
        check(wN[0] > 0.0, f"SU({N}) largest sampled value {wN[0]:.3e} > 0")


if __name__ == "__main__":
    sys.exit(main())
