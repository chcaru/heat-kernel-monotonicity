# Geodesic monotonicity of heat kernels on compact classical groups

[Main paper](paper/su-n-heat-kernel.pdf) · [LaTeX](paper/su-n-heat-kernel.tex) · [Higher-degree addendum](paper/higher-su.pdf) · [LaTeX](paper/higher-su.tex)

[Heat profiles on groups and Grassmannians](paper/heat-profiles.pdf) · [LaTeX](paper/heat-profiles.tex) · [Paper guide](PAPERS.md)

For a fixed time, does the heat kernel decrease as one travels from its
pole along any minimizing geodesic, all the way to the cut point? The
paper studies the standard bi-invariant metrics. On SU(n) the metric is
−tr(XY). On SO(N) and compact Sp(r) in U(2r) it is −tr(XY)/2.

| Group | Result including the addendum |
| --- | --- |
| SO(N), N ≥ 2, and Sp(r), r ≥ 1 | Strict decrease at every positive time |
| SU(2) and SU(3) | Strict decrease at every positive time |
| SU(4) | A rise before the cut point at **every** positive time |
| SU(5), SU(6), SU(7) | A rise at **every** positive time by a computer-assisted proof |
| Each fixed SU(n), n ≥ 8 | A rise for all positive times outside a possibly empty finite set, including all sufficiently small and sufficiently large times |

In particular, SU(4) and its quotient SO(6) give opposite answers at every
positive time. No exceptional time is known for n ≥ 8.

## How the proofs work

- **Positive cases.** Section 3 uses the Weyl integration density to
  control the positive parts of angular derivatives. On SU(3) there are
  exactly thirteen minimizing logarithms in the diagonal algebra with zero
  radial derivative at each positive time. The critical set on SU(3)
  consists of the center and a conjugacy class of saddles diffeomorphic
  to the complex projective plane. The two nonidentity central elements
  are the minima. On SO(N) and Sp(r) the critical set is given by g² = I.
- **A fixed large-time example.** Proposition 4.1 uses the angles
  `(2, 2, 2π−6, 2−2π)`, padded with zeros. Their spread is 2π, and
  `Σ xⱼ sin xⱼ = 2(6−2π) cos(2) sin(4) < 0`. The character expansion then
  gives an increase for sufficiently large times.
- **Individual times.** On an edge of the minimizing region, symmetry gives
  `R_t(x(u)) = (u − 1/(n−1)) F_t′(u)`. A nonzero edge derivative at
  `u = 1/(n−1)` forces a rise on one side. Section 5 proves its sign for
  small times. Real analyticity and the large-time sign leave finitely many
  possible exceptions. Appendix A eliminates all of them for SU(4)
  by bounding the Gaussian sum for t ≤ 1 and the character sum for t ≥ 1.

**The main paper can be checked by hand.** Section 5 derives the Gaussian
formula from the character expansion by Poisson summation, including
the normalization and the sign at the cut locus.

The **addendum** proves the derivative sign for three more groups.
It uses exact arithmetic for a finite collection of inequalities and
analytic estimates for the omitted terms. The two time ranges meet at
t = 2/5. Neither proof samples a time grid.

## Heat profiles and angular order

The [second paper](paper/heat-profiles.pdf) proves strict geodesic
decrease on compact real (unoriented), complex and quaternionic
Grassmannians. On these spaces and the positive groups in the table,
the heat kernel has the same critical manifolds and normal Hessian signs
as a trace function. Its level sets are smoothly equivalent to the
trace levels after an increasing change of values.

For the positive groups, the complex and quaternionic Grassmannians
and real projective spaces, the logarithm of the ratio of the heat at
a farther orbit to that at a nearer orbit has **strictly positive time
derivative** whenever the orbits are distinct and ordered in each angular
coordinate. This includes normalization by the heat at the pole.
Theorem 6.1 proves a local failure of the underlying transition-density
inequality for higher-rank real Grassmannians. The ratio from a fixed
pole on those spaces is still open here.

## Reproduction

For the addendum, run these from the repository root with Python 3.10
or later. The first two programs use only the standard library.

```
python verify/check_higher.py
python verify/audit_higher.py
python verify/compare_edges.py
```

The first program performs the finite checks. The second recomputes the
shell and character coefficients by separate methods and verifies the
polynomial inequalities. They share code for the final comparisons.
The optional last program uses mpmath to compare truncated expansions
at the join. It provides a diagnostic for the scale and sign.

These optional numerical checks of the second paper use mpmath.
The first compares spectral projections at two truncation levels.
The second checks the predicted sign and short-time coefficient of a
reversed minor on the real Grassmannian of two-planes in four-space
using two Legendre kernels. The proofs in this paper are analytic.

```
python verify/check_profiles.py
python verify/check_real_minors.py
```

Run the optional checks below from the repository root. These three files
use only the Python 3 standard library.

```
python verify/check_bounds.py -v
python verify/su4_certificate.py
python verify/check_certificate.py -v
```

The [analytic checks](verify/check_bounds.py) test the repeated-angle
expansion for SU(4) through SU(13), the first Gaussian shells and the
weight table of Appendix A, the rational bounds and the agreement of
two normalizations. The last test compares truncated sums numerically.

An [alternative integer certificate](verify/su4_certificate.py) and
[cross-checks](verify/check_certificate.py) give a second route for
SU(4) when t ≥ 1/5. They test 1,986 transformed coefficients and their
spectral tail. See [the derivation](results/checks-2026-12-23.md).

[Lean 4](lean/README.md) verifies the arithmetic and lattice inequalities
of Proposition 4.1, the trigonometric sign from Proposition 5.1 and
selected bounds in Appendix A. The full theorems are not formalized.

To build the papers, run twice in `paper/` with an AMS LaTeX installation
that includes TikZ, microtype, geometry, booktabs, mathtools and hyperref.

```
pdflatex -halt-on-error su-n-heat-kernel.tex
pdflatex -halt-on-error higher-su.tex
pdflatex -halt-on-error heat-profiles.tex
```

## Exploratory numerical work and correction

The [December checks](results/checks-2026-12-23.md) document the revised
tests. The [August 2026 log](results/run-2026-08-03.txt) is retained as historical
output. Its “TRUE max” and “monotone” labels overstate what a finite search
can establish. Its estimated onset near **0.736 for SU(4) is false**.
Repeated eigenangles were perturbed and the radial projection did not
expand interior points to the cut. Even exact evaluation on a finite set
would leave the global sign undecided. For SU(3) the exact maximum of the
radial derivative is zero. A uniform limit alone does not control signs
near zeros of its leading term.

The updated [numerical script](verify/monotone.py) reports sample values,
projects by the exact spread criterion, and includes a strictly interior
SU(4) test point with a positive derivative at 0.2, 0.6 and 0.725. Its
values of R include the positive factor exp(t C_min). The search also
divides by the squared norm of the angles. This exploratory program uses
truncated character sums and perturbs singular points. It is optional.

The separate [SU(3) check](verify/check_su3.py) uses only mpmath. Its
symmetric power recurrence also evaluates repeated angles directly.

```
python -m pip install -r verify/requirements.txt
python verify/check_su3.py
python verify/monotone.py --quick
python verify/monotone.py
```

The last command adds the longer searches in ranks one through five.
The search uses CUDA when available.

## Disclosure and license

Large language models assisted with exploration, proofs, programming
and substantial drafting. See the paper for scope. The repository uses
the [MIT license](LICENSE).
