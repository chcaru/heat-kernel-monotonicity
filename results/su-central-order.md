# Heat kernel ratios on the center of SU(n)

[Paper](../paper/su-central-order.pdf) · [Source](../paper/su-central-order.tex) · [Numerical checks](../verify/audit_su_central_order.py)

Let z be the scalar matrix with entries exp(2πi/n) on its diagonal.
For 0 ≤ j < k ≤ ⌊n/2⌋ the ratio Kₜ(zʲ)/Kₜ(zᵏ) is strictly greater
than one and its derivative in heat time is strictly negative.
The logarithmic Hessian at each central point is a multiple of the
metric. These multiples strictly increase with central distance.

## Proof outline

1. Use the [winding determinant](su-winding.md) with common start.
   In the variable T = π²/t the logarithms of its negative zeros
   obey a second order equation. The images of every zero at
   displacements 2T times an integer contribute to the force.
2. At the center, projection onto the cone of ordered gaps shows
   that the largest gap contains zero. The gaps strictly decrease
   toward the middle of the period. This compares the velocities
   with those from Gaussian damping of the coefficients.
3. The derivative matrix from zeros to coefficient ratios is
   strictly totally positive on the line. Folding by the period
   preserves positivity in the first half for odd inputs. This
   transfers the velocity comparison to the heat kernel.
4. Section 5 expresses the energy of any winding coefficient
   using the zeros, their velocities and conditional occupancies.
   For the [first noncentral foot](su-neighbors.md), this gives a
   second formula for 1 − E[L₁]. There is a covariance term from
   differentiating the occupancies. Its sign can change between
   samples. The [mixed derivative paper](su-mean.md) establishes
   the sign by a different decomposition using the same zeros.

## Checks

Run `python verify/audit_su_central_order.py` with Python 3.12,
python-flint 0.9.0 and mpmath 1.3.0. The script extracts the
coefficients and their first two T derivatives from determinants.
Replacing a column by the one two degrees higher differentiates
the Gaussian weight with a minus sign. It then computes zero
velocities and accelerations by implicit differentiation and
compares the accelerations with the force sum. It checks the
energy against the direct logarithmic derivative, including
separate and repeated endpoints. Finally it differentiates the
energy and weights separately by centered differences at the
first foot. Degree three gives zero by symmetry.

The script truncates the Gaussian lifts, image sums and occupation
tails. These are consistency checks with no rigorous error bounds.
The proof is analytic. From `paper/`, build with two passes of
`pdflatex -no-shell-escape su-central-order.tex`. This AI-generated
research draft awaits independent review.
