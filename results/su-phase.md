# A phase comparison for neighboring heat determinants

[Paper](../paper/su-phase.pdf) · [Source](../paper/su-phase.tex) · [Numerical checks](../verify/audit_su_phase.py)

At the first foot in degree n ≥ 4 the mixed derivative question in
[Neighboring determinants](su-neighbors.md) asks whether E[L₁] < 1.
There are two contributions. Theorem 1.1 proves that the conditional
mean in the contribution of mass η is **strictly below one**, for
every positive time. The proof works throughout 0 < D ≤ 1/(n−1).
The [mixed derivative paper](su-mean.md) now proves **E[L₁] < 1**
by moving the linear part of the second contribution into the
conditional means.

## How the argument works

1. Pair the zeros with indices −l and 1+l about the cut for
   coefficient one. Use the [equations of motion](su-central-order.md)
   to order the midpoints in the smaller and middle sizes. Comparing
   adjacent sizes puts an upper bound on every midpoint in all
   larger sizes obtained by repeating the tag.
2. For the smaller determinant, at the tilt set by the middle
   determinant, the imaginary part after removing one power of
   the argument is negative on the upper semicircle. A harmonic
   function on a rectangle has at most one change of boundary sign
   on its top edge. The sign of a derivative on the bottom edge
   determines its sign along the left edge.
3. Replace the larger parameters in each independent pair of the
   other factors by the smaller ones. Log concavity makes this an
   upper bound on the conditional mean. The symmetric factors now
   have a positive decreasing characteristic function, so integration
   by parts gives the strict inequality.
4. Proposition 5.1 bounds the sums over complete reflected blocks
   in the other contribution. Its weights need not agree at a
   reflected pair. Equation (13) gives one possible sufficient
   estimate. The subsequent proof uses a periodic sum instead.

## Checks

Run `python verify/audit_su_phase.py` from the root using Python 3.12,
python-flint 0.9.0 and mpmath 1.3.0. The script imports the coefficient
and zero calculations from `audit_su_central_order.py`. It checks
midpoints and block sums, samples the phase, and compares circle
quadrature with direct multiplication of the geometric factors.
It also checks that the two contributions add to the mixed derivative
by a separate differentiation of the raw coefficients. These tests
use truncation and finite differences with no certified error bounds.

From `paper/`, compile twice with
`pdflatex -no-shell-escape su-phase.tex`. The proof is analytic.
This AI-generated research draft awaits independent review.
