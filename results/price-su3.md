# The four-point heat inequality on SU(3)

[Paper](../paper/price-su3.pdf) · [Source](../paper/price-su3.tex) · [Verifier](../verify/check_price_su3.py) · [Second calculation](../verify/audit_price_su3.py)

## Result

Write k for the heat kernel from the identity. At every t > 0,

```
k(xy) k(xy⁻¹) k(e)² ≥ k(x)² k(y)².
```

Equality holds exactly when x or y is the identity. This answers
[Price's question](https://arxiv.org/pdf/1612.07306#page=7)
on SU(3), an irreducible rank-two example. The half logarithm of
the ratio is comparable to the product of squared distances to
the identity. The constants can be chosen locally uniformly in time.
This is a **computer-assisted proof**. The analytic angular comparison
on distance spheres, Theorem 2.1, applies to other root multiplicities
on the same type A₂ chamber. The full inequality is proved here
only on SU(3).

Use the metric −tr(XY), generator Δ and Haar probability. The
two time parameters are q = exp(−2t/3) and T = 2π²/t. All positive
times are covered. The group has no scale choice beyond rescaling
the bi-invariant metric and time together.

## Where to check the argument

1. At fixed distance, the eigenangle triple is parametrized by a
   single angle modulo the symmetries. Differentiate the heat
   equation in that angle. The triple product of squared root
   values determines the sign of the source. Dividing by exp(R/2),
   for R the squared distance, controls the potential at the affine
   wall. Check the boundary derivative there before using the
   maximum principle.
2. Lemma 3.2 transfers the flat Hessian bound to each root plane.
   Lemma 4.1 uses curvature ≤ 1/2 to estimate a triangular integral
   on a geodesic. The truncated cosine has vanishing first derivative
   at the truncation. This makes the comparison valid across a cut.
   There is no assumption that the logarithms commute.
3. The estimates for two large displacements follow from value
   bounds. At q ≥ 0.75 the affine lower bound on the corrected
   log profile is used on the two crossed points. For smaller q a
   comparison at the farthest vertex suffices.
4. For T ≥ 100 the flat Hessian comparison starts with the shifted
   Gaussian sum on a ≤ 0.7π. Near the cut, review the first-contact
   equation (20), especially the combined limit of the normal drift
   and singular root term. The small-time proof includes 85 closed
   rectangles for (23). No sampling at a fixed positive time can
   substitute for the parabolic argument down to t = 0.
5. The spectral comparison runs through q = 0.88 for the Hessian
   and q = 0.75 for the scalar bounds. The normalization by q⁴
   applies only on the first two spectral panels. In the remaining
   panels the comparison polynomial for the Hessian is independent
   of q, so the divided expression would have a pole at zero.
   In all panels differentiate in the two flat coordinates before
   setting the second equal to one third the first times v.

## Reproducing the proof

Run from the repository root with Python 3.12 and python-flint 0.9.0.
Assertions must be enabled.

```console
python verify/check_price_su3.py
python verify/audit_price_su3.py
```

The first command is the verification. It checks elementary inequalities,
the parabolic rectangles, the scalar tests and the six matrix panels.
Supplying panel numbers 0 through 5 to this program restricts the last
step and is useful to reproduce individual results. The default run
checks all six.

| Closed q interval | Matrix coefficients | Certified gap before the error |
| --- | ---: | ---: |
| [0, 0.40] | 92,004 | 10⁻⁷ |
| [0.40, 0.55] | 113,520 | 10⁻⁷ |
| [0.55, 0.70] | 137,700 | 10⁻⁷ |
| [0.70, 0.80] | 247,744 | 10⁻⁸ |
| [0.80, 0.85] | 346,484 | 10⁻¹⁰ |
| [0.85, 0.88] | 600,780 | 10⁻¹⁷ |

These are gaps for the scaled matrices in (26). The sum is
1,538,232. The scalar tests cover 17,880 coefficients. Each
matrix minus the stated multiple of the identity is positive
definite. The entry error is less than half that multiple.
The proof uses nonnegativity and partition of unity of the
Bernstein basis. The interpolation error bounds use ellipses
in a single variable at a time. The subsequent transforms can
amplify these errors, so the code includes the products of
interpolation norms. The omitted representations are bounded
separately. All comparisons use real balls. The decimals
printed for inspection are excluded from the decisions.

## Independent calculations and limitations

The second script is a diagnostic. It uses the difference of two
products of complete homogeneous symmetric functions to represent
a character. This gives a second calculation of all 126,897 frequency
coefficients in 426 energy layers, covering the 990 representations
through width 43. It checks 144 entries against automatic differentiation
of the finite log heat series at other nodes.

It also encloses 810 strictly positive gaps including 432 examples
with two noncentral spectra and distinct, fully mixed eigenbases.
Here the direct series includes an analytic tail for each of the
five values. The tests include each type of chamber wall and a
pair with both angles of order 10⁻⁴. The smallest tested logarithmic
gap was between 1.58465 × 10⁻²³ and 1.58466 × 10⁻²³ at t = 6.
These examples verify the scale and sign at selected points. The
proof for arbitrary triples uses the geometry and the first script.

The two calculations use the same spectral normalization and Arb.
A separate review of the analytic estimates and an implementation
with a different arithmetic library would be valuable. The Lean
first-foot proof in this repository concerns another theorem.
