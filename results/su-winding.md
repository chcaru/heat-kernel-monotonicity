# Zeros of circle heat determinants and the edges of SU(n)

[Paper](../paper/su-winding.pdf) · [Source](../paper/su-winding.tex) · [Finite checks](../verify/audit_su_winding.py) · [Earlier fixed sign](su-fixed.md)

## What this adds

The earlier [geodesic classification](su-uniform.md) proves existence of
a rise analytically, using ranges. The [fixed edge result](su-fixed.md)
establishes one specified derivative by a proof that uses interval
estimates. This note gives comparisons valid in every degree and at
every positive time. The [first-foot argument](su-mean.md) now
uses this zero motion together with a periodic kernel to prove
a strict mixed derivative for all positive times.

- **Theorem 2.1** treats the circle heat determinant with arbitrary
  starting and ending positions, including collisions. Its zeros
  in the winding variable are simple and negative. Moving one endpoint
  once around the circle moves each logarithmic zero to the next one.
  The endpoint Jacobians for the zeros and the consecutive logarithmic
  coefficient ratios have positive entries with row and column sums one.
  Equation (11) factors one Jacobian through the other.
- **Theorem 1.1** applies the determinant comparison to the SU(n) edges.
  Put m = n−1. On edge j from zⱼ to zⱼ₊₁, multiply the heat kernel
  by exp(π²m(D−j/m)²/(nt)), where D runs from zero to one.
  Each corrected profile has a unique minimum dⱼ. They satisfy
  0 = d₀ < d₁ < ⋯ < dₘ = 1. Any dⱼ different from j/m detects
  a rising geodesic. When dⱼ > j/m take the ray ending just to the
  left of the foot. In the opposite case take one to its right.
- **Theorem 6.1** gives the limit and first correction to dⱼ at both ends
  of time. For fixed n and 1 ≤ j < m/2 these minima are right of
  the foot and moving left at both ends. The reflected minima obey
  dₘ₋ⱼ = 1−dⱼ. The estimates need not be uniform in n.
- **Sections 7–8** show why order alone cannot suffice. A positive
  density made from exterior powers has the same comparisons and
  exact spacing. In this span the example is forced up to scale
  and a constant. Every positive heat time breaks its stationarity
  for n ≥ 4. This statement concerns a different initial density.
- **Theorem 9.1** reduces all foot tests for the actual heat kernel
  to a finite list of nonnegative numbers Mᵣ by summing the
  contributions from every representation. They sum to
  −∂ₜKₜ(I)/(n+1). All foot slopes vanish exactly when this list
  is constant. Proposition 9.2 gives strict ordering on the first
  half for short and long times. Extending even one strict comparison
  to all times would suffice. Projecting to the exterior powers
  before heat evolution would change the problem.

## Reproduction

Use Python 3.12 and mpmath 1.3.0 from the repository root.

```
python verify/audit_su_winding.py
```

The script checks the following formulas.

1. For three distinct starts and ends it expands a truncated Laurent
   determinant, differentiates its zeros and compares both endpoint
   Jacobians with their conditional Bernoulli factorizations. The
   largest residual, including row and column sums, was below 2 × 10⁻³⁸.
2. At T = π²/t = 9 it compares ratios to the zeroth coefficient after
   Gaussian correction and their derivatives against an independent
   confluent Weyl sum. The residual was below 2 × 10⁻³⁵ in degrees
   4 and 5. The first minima were approximately 0.350262 and 0.262186,
   compared with feet 1/3 and 1/4.
3. It compares the first motion with the dominant lift determinant for
   (n,j) = (4,1), (6,2), (7,1), (8,2) and (9,3).
4. It checks the projection and Casimir comparison by exact integer
   branching on 766 diagrams of at most four columns in degrees 4–8.
   It also makes 900 exterior-power comparisons in degrees 4–32.

The transcendental checks use 72 decimal digits. There are no bounds
on discarded series tails or rounding errors in these diagnostics.
None of the checks are prerequisites for the proofs.
