# Convex log ratios of characters and the mixed Hessian of spherical functions

[Paper](../paper/character-ratios.pdf) · [LaTeX](../paper/character-ratios.tex) · [Verification program](../verify/check_character_ratios.py)

## The character test

Take two partitions λ and μ of possibly different sizes, padded to n
parts. The function

    log s_λ(exp x) − log s_μ(exp x)

is convex on real n-space exactly when λ − μ is weakly decreasing.
If that difference is nonconstant and decreasing, the Hessian is
positive definite modulo constants even when some or all coordinates
of x are equal. Adding a single column of height less than n strictly
increases the variance of every nonconstant linear combination of
the label counts of a semistandard tableau at every exponential tilt.

The gradient parametrizes the relative interior of the permutahedron
of the difference. Even for an unordered difference the gradient
lies in that relative interior. For example, adding one column
of height j gives all vectors with coordinates strictly between zero
and one and sum j, each realized at exactly one tilt modulo constants.

* The same gap criterion holds for Jack polynomials with 0 < α ≤ 1,
  in the convention that α = 1 is Schur. For α > 1 take the two-box
  row divided by the one-box row.
* In every Weyl type the highest weight difference must be dominant.
  This is stronger than majorization. For instance (3,0,0) majorizes
  (2,1,0), but the difference (1,−1,0) fails the test.

## The mixed derivative

For a unitary orbital integral I(X,Y), with X and Y diagonal, the
matrix of mixed derivatives of log I in the two spectra is strictly
positive entry by entry and doubly stochastic. Corollary 8.2 bounds
the rectangular increment of log I for **arbitrary Hermitian**
perturbations A,D by the two extreme pairings of their spectra.
Both inequalities are strict unless A or D is scalar.

For generalized Bessel and Heckman–Opdam functions the mixed matrix
lies in the interior of the convex hull of the reflection group,
on each irreducible factor. Convexity of log ratios works with
either variable held as the parameter.

On reduced systems the exact multiplicity threshold for the
universal tests is k ≥ 1. For geometric multiplicities, require
m(α) + m(2α) ≥ 2 on every indivisible line. For general nonreduced
parameters the sufficient condition is equation (4). The sum
s = k(α) + k(2α) ≥ 1 is necessary. The paper leaves a gap for
some parameters just above or at s = 1.

## Proof audit

1. Proposition 3.1 propagates two matrix constraints and one sign
   of a third derivative under free heat. The time in each copy of
   the chamber is half the final heat time. The quadratic infimum
   regularizing the potential preserves the matrix cones.
2. Lemma 4.1 combines proportional roots before taking derivatives.
   Lemma 4.3 uses an exact rational heat formula and a long bridge
   ending at 2ty in the hypergeometric case.
3. The third derivative is a matrix on the **product** space.
   Lemma 5.1 proves strictness by the elliptic equation. Section 6
   treats the two types of wall limits separately and then excludes
   every supporting face of the group hull.
4. Section 7 recovers the order by the slopes at infinity.
   Lemma 7.1 tests a single deficient wall using invariant
   rational heat, even when the conjugated potential has negative
   coefficients. It makes no Dirichlet assumption at low multiplicity.

The [matrix heat paper](heat-hessian.md) contains the earlier
non-strict orbital observation. This draft gives a separate proof.

## Reproduce the checks

From the repository root with Python and python-flint 0.9.0 run

```powershell
python verify/check_character_ratios.py
```

* Exact rationals check 15 Schur weight lists by tableau enumeration,
  248 differences of Jacobi weight covariances in 12 root systems,
  and two negative examples.
* Real balls check 5,680 mixed entries, 160 joint negative Hessians
  after the bilinear subtraction, and 720 positive directional third
  derivative matrices using the exponential determinant in sizes 2–9.
* The Gauss series checks 112 rank-one hypergeometric cases, including
  doubled roots, with Cauchy bounds on the first four coefficients
  of the omitted series. Two rank-one rational cases exceed the
  mixed bound below threshold.

These are finite tests. The analytic arguments are AI-generated
research drafts and await independent review. They have no Lean
certificate.
