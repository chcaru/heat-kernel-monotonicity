# Positive interpolation of central heat values

[Paper](../paper/central-heat.pdf) · [Source](../paper/central-heat.tex) · [Ball checks](../verify/check_central_heat.py)

## Statements

Let Γ be the coweight lattice modulo the coroot lattice for an
irreducible crystallographic root system. On the flat torus of the
coroot lattice, normalize the heat values at x−a for a in Γ to a
probability vector Qₜ(x). Put pₜ = Qₜ(0).

* Qₜ(x) has a unique expression as a mixture of the cyclic or
  group translates of pₜ. Off Γ every weight is strictly positive.
  Equivalently, positivity on Γ tests nonnegativity everywhere for
  a signed linear combination of these heat translates.
* The forward convolution quotient of pₜ by pₛ, 0 ≤ s < t and
  p₀ the unit mass at the origin, is an infinitely divisible
  probability measure. Each nonzero displacement has a strictly
  positive instantaneous jump rate. In dual terms, the difference
  of conditional mean spectral energies from the trivial class
  is strictly conditionally negative definite.
* On SU(n) each vector of central shifts of a heat kernel or its
  orbital mean is proportional to a flat sample vector at one
  transformed point off Γ. The transformation uses the n ordered
  zeros in a period of the [winding determinant](su-winding.md).
  Convolution by pₜ can therefore be removed from group heat with
  a strictly positive density left over.
* For consecutive central log ratios, the gradients give commuting
  Hermitian matrices. Subtract the gradients times t/π from I/n.
  The resulting matrices have trace one, sum to the identity and
  dominate (1−ρ)I/n in the positive semidefinite order. Here
  ρ = exp(−2√(3n)(coth(π²/(2t))−1)). This follows from
  [quantitative majorization](zero-contraction.md). For a central
  shift a the log ratio has gradient norm at most ρ d(I,a)/(2t)
  and absolute value at most ρ d(I,a)²/(4t). The leading constants
  as t tends to zero are sharp. The value bound carries over to
  all positive heat solutions defined for every positive time.

The midpoint comparison in Corollary 5.1 uses the **flat** ratio.
It does not establish the larger group constant in
[Price's question](https://arxiv.org/pdf/1612.07306#page=7).
The paper is analytic and awaits independent review.

## Reproduction

From the repository root, using Python 3.12, run

```
python -m pip install python-flint==0.9.0 mpmath==1.3.0
python verify/check_central_heat.py
```

All checks passed with 640-bit ball arithmetic.

| Sample | Interpolations | Jump rates | Forward steps |
| --- | ---: | ---: | ---: |
| Aₙ₋₁ for n = 2,…,12 | 110 | 330 | 44 |
| Dₙ for n = 4,…,12 | 90 | 135 | 36 |

The flat comparison uses the five values T = 24, 12, 6, 3, 1
with T = π²/t in turns. For A take the coefficient of the total
integer displacement and remove the normal Gaussian. For D separate
the even and odd totals on each of the two half-lattice translates.
The D calculation includes both cyclic centers of order four and
the Klein four group. Each nontrivial probability and rate is
bounded strictly above zero by interval linear solves. One set of
off-grid tests uses turn spacing 2⁻³². The univariate tails and the
product errors are bounded before the solves.

For SU(n), n = 2,…,6 and T = 2, 4, compare the following three
normalized vectors for a traceless set of distinct turns in each degree.

1. Evaluate the character series by Jacobi–Trudi, grouping characters
   by their central class. Use the [spectral tail](../verify/check_radial_values.py)
   before normalization.
2. Evaluate the Gaussian determinant at the nth roots of unity.
   Incorporate all windings in each residue class by dividing out
   the corresponding scalar Gaussian sum. Differentiate the same
   formula one row at a time to recover the matrices in Theorem 6.1.
3. Bracket zeros of the original determinant by [sign changes](../verify/check_zero_contraction.py).
   Evaluate the flat heat probabilities at the transformed turns.

For all 40 entries both differences from the character value contain
zero and have absolute value below 10⁻⁴⁸. All 180 matrix entries
pass the lower bound and every row and column sum encloses one.
Each of 30 nonzero shifts passes the midpoint, gradient norm and
absolute log ratio checks. These are tests of the normalizations
and inequalities at fixed inputs. The arguments in the paper cover
all points and times.
