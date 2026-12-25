# A strict mixed derivative on SU(n)

[Paper](../paper/su-mean.pdf) · [LaTeX](../paper/su-mean.tex) · [Numerical checks](../verify/audit_su_mean.py)

For **every integer n ≥ 4 and every positive time**, the law of
[Theorem 9.1](../paper/su-neighbors.pdf) satisfies **E[L₁] < 1** at
D = 1/(n−1). The proof is analytic. No numerical estimate supplies
a sign at any degree or time.

The [extension to all feet](su-feet.md) proves the corresponding
strict signs up to the symmetry midpoint, with reversal beyond it.
That extension is analytic. The first-foot result here is also
formalized.

Use the trace metric, generator Δ and inverse time T = π²/t.
Write F₁(D) for the heat kernel along the edge from the first to
the second nonidentity central vertex. The theorem says

    ∂T ∂D log F₁(1/(n−1)) = 2 (E[L₁] − 1) < 0.

The logarithmic slope tends to zero as T decreases to zero.
It is therefore strictly negative at every T > 0. This recovers
the [fixed edge theorem](su-fixed.md) and strengthens it to
monotonicity. Just before the foot, the radial derivative is
strictly positive. The radial derivative at the foot is zero.
In degree three symmetry gives equality in the mean comparison.

## How the proof works

1. Remove a linear term from the values being averaged over the
   zeros of the winding determinant. The deficit splits into two
   conditional means and the weighted sum of a periodic sequence.
2. Express each phase through a signed count of reflected intervals.
   A comparison of periodic kernels controls both phases by the
   strictly positive excess of the first center’s speed. Likelihood
   ratios and sine orthogonality give the two conditional mean signs.
3. Use the real level curve of a primitive to represent the weights
   as a positive integral. Descartes’ rule of signs counts crossings
   on horizontal lines. The resulting graph is unique in its phase
   band. At either side of the allowed strip, a contact could
   only be an exit. Both endpoints are inside.
4. The [equations of motion](su-central-order.md) order sums of
   the periodic sequence on reflected blocks. Summation by parts
   compares the weights. One comparison can reverse when there
   are no sites between labels 1 and n−2. A force bound and a
   ratio inequality for a periodic kernel control that reversal.

The result applies at the first foot. A corresponding mixed
derivative statement for higher feet is a separate question.
The [reversal of the short-time tails](su-neighbors.md) still
rules out stochastic domination by reflection.

## Reading the determinant argument

Appendix A derives the heat normalization from
[Maher, Theorem 5](https://arxiv.org/pdf/1005.4746#page=14).
It proves the zero theorem directly by Poisson summation, a maximum
over alternating tuples and induction on size. Comparing nearest lifts
with the occupancy of the product gives the terminal slopes even with
repeated turns. Appendix B proves the mixed derivative identity and
constructs the law. The sign of each weight follows from Section 6,
which uses the determinant identity and no probability assumptions.

## Formalization

[Lean 4](../lean/FirstFoot.lean) proves the strict inequality for the
Gaussian determinant law with only n ≥ 4 and T > 0 as hypotheses.
See [the theorem statements](../lean/README.md#first-foot-inequality)
and the [boundary of the formal claim](../lean/README.md#scope-boundary).
The final declaration `first_moment` states the inequality directly
as an absolutely convergent sum. The [short consumer](../lean/FirstFootStatement.lean)
spells out the unshifted expansion and the derivative at D = 1/(n−1).
The [equivalence proof](../lean/FirstFoot/EdgeScale.lean) covers any
nonzero turn-dependent scalar multiplying the coefficients.

The [normalized first coefficient](../lean/FirstFoot/MixedProfile.lean)
has the Gaussian correction and the sine denominator used in the paper.
Lean proves [the exact mixed identity](../lean/README.md#the-mixed-derivative)
for this function and strict monotonicity of its log slope in both
time conventions. This includes estimates for differentiating the
infinite lower product in time. It also proves the [large physical time
limit](../lean/README.md#the-zero-limit-and-strict-slope) directly
from the Gaussian sums. This gives a negative slope for all positive
times and a positive product of displacement and derivative near the
foot on the left. Lean also [resolves the collision](../lean/README.md#interior-values-along-a-minimal-segment)
and gives two radii arbitrarily close to one with strictly increasing
values of the winding-one determinant quotient on the same ray.
The [traceless lattice sum](../lean/README.md#from-the-winding-coefficient-to-the-traceless-lattice)
has this increase for both the given lift and its negative. Lean
proves absolute convergence, invariance under traceless shifts,
permutations and inversion, and strict minimality at both comparison
points. The identification with Riemannian heat uses Appendix A.

A separate consequence holds at every interior turn and degree n ≥ 2.
The [log slopes](../lean/FirstFoot/SlopeProfile.lean) of any two
normalized winding coefficients differ by at most
(2Tm/n) exp(−2√(3n)(coth(T/2)−1)). This controls differences across
labels. It gives no automatic sign for a single label.

Lean derives the [adjacent bilinear equation](../lean/FirstFoot/WrBilinear.lean)
from scalar heat solutions and the [coefficient identity](../lean/FirstFoot/WrBracket.lean)
from the turn variation by Jacobi's identity. It derives the
[zero dynamics](../lean/README.md#from-the-bilinear-equation-to-the-force)
from the product values and the adjacent heat equations by
[eliminating mixed derivatives](../lean/FirstFoot/JetHirota.lean).
It recovers the [initial velocities](../lean/FirstFoot/CoolInitial.lean)
from the terminal slopes using a [majorization inequality](../lean/FirstFoot/CoolMajor.lean)
for the differences of two trajectories.
It derives the reflection orders, block signs, gap and velocity
bounds and the weighted inequality. It proves the total mass
formula from the cumulative probabilities and folds the individual integrals
into the weighted inequality. [Two surviving Fourier modes](../lean/FirstFoot/DualModes.lean)
give the [small-time signs](../lean/FirstFoot/DualEarly.lean). A [compact maximum argument](../lean/FirstFoot/ParaBest.lean)
[controls their propagation](../lean/FirstFoot/ParaBound.lean)
via the bilinear equation and induction in the degree.

The [periodic kernel lemma](../lean/FirstFoot/CircleComparison.lean)
is fully verified. A real addition formula and induction by halving
the period give a strict comparison of consecutive secants for
every T > 0. For fixed ordered sites a < b < c in [0,T], write U
for the periodization of 1/(cosh x + u). The [parameter theorem](../lean/FirstFoot/CircleRatio.lean)
gives the identity

    d/du log ((U(b) − U(c))/(U(a) − U(b))) = U(a) − U(c).

The ratio is strictly increasing and strictly concave on (−1,1].
Consequently its maximum over angles occurs at θ = 0.

The [real-variable phase comparison](../lean/FirstFoot/PhaseBound.lean)
controls both unwrapped phases. Write H₀(θ) = Φ_H(c,θ) − θ and
A₀(φ) = Φ_A(c,φ) − φ, with c the first center and a the half-gap.
For any 0 < θ,φ < π the proof gives A₀(φ) ≥ 0 and

    H₀(θ)/sin θ + A₀(φ)/sin φ ≤ (2D − c′)/(2 cosh a) < 0.

It uses [ordered likelihood ratios](../lean/FirstFoot/CircleLikelihood.lean)
for the reflected translates of every positive integer power of the
logistic density. The two angles vary independently. Setting φ = π − θ
gives the [two signs](../lean/FirstFoot/PhaseSigns.lean) used for the
conditional means.

The [probability proof](../lean/FirstFoot/ConditionalMeans.lean)
constructs the three exponent laws as infinite convolutions and
proves the two strict conditional mean signs. The proof compares
likelihood ratios at label zero and uses sine orthogonality to
evaluate a restricted first moment. It also gives the stronger
[adjacent-size inequality](../lean/FirstFoot/AcrossSizes.lean)
$(Z_i+Z_{1-i})/2<c$ for every label of the next array.

The [cumulative mixture](../lean/FirstFoot/CumulativeMix.lean)
uses the [single-site vacancy probabilities](../lean/FirstFoot/Vacancy.lean).
The local probabilities enter the CDF of L₁. Only after summing
the tails does the formula involve the means of the full exponent
laws. Earlier Lean versions concerned an auxiliary mass mixture,
which has the right mean but can have a different distribution.

The [regular-part identity](../lean/FirstFoot/MinorIdentity.lean)
is derived from the adjacent minor coefficient equation. This includes
the [partial fractions](../lean/FirstFoot/LaurentPartial.lean), the
[absolute convergence](../lean/FirstFoot/LaurentRows.lean) of the
two separate row sums, and the conversion of the constant term
to [conditional moments](../lean/FirstFoot/TripleBalance.lean).

The [coefficient construction](../lean/FirstFoot/PinnedLaw.lean)
derives the cumulative mixture and constructs the integrable
probability law. In particular every integer has strictly positive
probability. The [differentiation theorem](../lean/FirstFoot/WindingDerivative.lean)
identifies the constructed CDF with the negative derivative of the
Stein tail. This uses a differentiable family of normalized series
and the [bilinear adjacent-minor identity](../lean/FirstFoot/Wronskian.lean).
The [Gaussian expansion](../lean/FirstFoot/GaussExpand.lean) now
gives this family with [local bounds](../lean/FirstFoot/GaussNormal.lean).
Its [identification with the determinant tail](../lean/FirstFoot/GaussData.lean)
includes the moving tilted mean. The [terminal slopes](../lean/FirstFoot/EndTerminal.lean)
follow from a [Gaussian limit with repeated turns](../lean/FirstFoot/EndProfile.lean)
and a [bound on whole tails](../lean/FirstFoot/EndCount.lean).
The [alternation theorem](../lean/FirstFoot/ZeroAlternate.lean) produces
the ordinary products by dividing out a full period of zeros.
[Bracketing and the period sum](../lean/FirstFoot/ZeroVelocity.lean)
supply differentiable paths. A [two-cofactor limit](../lean/FirstFoot/ZeroOrientation.lean)
settles the repeated endpoint sign. The resulting [law](../lean/FirstFoot/ZeroLaw.lean)
is unique under the determinant definition above.

## An interlacing criterion

Proposition 6.2 concerns any periodic array of simple logarithmic
radii X and its centered canonical product P. Let F be a real
Laurent series on the punctured plane, expressed in z = log w.
Assume its constant coefficient vanishes and F has the sign of P′
at every zero of P. If the maximum modulus of F on Re z = x,
divided by P(x), is o(exp(|x|)) at both ends, then

    F(z) = (1 − exp(ρ−z)) R(z)

where R is a positive canonical product with exactly one logarithmic
radius in each gap of X. The threshold is sharp. Replacing little o
by big O allows two real zeros of F in logarithmic coordinates.

The [formal sampling theorem](../lean/FirstFoot/SampleTheorem.lean)
only needs the growth test on the two trisection lines of the
first gap and all their period translates. It uses
[lower bounds](../lean/FirstFoot/SampleBound.lean) for Bernoulli
products with one distinguished factor and identifies the
[two remaining modes](../lean/FirstFoot/SampleModes.lean)
by integration over vertical periods.

For the derivative J′ in this paper, the undivided adjacent minor
gives both the signs and the growth bound. The fact that the
neighboring degrees sum to 2n forces the quotient J′/P to change
by a constant when z advances by one real period.

## A real graph in every phase band

Lemma 6.3 gives a geometric result beyond what the integral needs.
Let λ be the continuous argument of J′ used in the paper. On every
horizontal line of height θ in (0, π), the equation λ = jπ + u
has exactly one solution for each integer j and |u| < θ.
The phase increases strictly there. This includes the entire
line when θ > π/2.

In each band jπ < λ < (j+1)π, J is injective and its image meets
every horizontal line in an interval or the empty set. The proof
uses the values of Im J at the two moving boundaries. They have
opposite signs and both approach zero monotonically. Thus the
real curve in each band is a single graph over all angles.
The central graph supplies the measure in Theorem 6.1.

Lean [constructs the measure](../lean/FirstFoot/ContourMeasure.lean)
and proves its [coefficient identity](../lean/FirstFoot/ContourCoefficient.lean)
for the real graph. It [constructs and confines that graph](../lean/FirstFoot/ContourData.lean)
from an [interlacing product identity](../lean/FirstFoot/RayProduct.lean)
for the derivative. The [directional inequalities](../lean/FirstFoot/RayDirection.lean)
are proved for every band, including passage from the truncations
to the infinite product. The [normalized left bound](../lean/FirstFoot/RayBound.lean)
also gives a positive lower bound for its increments.
Lean [derives interlacing](../lean/FirstFoot/SampleMotion.lean)
from the coefficient equation, including the growth bound via the
[constant drift](../lean/FirstFoot/SampleDrift.lean). The [determinant argument](../lean/FirstFoot/DualAll.lean)
provides all three zero arrays.

## Reflected translates

Proposition 4.2 proves strict total positivity of all orders for
the sum of two reflected translates of the periodization of
`(2/(1 + cosh x))^ν`, for every real ν > 0. The differential
recurrence propagates a pattern of alternating signs from ν to
ν + 1 while controlling its size. At high powers each sign must
be supported by its own site. A minor identity then rules out
equality. Lean checks the weak order-two statement for positive
integer powers, which suffices for the phase comparison.

Run `python verify/check_reflected_kernels.py` to reproduce the
[finite example checks](../verify/check_reflected_kernels.py).
They bound all discarded images with geometric series and enclose
11,076 minors of sizes one through six using real balls. The tests
use three periods and powers 1/2, 1, 7/3 and 4.

## Two interior values

[Appendix C](../paper/su-mean.pdf) includes the passage from the raw
coefficient through the collision. Its example uses n = 4, t = 3/2
and the ray in the direction (−1, 11, −5, −5)/16 in full turns.
The heat kernel with Haar probability satisfies

| Radius | Lower bound | Upper bound |
| --- | ---: | ---: |
| 199/200 | 0.98014190 | 0.98014191 |
| 999/1000 | 0.98014772 | 0.98014773 |

Run [`python verify/check_radial_values.py`](../verify/check_radial_values.py)
to check the example independently using Schur characters on the actual
eigenvalues. The test evaluates 560 representations in ball arithmetic
and bounds the remaining series by less than 2 × 10⁻⁷⁵.

Seven further character comparisons in degrees 4 to 7 certify a
strict increase for D = 1/(n−1) − 1/10000 at radii 1 − 2 × 10⁻¹²
and 1 − 10⁻¹². With the edge value as denominator, 14 ratios from
the truncated Gaussian determinant agree with the spectral midpoints
to within 1.1 × 10⁻⁷⁴. The last step also tests the two slope bounds
and the derivative of the quotient. The Gaussian sums and finite
differences in this cross-check have no interval error guarantee.

## Reproduction and status

Run `python verify/audit_su_mean.py` from the repository root
with Python 3.12, python-flint 0.9.0 and mpmath 1.3.0. The script
uses the coefficient routines in
[audit_su_central_order.py](../verify/audit_su_central_order.py).
It compares the distribution tails, direct differentiation of
a coefficient and the decomposition in Proposition 2.1. It also
compares the weights obtained by Laurent expansion with numerical
integration on the real contour, and tests the adverse ordering
at the right endpoint in degree four. It checks the two-angle bound
on 288 pairs and compares the factor phases with Fourier sums.
It compares the cumulative mixture with the differentiated
Stein kernel at five labels and tests that the auxiliary mixture
can give a different cumulative probability. It checks seven Laurent
coefficients of the adjacent minor equation, the regular-part sum
and every adjacent pair center in one period. The checks also cover
the drift on 96 pairs of complex arguments, positive residues and
their sum, and the new phase margin and its increments. At 512 quadrature
points the code also reconstructs the phase lift from individual
factors and a quotient in the upper half-plane. It tests the sign
of the phase derivative at the 256 points above half height.
These are consistency checks
with truncated sums and numerical differentiation.

From `paper/` run `pdflatex -no-shell-escape su-mean.tex` twice.
The paper includes the arguments it needs from the winding,
neighboring determinant, central ratio and phase drafts. This
AI-generated research draft awaits independent review.
