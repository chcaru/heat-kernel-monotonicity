# Lean 4 scope and reproduction

> This is the original development library. For the release of papers 01 and 02 use [the pair build](../su-pair/lean/README.md), which also covers the orthogonal, symplectic, central transition and spin theorems.

For a short statement using only mathlib, read
[ReviewQuestions.lean](../submission/ReviewQuestions.lean).
It specifies the winding law by ordinary derivatives of scalar
Gaussian sums and of the tails in equation (6) of
[the paper](../paper/su-projections.pdf#page=3). The statements include
existence and uniqueness. Even for a *signed* summable candidate of
total mass one the rule forces positivity, finite absolute first
moment and mean below one. The [normalization](../paper/su-projections.pdf#page=50)
compares the two confluent determinants in the code and in the paper.

The second question defines the distance by integrating Frobenius
speed, and the generator by ordinary second derivatives along
exponentials for any orthonormal basis. It asks for the unique
normalized heat kernel, the degree criterion and the uniform rise.
The third statement gives equation (9) in physical time at the first
projection. The [three proofs](../submission/ReviewAnswers.lean)
apply the results below. To run the check after fetching the mathlib
cache, use `python submission/check_questions.py --fresh` from
the repository root. The driver compiles the questions with only
the pinned dependencies on `LEAN_PATH` before loading the project
to check the proofs.

For the explicit degree-four example, read the [statement](../submission/SU4/Question.lean)
and [answer](../submission/SU4/Answer.lean). Run
`python submission/check_witness.py --fresh` from the repository root.
This proves [Proposition C.7](../paper/su-projections.pdf#page=42),
including the location and motion of the minimum on the last fortieth
of the ray. The proof differentiates the Haar-normalized character series,
checks the six-row table and bounds the tail uniformly. The variable
$s$ is the fraction of the segment length. The [metric comparison](../submission/SU4/Path.lean)
gives the distance between any two points in these coordinates.

For the heat kernel result, start with
[MetricStatement.main](MetricStatement.lean). Given only $n\ge4$ and
$t>0$, it supplies the unique classical heat kernel for Haar probability
and a unit-speed minimizing segment from **each** pole along which the
kernel has strictly positive derivative on a final open subinterval.
The operator, regularity and point-source condition are expanded in
the same file under `laplacian` and `equation`. The `lengths` statement
gives the standard Riemannian distance. [KernelStatement.main](KernelStatement.lean)
gives the equivalent matrix formulation. [The construction](#the-classical-kernel-at-every-pole)
works already for $n\ge1$.

[CommonStatement.main](CommonStatement.lean) gives one segment
up to translation and one interval on which the derivative has
a positive lower bound times $e^{-(t-\tau)(n^2-1)/n}$ for **all**
$t\ge\tau$. The only inputs are $n\ge4$ and $\tau>0$.
For explicit rational turns and intervals see `schedule_geometry`
and `schedule_times` in that file. For positive mixtures the same
list works whenever the integral converges absolutely off the pole.
See [the common-interval and mixture results](#one-interval-for-a-set-of-times).

[DegreeStatement.main](DegreeStatement.lean) proves the full
equivalence at every $t>0$, $n\ge2$. For positive mixtures see
[the convergence and analyticity test](RegularityStatement.lean),
[the sharp criterion for a prescribed width](WidthStatement.lean)
and [one common segment for every positive inverse power](OrderStatement.lean).
These use the same Riemannian distance and normalization.

For the first projection, start with
[FirstFootStatement.conclusion](FirstFootStatement.lean). Given just
$n\ge4$ and $T>0$ it proves full support, normalization, absolute
integrability and $\sum_{i\in\mathbb Z} i\Pr(L_1=i)<1$. The
declarations immediately before it specify the zeros and the exact
differentiated tail defining this law. [SpectralStatement.main](SpectralStatement.lean)
gives the rise of the explicit Weyl heat series directly on
$\mathrm{SU}(n)$ in physical time. [MatrixStatement.integral](MatrixStatement.lean)
gives the length comparison with piecewise $C^1$ curves.
[GeometricStatement.main](GeometricStatement.lean) starts from
the heat equation in matrix directions and proves failure of
nonincrease for every positive time. See [the hypotheses](#the-heat-equation-in-matrix-directions)
and [scope boundary](#scope-boundary).

## Every integer label and complete turns

[IntegerStatement.lean](IntegerStatement.lean) gives the CDF directly
from the Laurent coefficients for **all** $j\in\mathbb Z$ and $n=m+1\ge2$.
It uses the same open turn $0<D<1$ and $T>0$ throughout.
[Translation by $n$ and reflection](FirstFoot/IntegerLawAll.lean) give

$$
L_{j+n}(D)\ \overset{d}=L_j(D)+m,\qquad
L_{m-j}(1-D)\ \overset{d}=m-L_j(D).
$$

For the raw determinant $F_j$, the [mixed derivative](FirstFoot/IntegerProfile.lean)
is $2(\mathbb E L_j-m(j+D)/n)$, including at $j=0$. Put $h_j=j-\mathbb E L_j$.
For every integer $p$ the [running integral](FirstFoot/IntegerContrast.lean)
satisfies the [exact comparison](FirstFoot/IntegerArc.lean)

$$
\operatorname{sgn}\left(\int_0^T(h_k-h_j)\,dt-pT\right)=\operatorname{sgn}(k-j-pn).
$$

In particular, for $k=j+1$ this integral divided by $T$ is exactly
the cyclic mass $p_j$. Each such mass lies strictly between zero
and one, and $p_{m-1-j}(1-D)=p_j(D)$. The sign comparison concerns
an integral starting at zero. It makes no sign assertion about its integrand.

Take Euclidean division $j=q_j n+r_j$, $0\le r_j\le m$.
[Subtracting the full turns](FirstFoot/IntegerTotal.lean) gives
$2\int_0^\infty (h_j-q_j)\,dt=Q_{r_j}(D)$ and hence the
[two-label formula](FirstFoot/IntegerDrift.lean)

$$
\int_0^\infty(h_k-h_j-q_k+q_j)\,dt
=\frac{r_k-r_j}{2D(1-D)}.
$$

Both formulas take independent cutoffs at zero and infinity. Their
proofs use the actual mass functions and do not assume a global sign.

## The open edge and every inner projection

[CycleStatement.lean](CycleStatement.lean) expands the CDF, the raw
heat determinant and the mean. The [projection theorem](FirstFoot/OpenClassification.lean)
uses a single law on the whole open edge. For every $1\le j<m=n-1$,
at $D=j/m$ and every $T>0$ it gives

$$
\operatorname{sgn}(\mathbb E L_j-j)
=\operatorname{sgn}(\partial_D\log F_j)
=\operatorname{sgn}(\partial_T\partial_D\log F_j)
=\operatorname{sgn}(2j-m).
$$

Here $F_j$ is the uncorrected Gaussian determinant in the normalization of
the [projection paper](../paper/su-projections.pdf).
The [heat-time theorem](FirstFoot/PhysicalTime.lean) and its expanded
statement in CycleStatement.lean also allow an arbitrary positive
factor depending on $t$. For $T=\pi^2/t$, the spatial logarithmic
slope is unchanged and its derivative in $t$ equals
$2\pi^2(j-\mathbb E L_j)/t^2$, with sign $\operatorname{sgn}(m-2j)$.
This does not require differentiating the factor. See the
[group formulas](#group-values-on-every-central-edge) below. The [law](FirstFoot/FreeIndexed.lean)
exists uniquely with all masses positive for every $m\ge1$, $j\ge1$,
and $0<D<1$. In particular the symmetric case at $D=1/2$ includes
$m=2,j=1$. At the central projection even the individual masses
are symmetric. For $m\ge1$ the derivative of the corrected slope
is $2(\mathbb E L_j-j)$ on the full open edge. The [regular-part argument](FirstFoot/MixedRegular.lean)
uses four copies of a period, so it includes a row of degree one.

### Existence from three rows at a single time

[Pinning.Window](FirstFoot/FreeWindow.lean) takes three ordered
periodic arrays and a point in a gap of the middle one. The two
outer degrees sum to twice the middle degree. For a differentiable
family satisfying the adjacent minor identity at that instant,
the negative derivatives of the pinned tails form a strictly
increasing CDF of an [integrable law](FirstFoot/FreeLaw.lean).
No terminal data on the rows are needed here.

* Interlacing gives the [two barriers](FirstFoot/FreeSides.lean)
  $\inf_i(X_i+X_{-i})/2$ and $\sup_i(X_i+X_{2-i})/2$ for the
  [real graph](FirstFoot/FreeGraph.lean). The denominator in the
  normalized phase comparison is $\sin\theta$.
* The graph gives [strict positivity](FirstFoot/FreePositive.lean)
  of each coefficient. [Dividing the minor](FirstFoot/FreeMinor.lean)
  shows that their total is strictly between zero and one.
  The complementary part is a vacancy probability.
* The tilted mean acquires a constant increment over a period.
  [Exponential tails absorb this growth](FirstFoot/FreeMoment.lean),
  which gives [absolute convergence](FirstFoot/FreeTails.lean)
  of the centered CDF. For the Gaussian rows, continuity in the
  turn fixes the [last bank's sign](FirstFoot/FreeThird.lean).
  The [shifted minor](FirstFoot/FreeGaussian.lean) then applies
  at every reference exponent.

### Time integrals and a cyclic distribution

Let $h_j=j-\mathbb E L_j$ and fix $0<D<1$. For $m\ge1$, $1\le j\le m$
the [signed identity](FirstFoot/SignedLimits.lean) gives
$2\int_0^\infty h_j\,dT=Q_j(D)$ as an improper integral with independent
cutoffs. On the strict segments the proof below gives absolute
integrability as well. At $D=1/2$ the integral is $2j-m$.
For $1\le j<k\le m$ the [running integral](FirstFoot/SignedContrast.lean)
$\int_0^T(h_k-h_j)$ is strictly positive. Its [limit](FirstFoot/SignedTotal.lean)
is $(k-j)/(2D(1-D))$, independent of $m$.

Write $a_i=\partial_D\log A_i$ for the Laurent coefficients. The masses
$p_i=(a_i-a_{i+1})/(2T)$ are positive, have period $m+1$ and
[sum to one](FirstFoot/SignedCycle.lean) over any period. They tend
to the [uniform distribution](FirstFoot/SignedStart.lean) at zero,
even if the residue and the interior turn vary with $T$.
At fixed $D$ and $T\to\infty$, $Tp_i\to1/(2D(1-D))$ for $0\le i<m$
and $T(1-p_m)\to m/(2D(1-D))$.
See the [endpoint proof](FirstFoot/SignedEnd.lean).

## Sharp left and right segments

See [both edges and the exact ranges](#both-edges-and-the-exact-ranges)
for the reflected laws, endpoint formulas and central slope.

### Every left projection

[IndexedStatement.lean](IndexedStatement.lean) restates the main result with
both sums written out. Let $m=n-1$ and $1\le j$ with $2j+2\le n$.
For every $T>0$ and $0<D\le j/m$, differentiation of the lower tail
in the [projection paper](../paper/su-projections.pdf) defines a unique
law on the integers. Every mass is positive and $\mathbb E L_j<j$.

```lean
theorem mean_lt_index {n j : ℕ} {T : ℝ}
    (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) :
    (winding hj hn ht).mean < j
```

This is the assertion at the projection. See [the indexed proof](#indexed-projections)
for the segment and the normalization. The first-foot theorem below
is the case $j=1$. The equality of the laws is `winding_one`.

## First-foot inequality

[FirstFoot.lean](FirstFoot.lean) proves **E[L₁] < 1** for the
Gaussian determinant law of the [first-foot paper](../paper/su-mean.pdf).
The theorem has just the degree and time hypotheses.

```lean
theorem mean_lt_one {n : ℕ} {T : ℝ} (hn : 4 ≤ n) (ht : 0 < T) :
    (L₁ hn ht).mean < 1
```

Use namespace `HeatKernel.FirstFoot`. The proof now includes the
[whole first segment and its sharp limits](#the-first-segment-and-its-sharp-limits).
Here are the results at the projection.

| Declaration | Content |
| --- | --- |
| `first_foot` | Existence, uniqueness, full support and the strict bound for the specified law. |
| `first_law_exists_unique`, `L₁_spec` | [The defining CDF](FirstFoot/ZeroLaw.lean) uniquely determines L₁. The definition selects the law using the CDF alone. |
| `DualHeat.lower_exists_unique`, `L₁_cdf` | For the unique ordered lower-determinant zero sequence with the prescribed sum, minus the derivative of the [Gaussian tail](FirstFoot/GaussDeform.lean) is the CDF at every label. |
| `Edge.coeff_unique`, `Edge.coeff_pos`, `Edge.h_spec` | The raw determinant defines its unshifted coefficients uniquely. Each is positive throughout 0 < D < 1. Their tilted mean is the logarithmic slope. |
| `paper_law`, `paper_cdf`, `paper_mean` | The [unshifted law](FirstFoot/EdgeLaw.lean) uses the sum over k ≤ 1 differentiated at D = 1/(n−1). It gives the same strict bound for every admissible scalar normalization. |
| `mixed_identity`, `mixed_neg`, `spatial_strictAntiOn` | The [log slope of the normalized coefficient](#the-mixed-derivative) has inverse-time derivative 2(E[L₁]−1) < 0. |
| `spatial_zero_limit`, `spatial_negative`, `profile_negative`, `profile_rise` | The [slope decreases from zero](#the-zero-limit-and-strict-slope). Just to the left of the foot the product of displacement and ordinary derivative is positive. |
| `radial_examples`, `radial_failure` | [Two interior evaluations](#interior-values-along-a-minimal-segment) give a strict rise along a minimizing ray in turn coordinates. The comparison transfers to any function satisfying the interior formula. |
| `wrapped_family`, `wrapped_increase` | The [traceless lattice formula](#from-the-winding-coefficient-to-the-traceless-lattice) increases along both orientations of the ray. All proper subsegments minimize strictly. |
| `wrapped_interval` | The derivative of this sum is positive throughout some interval $b<s<1$. The proof gives strict increase on that whole interval. |
| `first_mean_of_law`, `first_moment` | The result applies to any [integer law](FirstFoot/IntegerLaw.lean) satisfying that definition. The sum of each integer times its mass converges absolutely and is below one. |

The results with names ending in `_of_…` expose intermediate steps
of the proof. The final argument constructs all their required data.
See [the scope boundary](#scope-boundary) for the distinction between
the determinant result and its geometric application.

[`Motion.weighted_circle`](FirstFoot/CircleFold.lean) proves the
weighted inequality for the actual periodized hyperbolic kernel
given a trajectory, a logarithmic field and a point in the strip,
for **all n ≥ 4 and T > 0**. The trajectory type
[`Motion`](FirstFoot/Motion.lean) specifies strict ordering, translation
over a period, the bilateral force law, differentiability, continuity
and the data at both ends of the time interval. Neither velocity order
nor the order of the reflected centers is assumed.

| Part of the proof | What Lean checks |
| --- | --- |
| [Poisson summation](FirstFoot/DualPoisson.lean), [mixed derivatives](FirstFoot/DualDeriv.lean), [triangular transform](FirstFoot/DualDet.lean) | Convert the real determinant to its dual-frequency form with a positive scalar. |
| [Interpolation](FirstFoot/DualBasis.lean), [domination](FirstFoot/DualDominate.lean), [limiting determinant](FirstFoot/DualModes.lean), [alternation](FirstFoot/DualEarly.lean) | Isolate the two surviving modes and construct a strict alternating cycle for every sufficiently small time. |
| [Summation by parts](FirstFoot/DualVanish.lean), [prefix sums](FirstFoot/DualPrefix.lean), [nonsingularity](FirstFoot/DualPrincipal.lean), [all multiplicities](FirstFoot/DualAll.lean) | The two-site confluent alternant has full rank. The zero theorem holds for arbitrary positive multiplicity at the origin and arbitrary multiplicity at a second distinct turn. |
| [Compactness](FirstFoot/ParaCompact.lean), [maximizing tuple](FirstFoot/ParaBest.lean), [propagation](FirstFoot/ParaPropagate.lean) | A maximum principle for strict alternating cycles on a circle, including antiperiodic functions. |
| [Rescaling](FirstFoot/ParaGauge.lean), [heat equation](FirstFoot/ParaGain.lean), [bounded loss](FirstFoot/ParaBound.lean), [induction](FirstFoot/ParaSeeds.lean) | Propagate sign changes from arbitrarily small times to every positive time. |
| [Alternation](FirstFoot/ZeroAlternate.lean), [division](FirstFoot/ZeroFactor.lean), [period sum](FirstFoot/ZeroRoots.lean), [simplicity](FirstFoot/ZeroSimple.lean) | A full set of sign changes determines the product including its labeling. |
| [Bracketing](FirstFoot/ZeroLines.lean), [matching](FirstFoot/ZeroPin.lean), [velocity](FirstFoot/ZeroVelocity.lean), [origin](FirstFoot/ZeroOrigin.lean) | Construct continuously labeled differentiable paths from separately given products. |
| [Orientation](FirstFoot/ZeroOrientation.lean), [positivity](FirstFoot/ZeroWitness.lean), [law](FirstFoot/ZeroLaw.lean) | Determine the sign of all three ordinary determinants and prove uniqueness for the derivative prescription. |
| [Nearest lift](FirstFoot/EndNear.lean), [confluent limits](FirstFoot/EndAdjusted.lean), [logarithmic slopes](FirstFoot/EndSlope.lean), [terminal positions](FirstFoot/EndTerminal.lean) | Derive the terminal velocities at the two smaller sizes using Gaussian asymptotics and periodic occupation counts. |
| [Gaussian moments](FirstFoot/GaussBound.lean), [time and space](FirstFoot/GaussTime.lean), [turn](FirstFoot/GaussTurn.lean), [confluence](FirstFoot/GaussTrace.lean) | Construct the two scalar heat banks, including all endpoint derivatives and the column replacement at the middle size. |
| [Elimination](FirstFoot/GaussLower.lean), [Laplace expansion](FirstFoot/GaussExpand.lean), [coefficients](FirstFoot/GaussCoeff.lean) | Both ray signs of a single Laurent series, uniqueness of each coefficient and its dependence on the turn. |
| [Normalization](FirstFoot/GaussNormal.lean), [Stein tail](FirstFoot/GaussDeform.lean), [assembly](FirstFoot/GaussData.lean) | Construct the deformation with summable local derivative bounds and eliminate the arbitrary working tilt. |
| [Cramer](FirstFoot/WrTable.lean), [Plücker](FirstFoot/WrPlucker.lean), [Jacobi](FirstFoot/WrJacobi.lean) | Two polynomial identities, including at singular matrices. |
| [Moving points](FirstFoot/WrMoving.lean), [sheets](FirstFoot/WrSheet.lean), [row rules](FirstFoot/WrRules.lean), [bilinear equation](FirstFoot/WrBilinear.lean) | Spatial and time derivatives for arbitrary lists of orders. Consecutive lists yield both orientations of the bilinear equation. |
| [Turn](FirstFoot/WrTurn.lean), [bracket](FirstFoot/WrBracket.lean), [products](FirstFoot/WrProducts.lean), [assembly](FirstFoot/WrData.lean) | The three determinants give the full coefficient equation and a strictly positive multiplier. |
| [Paired stiffness](FirstFoot/CoolStiff.lean), [comparison](FirstFoot/CoolCompare.lean), [majorization](FirstFoot/CoolMajor.lean), [terminal data](FirstFoot/CoolUnique.lean) | Quantitative comparison of any two ordered trajectories, for every subset size and any two positive times. Equal terminal data give identical rows. |
| [Equal spacing](FirstFoot/CoolLine.lean), [displacement](FirstFoot/CoolCenter.lean), [velocity](FirstFoot/CoolInitial.lean), [assembly](FirstFoot/CoolData.lean) | Derive the initial velocities and their continuity from the terminal slopes. |
| [Jets](FirstFoot/Jet.lean), [elimination](FirstFoot/JetHirota.lean), [acceleration](FirstFoot/JetMotion.lean) | The adjacent bilinear heat equation gives both zero laws by two spatial differentiations and elimination of the mixed derivatives. |
| [Single factor](FirstFoot/JetAtom.lean), [truncations](FirstFoot/JetWindow.lean), [moments](FirstFoot/JetRoot.lean), [fields](FirstFoot/JetFields.lean) | The first and third logarithmic derivatives at a zero after removing its linear factor give the correction and the full force. |
| [Product values](FirstFoot/JetExpansion.lean), [equation](FirstFoot/JetSheet.lean), [adjacent pairs](FirstFoot/JetNeighbors.lean), [triple](FirstFoot/JetTriple.lean) | Derive the three trajectories and the two velocity comparisons. |
| [Largest violation](FirstFoot/FamilyBarrier.lean), [reflected forces](FirstFoot/FoldForce.lean), [folds](FirstFoot/AllFolds.lean) | An order violation of largest size has nonnegative acceleration. A maximum principle on the half line rules it out. One formula covers every reflection center from −1/2 through (n−2)/2. |
| [Periodization](FirstFoot/Periodize.lean), [block cancellation](FirstFoot/FieldBlocks.lean), [residual](FirstFoot/Ordered.lean) | Regrouping by residue class, cancellation of internal forces, the two families of block signs and the outer-gap order. |
| [Tails](FirstFoot/ForceTail.lean), [acceleration](FirstFoot/Acceleration.lean), [gap bounds](FirstFoot/GapLength.lean) | A telescoping bound of 13 n f(L)/40 for the exterior forces. L > S forces n = 4. In degree four L ≤ 9S/8 and L ≤ S + log(13/9). |
| [First hitting time](FirstFoot/Stopping.lean), [velocity](FirstFoot/FourVelocity.lean), [pair](FirstFoot/FourPair.lean) | The lower bound for b₁ and upper bound for b₀ + b₃. Stopping at the first crossing avoids a separate velocity-order theorem. |
| [Hyperbolic estimates](FirstFoot/Hyperbolic.lean), [line kernel](FirstFoot/KernelRatio.lean), [pointwise sign](FirstFoot/Pointwise.lean) | The ratio estimate on the line, the quantitative margin and the full cost when the pair of weights reverses. |
| [Hyperbolic series](FirstFoot/CircleSeries.lean), [addition formula](FirstFoot/CircleAddition.lean), [mixed product](FirstFoot/CircleMixed.lean), [square](FirstFoot/CircleSquare.lean) | Absolute convergence, the constant product and doubling the period. |
| [Secants](FirstFoot/CircleSecant.lean), [large periods](FirstFoot/CircleLarge.lean), [factors](FirstFoot/CircleFactors.lean), [transfer](FirstFoot/CircleTransfer.lean), [descent](FirstFoot/CircleDescent.lean) | A rational identity for paired images starts the induction. An exact formula for secants propagates strict comparison from period 4T to 2T. |
| [Comparison](FirstFoot/CircleComparison.lean), [parameter derivative](FirstFoot/CircleParameter.lean), [variation of the ratio](FirstFoot/CircleRatio.lean) | Both periodizations strictly decrease. The ratio is strictly smaller than its line bound. As a function of the cosine parameter, it is strictly increasing and strictly concave, with a logarithmic derivative independent of the middle site. |
| [Separation](FirstFoot/Separation.lean), [force control](FirstFoot/ForceControl.lean), [strictness](FirstFoot/StrictCenters.lean), [speed](FirstFoot/FirstSpeed.lean) | A scalar [no-contact argument](FirstFoot/NoContact.lean) makes the first reflected acceleration positive, hence c′ > 2/(n−1). |
| [Kernel shape](FirstFoot/CircleShape.lean), [recurrence](FirstFoot/CircleRecurrence.lean), [decay](FirstFoot/CircleDecay.lean), [likelihood ratios](FirstFoot/CircleLikelihood.lean) | Ratios of kernel values decrease strictly in the cosine parameter for ordered sites. The sum of two reflected translates is totally positive of order two for every positive integer power of the logistic density. |
| [Boundary kernels](FirstFoot/CircleBoundary.lean), [comparison](FirstFoot/CircleSign.lean), [counts](FirstFoot/Counts.lean), [folded integrals](FirstFoot/CountIntegral.lean) | Transfer from a boundary derivative to integrals against two independently chosen interior kernels. The proof includes the singular lower boundary and intervals crossing a period boundary. |
| [Endpoint terms](FirstFoot/NormalValues.lean), [normal integral](FirstFoot/BoundaryNormal.lean), [two-angle bound](FirstFoot/PhaseBound.lean) | The normal integral is twice the negative of the first center’s speed excess. This gives a quantitative bound for the two phases. |
| [Symmetry](FirstFoot/Reciprocal.lean), [single factor](FirstFoot/PhaseAtom.lean), [product](FirstFoot/ProductPhase.lean), [signs](FirstFoot/PhaseSigns.lean) | The smaller array is reciprocal. The centered phase integral equals the absolutely convergent sum of the arguments of its factors. Both required angles lie strictly between −θ and 0. |
| [Sine series](FirstFoot/SineSeries.lean), [orthogonality](FirstFoot/Orthogonal.lean), [moment](FirstFoot/SineSign.lean), [transfer](FirstFoot/Restricted.lean) | Pairing the sine series with the derivative of a symmetric characteristic function gives the first moment at zero total. A likelihood ratio comparison at label zero transfers the strict sign. |
| [Convolution](FirstFoot/Convolution.lean), [minors](FirstFoot/Minor.lean), [order](FirstFoot/Likelihood.lean) | Reindexing the absolutely convergent sums, the two by two minor formula, preservation of likelihood ratio order and closure under convolution. |
| [Partial sums](FirstFoot/PartialLaw.lean), [limits](FirstFoot/LimitLaw.lean), [infinite laws](FirstFoot/InfiniteLaw.lean) | A summable sequence of first absolute moments gives an infinite convolution with the correct total mass, first moment and comparison law. |
| [Polar form](FirstFoot/Polar.lean), [limits](FirstFoot/InfinitePolar.lean), [derivative](FirstFoot/DecreasingSymbol.lean), [reference law](FirstFoot/Reference.lean) | The limiting transform has strictly positive radius. The derivative of the symmetric transform is strictly negative on (0,π). |
| [Bernoulli](FirstFoot/LinearFactor.lean), [geometric](FirstFoot/GeometricFactor.lean), [products](FirstFoot/ArrayLaw.lean), [tilts](FirstFoot/TiltLaw.lean) | Probability laws, phases and likelihood comparisons for the paired factors, including the mean formula at every real tilt. |
| [Pair at a maximum](FirstFoot/MaxPair.lean), [speed](FirstFoot/SpeedBarrier.lean), [adjacent sizes](FirstFoot/AcrossSizes.lean), [conditional means](FirstFoot/ConditionalMeans.lean) | Every reflected center in the next array lies strictly below the first center. The law conditioned on zero total has the two claimed strict mean signs. |
| [Deleting a factor](FirstFoot/OmitFactor.lean), [two tails](FirstFoot/TwoTails.lean), [vacancies](FirstFoot/Vacancy.lean) | Summing the centered single-site vacancy probabilities gives the conditional mean of the centered H exponent. |
| [Cumulative probabilities](FirstFoot/CumulativeMix.lean), [folding](FirstFoot/CircleFold.lean), [integrals](FirstFoot/ArcWeights.lean) | Derivation of the total weight from the cumulative mixture and interchange of summation and integration from the individual coefficient formulas. |
| [Signed series](FirstFoot/LaurentBasic.lean), [geometric factors](FirstFoot/LaurentPowers.lean), [recurrence](FirstFoot/LaurentStep.lean), [partial fractions](FirstFoot/LaurentPartial.lean) | A one-step recurrence for geometric coefficients proves the distinct-factor identity away from the constant term. The diagonal identity cancels the derivative. |
| [Convergence](FirstFoot/LaurentFamily.lean), [pairing](FirstFoot/LaurentPair.lean), [row sums](FirstFoot/LaurentRows.lean), [balance](FirstFoot/LaurentBalance.lean) | Absolute convergence before separating the two row sums. The sum of regular parts follows from a coefficient identity. |
| [Marked factors](FirstFoot/LaurentMarked.lean), [zero total](FirstFoot/TripleBalance.lean), [adjacent minor](FirstFoot/MinorIdentity.lean) | Exact evaluation of the signed Bernoulli and geometric terms. The scalar η is positive and the two expressions for the total weight agree. |
| [Division](FirstFoot/LaurentCut.lean), [vacancy](FirstFoot/LaurentVacancy.lean), [pinned coefficients](FirstFoot/Pinned.lean) | The bounded coefficient test uses opposite series on the two sides of the annulus and applies also at radius one. It recovers the cumulative mixture from the adjacent minor. |
| [Two deletions](FirstFoot/TwoFactors.lean), [strict order](FirstFoot/PinnedOrder.lean), [first moment](FirstFoot/TiltCost.lean), [construction](FirstFoot/PinnedLaw.lean) | A comparison after deleting two factors makes the CDF strictly increasing. Summability of the centered tails produces a probability law with a finite first absolute moment and positive mass at every integer. |
| [Series at the two signs](FirstFoot/LaurentSigns.lean), [logarithmic derivative](FirstFoot/LaurentLog.lean), [reciprocal](FirstFoot/LaurentInverse.lean) | The signed product times its geometric reciprocal has just one coefficient, strictly positive. This proves division in the chosen annulus. |
| [Changes of tilt](FirstFoot/LaurentTilt.lean), [negative arguments](FirstFoot/LaurentAt.lean), [pinning](FirstFoot/LaurentZero.lean) | Tilting the arrays before or after passing to the infinite convolution gives the same normalized law. The smaller product vanishes at each of its stated zeros. |
| [Parameter derivative](FirstFoot/Deformation.lean), [Stein tail](FirstFoot/SteinTail.lean), [CDF](FirstFoot/WindingDerivative.lean) | Termwise differentiation, the derivative of the tilted mean at each pinned site and both forms of the differentiated tail. |
| [Products](FirstFoot/SampleEntire.lean), [lower bounds](FirstFoot/SampleBound.lean), [zeros](FirstFoot/SampleZeros.lean), [simple zeros](FirstFoot/SampleSimple.lean) | The bilateral Bernoulli series is entire in logarithmic coordinates. It vanishes simply at the prescribed negative radii and nowhere else. |
| [Division](FirstFoot/SampleDivide.lean), [vertical integrals](FirstFoot/SampleVertical.lean), [two modes](FirstFoot/SampleModes.lean), [normalization](FirstFoot/SampleNormalize.lean) | Filling simple zeros by the derivative ratio gives an entire periodic quotient. The two remaining modes and the missing constant coefficient determine the required product. |
| [Real comparison](FirstFoot/SampleCompare.lean), [test lines](FirstFoot/SampleLines.lean), [growth](FirstFoot/SampleGrowth.lean), [sampling](FirstFoot/SampleTheorem.lean) | Two families of vertical lines suffice for the growth test. The sample signs yield an interlacing array and the exact coefficient identity. |
| [Multiplier](FirstFoot/SamplePeriod.lean), [drift](FirstFoot/SampleDrift.lean), [linear growth](FirstFoot/SampleLinear.lean), [coefficient equation](FirstFoot/SampleCoefficient.lean), [assembly](FirstFoot/SampleMotion.lean) | When the two adjacent sizes sum to twice the central size, the bilinear equation gives the signs and growth needed for sampling. |
| [Alternating signs](FirstFoot/RayVariation.lean), [winding](FirstFoot/RayWinding.lean), [projection](FirstFoot/RayProjection.lean), [finite expansions](FirstFoot/RayLaurent.lean) | A Descartes bound by the mean value theorem, with no reverse crossing for each level jπ+u where the absolute value of u is less than θ. |
| [Product laws](FirstFoot/RayBits.lean), [signs](FirstFoot/RayWindow.lean), [truncation](FirstFoot/RayDirection.lean), [boundary data](FirstFoot/RayProduct.lean) | Passage to the infinite lift, its range and the two regular boundary sectors next to the selected zero. |
| [Interlacing](FirstFoot/RayOrder.lean), [mass](FirstFoot/RayMass.lean), [left](FirstFoot/RayBound.lean), [right](FirstFoot/RayRight.lean), [assembly](FirstFoot/RayData.lean) | Both normalized phase inequalities from the trajectory and the ordering of the two sets of radii. |
| [Ray cuts](FirstFoot/ContourRay.lean), [minimum](FirstFoot/ContourMinimum.lean), [increase](FirstFoot/ContourIncrease.lean), [band](FirstFoot/ContourBand.lean) | A phase inequality forces unique continuous cuts. Their primitive values have opposite signs. The central real level meets each horizontal line once. |
| [Upper endpoint](FirstFoot/ContourAnchor.lean), [side crossings](FirstFoot/ContourExit.lean), [lower endpoint](FirstFoot/ContourClosed.lean), [single factor](FirstFoot/ContourSides.lean), [assembly](FirstFoot/ContourData.lean) | Confinement, both endpoint limits and construction of the continuous graph. |
| [Analytic series](FirstFoot/ContourAnalytic.lean), [potential](FirstFoot/ContourPotential.lean), [implicit differentiation](FirstFoot/ContourImplicit.lean) | The deformation coefficients determine the entire function and its primitive. A continuous regular graph on the real level is differentiable. |
| [Primitive](FirstFoot/ContourPlane.lean), [logistic factor](FirstFoot/ContourPole.lean), [integration](FirstFoot/ContourCalculus.lean), [density](FirstFoot/ContourGraph.lean) | Positivity of the density and integrability up to both endpoints. |
| [Boundary shifts](FirstFoot/ContourShift.lean), [measure](FirstFoot/ContourMeasure.lean), [Fourier series](FirstFoot/ContourSeries.lean), [linear factor](FirstFoot/ContourFactor.lean), [coefficient](FirstFoot/ContourCoefficient.lean) | Construction of a common measure for the weights. Its integral against each line kernel equals the prescribed Laurent coefficient. |
| [Integer laws](FirstFoot/IntegerLaw.lean), [mixture](FirstFoot/Mixture.lean), [reduction](FirstFoot/Reduction.lean), [assembly](FirstFoot/FromMotion.lean) | The two-sided tail identity, interchange of sums in the mixture, the adjacent-size algebra, the deficit split, integration of the weighted inequality and strictness. |

### The first segment and its sharp limits

Write $m=n-1$ and $0<D\le 1/m$. The first edge joins central
vertices 1 and 2. The perpendicular projection from the origin
has coordinate $1/m$. The [combined paper](../paper/su-projections.pdf)
uses all consecutive edges. This section describes the $j=1$ case
of the formal proof, with the full turn interval.

The [turn parameter](FirstFoot/Motion.lean) stays fixed along the
motion. The initial velocity of zero $i$ is $(2i+1+2D)/n$. At
infinite inverse time the last of the $n$ terminal slopes is $1+2D$
and the others are one. The smaller row has all terminal slopes one.
Two uses of the projection require care in this extension.

* The [first speed](FirstFoot/FirstSpeed.lean) at the initial endpoint
  is now bounded **below** by $2D$. The [strip estimate](FirstFoot/RayCenters.lean)
  still uses the upper bound $T/m$ on the lower pair centers.
* The [adjacent-size identity](FirstFoot/FromMotion.lean) acquires
  a subtraction of $(1-mD)/n$ at every label. Nonnegative contour
  weights carry this favorable term through the summation.
  [Integrability](FirstFoot/PinnedLaw.lean) uses their finite total mass.

The [derivative of the printed tail](FirstFoot/EdgeScale.lean) at
$D$ agrees with the derivative at zero displacement. Write $F$ for
the [Gaussian and sine normalized coefficient](FirstFoot/MixedProfile.lean).
Set $G(T,D)=\exp(Tm(D-1/m)^2/(m+1))F(T,D)$ and
$U=\partial_D\log G$. The first derivative of the quadratic
correction vanishes at the projection. At every interior turn it
combines with the original Gaussian to give the term $2TD$ in $U$.
Thus $U_T=2(\mathbb E L_1-1)$ on the segment.

| Declaration | What follows |
| --- | --- |
| `first_segment`, `segment_paper_mean` | The unique distribution from the differentiated CDF has full support and mean below one. |
| `L₁At_projection` | The law at $1/m$ is exactly `L₁`. |
| `segment_mixed`, `segment_slope_neg` | The mixed identity and the strict sign hold also at the right endpoint. |
| `segment_integral`, `segment_slope_range` | The deficit is integrable. The slope takes every value in $(-Q(D),0)$ exactly once. |
| `segment_ratio`, `segment_ratio_range` | For $0<a<b\le 1/m$, $G(T,b)/G(T,a)$ takes every value in $(B(b)/B(a),1)$ exactly once, in decreasing order. |

Here $B(D)=D^{m-1}(1-D)/\sin^m(\pi D)$ and
$Q(D)=m\pi\cot(\pi D)-(m-1)/D+1/(1-D)$. Twice the integral of
$1-\mathbb E L_1(T,D)$ over positive $T$ equals $Q(D)$.
[The standalone statements](FirstFootStatement.lean) expand the
moment sum, the correction and both bounds.

#### Extracting the first winding with real tilts

The formal proof uses a different calculation from the alternating
polynomials in the combined paper. It proves both slope limits at
**every** $0<D<1$ for $m\ge 1$. Here is how the limit at infinity
is obtained. Let $A_k$ be the positive raw coefficients of
[the determinant](FirstFoot/EdgeCoeff.lean), put $d=m-1$ and form

$$
 Z_v=\sum_{k\in\mathbb Z} e^{(D^2+kv)T} A_k.
$$

1. For $1/2\le v<1$ and $D<v$, keep lifts 0 and 1 at the
   repeated turn and lift 0 at $D$. The [gap estimate](FirstFoot/SharpNearest.lean)
   controls every discarded term after multiplication by
   $e^{(1-v)T}$ and any fixed power of $T$. A [two-term expansion](FirstFoot/SharpScale.lean)
   keeps the factor $T^d$.
2. [Triangular elimination](FirstFoot/SharpPivots.lean) puts
   factorials on the diagonal. Only the largest repeated derivative
   contributes at the next scale. Just [two cofactors](FirstFoot/SharpTrace.lean)
   of the [bordered determinant](FirstFoot/SharpBorder.lean) survive.
   Their difference gives $D^d-D^{d+1}$. The same argument with
   the [differentiated first row](FirstFoot/SharpTangent.lean)
   gives its derivative.
3. Put $c=(1-D)/4$. The difference $Z_{1-c}-Z_{1-2c}$ cancels the
   entire winding-zero contribution. Multiply by $e^{cT}T^{-d}$.
   For the [differentiated contrast](FirstFoot/SharpTilt.lean),
   subtract the first compensated score times the original contrast.
   The winding-one term then cancels too. At nonzero $k$ the difference
   of the raw log derivatives has [absolute value at most](FirstFoot/SharpSpread.lean)
   $6T|k|$. For $T\ge 1$ this also bounds the constant mark 1.
4. After removing winding one, either contrast, scaled by $e^{cT}$,
   has absolute value bounded by
   $(48/c)e^{-cT/4}(Z_D+Z_{1-c/4})$. This [comparison](FirstFoot/SharpBound.lean)
   uses positivity on the entire lattice. Both bounding sums have
   [finite limits](FirstFoot/SharpRemainder.lean). The surviving
   [leading term](FirstFoot/SharpModel.lean) is

$$
 \lim_{T\to\infty} T^{-d}e^{(1+D^2)T}A_1
  = 2^d\left(\prod_{i=0}^{d-1} i!\right)D^d(1-D).
$$

The [score limit](FirstFoot/SharpLimit.lean) is proved with the
differentiated estimate, so no interchange of differentiation and
a pointwise limit is needed. The sine denominator gives $U\to -Q$.
The [integral](FirstFoot/SharpIntegral.lean) follows by applying
the fundamental theorem to $-U/2$, continuously extended at zero.
At the opposite end, [compactness and monotonicity](FirstFoot/SharpCompact.lean)
make convergence of the slope to zero uniform on $[a,b]$.
The mean value theorem gives the ratio limit 1, and
[continuity](FirstFoot/SharpRange.lean) gives attainment of the open ranges.

### Scope of the phase theorem

[`Motion.angles`](FirstFoot/PhaseSigns.lean) is a separate theorem.
It takes the first-foot `Motion`, a smaller `Trajectory` of any
degree at least three with all terminal slopes equal to one, the
signed Bose field, the adjacent velocity identity, and the two-sided
series for the tilted means. Neither fold nor the reciprocal symmetry
of the smaller array is an input. The phases are real, unwrapped
arguments defined by integrals. [`OrderedLift.phase_sum`](FirstFoot/ProductPhase.lean)
identifies them with explicit sums of single-factor arguments.
The application constructs the arrays and products from cyclic sign changes.

### The probability argument

[`Motion.conditional_signs`](FirstFoot/ConditionalMeans.lean)
constructs the three independent laws from ordered zero arrays.
It centers the exponents at 1, 1 and −1, so the conditioning event
becomes a zero total. The conditional H and V laws shift the
corresponding marginal back by 1. The proof gives

```
(M.triple Y Z ht).conditionalH.mean < 1 ∧ 1 < (M.triple Y Z ht).conditionalV.mean
```

The inputs are the smaller trajectory with flat terminal slopes,
the first-foot motion and the next trajectory, together with the two
adjacent velocity equations and their signed fields. No phase sign,
probability limit or conditional mean inequality is assumed.

### Cumulative probabilities and means

At each label j, the formula proved in [`MinorIdentity.cdf`](FirstFoot/Pinned.lean)
has the form of
the cumulative mixture in Section 9 of the [neighboring determinant
paper](../paper/su-neighbors.pdf).

```
Pr(L₁ ≤ j) = η eⱼ + ∑ᵢ dᵢ / (1 + exp(Xᵢ − Yⱼ)).
```

Here eⱼ is the probability of a vacancy at j conditional on zero
total. It is computed by removing the j-th factor from H. The bit
is zero for a vacancy on the right and takes a negative step for a
vacancy on the left. Summing the centered probabilities gives the
conditional mean. The analogous sum for the logistic fraction gives
the tilted mean. Absolute convergence is proved before exchanging
the two series.

The earlier `mean_lt_one_of_arc` and `mean_lt_one_of_analytic_data`
apply to an auxiliary mixture of exponent laws. In earlier versions
the documentation identified this auxiliary law with L₁. These laws
agree in mean but their cumulative probabilities need not agree.
The product theorem uses the cumulative probabilities directly.

### Constant terms

[`Motion.MinorIdentity`](FirstFoot/MinorIdentity.lean) takes
a real sequence B with zero constant term and a summable first
absolute moment, a positive scalar a and the coefficient equation

```
Q = P + E B + U B.
```

Here E multiplies each Laurent coefficient by its integer label and U
is the sum of the individual geometric series at the negative tilt.
P is the signed Bernoulli product normalized to constant term one.
Q is a times the total law of the three centered exponents. Section 2
of the paper calls the last series Q_* after the change of variable
w = −exp(c) z. The Lean proof defines each weight by applying the
individual constant-term test to B. It derives η, the total weight,
and the regular-part sum from the coefficient equation. The proof uses
only absolutely summable real series, including the rearrangement
of both off-diagonal row sums.

### The constructed law

For the signed series P and B above and any label j write
y = exp(c − Yⱼ), where c is the center of the first gap in X.
Let h be the mean of the centered bits of X at tilt Yⱼ. The
[coefficient formula](FirstFoot/Pinned.lean) for the cumulative
probability at j uses the sequence

```
N(k) = P(k) + (k − h) B(k).
```

If y ≤ 1 it sums N(k)(−y)^(−k) for k ≤ 0.
If y > 1 it takes the negative of the sum for k > 0.
Both tests have coefficients of absolute value at most one.
Each test applied to (1 + y z) times a summable series gives the
constant coefficient of the series. This recovers the single-site
formula above, proves strict increase and constructs the law
without assuming either the CDF or the existence of a random variable.

### From the bilinear identity to the defining derivative

The [main theorem](FirstFoot.lean) takes a differentiable
[deformation](FirstFoot/Deformation.lean) of P. Its parameter is the
increment in D, with the coefficient tilt c held fixed. The constant
term stays one. At every fixed real tilt there is a summable local
bound for the coefficient derivatives and their first moments.
B is the derivative at increment zero. The intermediate result
[`Motion.AdjacentMinor`](FirstFoot/Wronskian.lean) is the equation

```
P² + P (E B) − (E P) B = b H V,       b > 0.
```

Products denote bilateral convolution. H and V here are the
centered laws at the positive tilt. The proof derives the divided
equation for Q above. It evaluates the undivided equation at the
negative zeros of H to show that the spatially tilted mean of
P has derivative −1 there. It then proves the existence of a
law p with **positive mass at every integer** and

```
HasDerivAt (M.steinAt Y ht A j) (−p.cdf j) 0     for every j
p.mean < 1.
```

[`stein_formula`](FirstFoot/SteinTail.lean) expands the Stein tail into
the truncated sum of Section 1 of the paper, in centered coordinates.
The theorem supplies the pinning derivative, the cumulative mixture
and all three auxiliary mean comparisons.

### From the bilinear identity to interlacing

[`Sampling.interlacing`](FirstFoot/SampleMotion.lean) takes the
coefficient identity, its positive scalar, the normalized
deformation and the degree relation m+r = 2n. It supplies the
second array and the product identity for F = J′.

For the [general sampling theorem](FirstFoot/SampleTheorem.lean),
suppose F is entire and periodic in the imaginary direction, real
on both horizontal boundaries, with zero constant coefficient.
Write P for the positive product of X, normalized at c. Require
F P′ > 0 at each zero of P on the upper boundary. It suffices
to test the little-o growth condition of Proposition 6.2 on
the two trisection lines of the first gap and all their translates
by the real period.

The product P F crosses upwards at both ends of every gap.
Select a zero of F inside each one. The [product of these zeros](FirstFoot/SampleSimple.lean)
has only simple zeros. Divide it out and integrate each mode
over an imaginary period. The integral is independent of the
vertical line. At least one trisection line per gap stays uniformly
away from all selected zeros. Comparing logarithmic derivatives
on the real axis by [occupation means](FirstFoot/SampleMean.lean)
and estimating on these lines eliminates every mode except 0
and −1. The missing constant coefficient of F and the initial
sample give the exact normalization.

In the application the [adjacent equation](FirstFoot/SampleBilinear.lean)
also proves the growth bound. The change in the quotient over
a real period is affine after accounting for its multiplier.
Its imaginary periodicity makes the slope vanish, and the
resulting constant drift gives a linear bound in the number
of periods.

### From a product identity to directed rays

Write Uᵢ for a logarithmic radius between Xᵢ₋₁ and Xᵢ.
There is no periodicity requirement on U. Let p be the law at
tilt c of the sum of the two Bernoulli tails with those radii.
The derived identity [`Splits`](FirstFoot/RayProduct.lean) specifies, up to
a positive scalar, the following Laurent coefficients of F = J′
in the variable exp(z−c).

```
p(k) − (p(0)/p(1)) p(k+1)
```

This ratio forces the central coefficient to vanish. The same
normalization on each truncation gives opposite coefficient signs
on the two sides of zero by two-row minors. Lean proves the
[variation bound](FirstFoot/RayVariation.lean) for exponential sums
by induction on the number of sign changes. It applies that bound
to rotated projections of each truncated product. At every height
0 < θ < π there can be no downward crossing of a level jπ+u with
−θ < u < θ. The statement [passes to the infinite lift](FirstFoot/RayDirection.lean)
for every integer j. This proof only requires a pointwise limit.

At the left side q = (X₋₁ + X₀)/2, the integral of the signed count
over [0,T] is at most −T/(n−1). The [pair envelope](FirstFoot/RayCenters.lean)
proves this without assuming the sum of the radii. The excess of
θ/2 over the argument of A at q, divided by sin θ, is at least
T K(T)/(2(n−1)), where K is the periodic kernel for that angle.
The [same bound on increments](FirstFoot/RayBound.lean) uses the
difference of the two kernels. At X₁ each reflected pair has the
required sign. Strict interlacing then gives the two side inequalities
for the derivative.

### Constructing the graph and the measure

Write F = J′. With the sign convention for B above, F on the
vertical line through c is the negative of the Fourier series of
B(k)(−1)ᵏ. The formal proof defines J by dividing the nonconstant
coefficients by k and setting the constant term to zero.
The proof constructs a real continuous function x on [0, π] such that
X₀ < x(π) < X₁ and, throughout the interior,

```
(X₋₁ + X₀)/2 ≤ x(θ) ≤ X₁,    Im J(z) = 0,    Im F(z) > 0,    z = x(θ) + iθ.
```

The [derived phase data](FirstFoot/RayData.lean) for F give a continuous
lift of its argument with values below zero and above π on each
horizontal line. The directional inequalities exclude downward
crossings of u and π+u for |u| < θ. The remaining data locate the
two endpoint zeros and bound the normalized phase contributions
on both sides. The proof constructs the two phase cuts without
assuming their differentiability. A horizontal minimum increases
with height, and so does the corresponding minimum for −J. The
real branch between them cannot enter through either side.
Confinement follows from the upper endpoint alone. Rolle's theorem
then gives the lower endpoint.

Lean proves differentiability in the interior and constructs the
measure with density sin(θ) |F(z)|² / (2π Im F(z)) against dθ.
It proves the coefficient equation for every label. No endpoint
slope or integral identity is assumed. In particular, the proof
of integrability uses the nonnegative derivative of a continuous
primitive on the closed interval.

### The Gaussian determinant and the winding origin

For each sign σ the scalar columns are obtained by taking endpoint
derivatives of the moments

    ∑ⱼ (−1)^(σj) (j+y)^k exp(−T(j+y)²+(j+y)x).

The [Gaussian bound](FirstFoot/GaussBound.lean) controls all moments
locally uniformly. A joint derivative in time and space gives the
equation even along a path differentiable at only the chosen time.
Raising the endpoint derivative replaces Mₖ by
k Mₖ₋₁ − 2T Mₖ₊₁ + x Mₖ. The x term contributes only lower columns
of the same confluent block and drops out of the determinant.

Take m copies at zero and r copies at the moving endpoint D. With
[coefficients](FirstFoot/GaussCoeff.lean) C and tilt c = 0 the raw
determinant has the expansion

    exp((rD+1)x) ∑ⱼ Cⱼ(D) exp(jx).

The proof identifies the coefficients uniquely by the real values.
It uses no sine denominator. For the middle size r = 1 and σ = m,
Cⱼ is proportional to Aⱼ₊₁ in the paper. The omitted scalar cancels
in the ratio at every nearby D. The [defining tail](FirstFoot/GaussDeform.lean)
uses the weights Cⱼ exp(jx)/C₀ at a fixed zero position x
of the smaller row. The cutoff is j ≤ 0. The derivative
is taken with respect to the displacement from the chosen D. The
[identification](FirstFoot/GaussData.lean) is an equality of functions
before differentiation, so it also tracks the moving tilted mean.

The [unshifted coefficients](FirstFoot/EdgeCoeff.lean) are also
characterized by the original Laurent expansion with power k. The
[positivity argument](FirstFoot/EdgePositive.lean) uses full support
of the two-sided Bernoulli product and continuation with respect
to the turn. The [original tail](FirstFoot/EdgeTail.lean) has an
[absolutely convergent series](FirstFoot/EdgeIndex.lean). Lean
[transfers the derivative](FirstFoot/EdgeScale.lean) between the two
indexings at the actual foot and proves invariance under arbitrary
nonzero scalar factors that may depend on the turn.

### From scalar heat solutions to both determinant identities

[Wronskians.Data](FirstFoot/WrData.lean) uses two lists of m+2
scalar backward heat solutions. The lists correspond to the two
real rays. The last m columns are common to the three sizes.
The column before those m is the turn column and the first one
its derivative. Derivative orders also run in reverse, so reversing
both lists leaves the determinant unchanged.

For any minor let Sⱼ denote the sum over increasing one row order
by j. [Multilinear differentiation](FirstFoot/WrOrders.lean)
along a moving point of speed v gives −S₂ + v S₁. The two operators
commute. The proof builds spatial derivatives through order four,
then uses the duplicate rows of consecutive lists to reduce the
bilinear equation to a three-term Plücker identity.

On the ray with H and V positive, write A for the middle determinant
and R for the determinant with the turn column replaced by its
derivative. [Jacobi's identity](FirstFoot/WrMinor.lean) gives

    A R′ − A′ R = H V.

A prime denotes a spatial derivative. In the coordinates of the
normalized series, A = a exp((D+1)x) P. The derivative of a cancels
in this expression and the derivative of the exponential gives
the P² term. The positive multiplier is the product of the two
ordinary ray scalars divided by a². Equality on the real line gives
[equality of every coefficient](FirstFoot/WrScores.lean) by analytic
continuation and Fourier orthogonality. No division by a minor
is used at any of its zeros.

### From the bilinear equation to the force

The input [triple](FirstFoot/JetTriple.lean) has sizes m, m+1 and m+2.
Each [path](FirstFoot/JetPath.lean) is a differentiable ordered array
with period 2T, continuous with positions zero at T = 0. The
[representations](FirstFoot/JetNeighbors.lean) are real functions
on the two rays with the canonical products and exponential factor
exp((S+1)x). The centered products have the monomial of degree one
removed. The scalar multiplying each product may vary with time.
The functions used in each bilinear equation must retain their
relative normalization in time.

Write P for the member vanishing at the chosen label and Q for
its nonvanishing partner. Take σ = 1 when P is the larger determinant
and σ = −1 when it is smaller. With primes denoting spatial
derivatives, the [heat equation](FirstFoot/JetSheet.lean) is

    P_T Q − P Q_T + σ (P″ Q − 2P′ Q′ + P Q″) = 0.

Lean differentiates this identity twice in space. At the simple zero,
write u = P″/(2P′) and r = Q′/Q. The [elimination](FirstFoot/JetHirota.lean)
gives the speed 2σ(u−r). Subtracting 2(u+r) times the first derivative
of the equation from the second gives

    2 d(u−r)/dT = σ (4u P‴/P′ − 8u³ − P⁗/P′).

Here the time derivative follows the zero. The expression in parentheses
is additive under multiplication by a nonvanishing factor, whose
contribution is −4 times the third logarithmic derivative. The
[marked Bernoulli factor](FirstFoot/JetWindow.lean) handles the zero
itself. An [envelope for the partial laws](FirstFoot/JetLimit.lean)
justifies all four [moment limits](FirstFoot/JetRoot.lean).
This gives the full bilateral force, the signed correction and the
[adjacent velocity identity](FirstFoot/JetPath.lean) without
differentiating any infinite sum of forces. The
[uniqueness argument](FirstFoot/JetExpansion.lean) only needs
the values of the products on real rays.

### Comparison of two rows

[Cooling.majorization](FirstFoot/CoolMajor.lean) applies to any
two ordered solutions of the force equation with common degree n.
For each T take the coordinate differences divided by T and
subtract their mean. For 0 < s ≤ T, the sum over any k labels at
s is bounded by the sum over some k labels at T multiplied by

    exp(−2 √(3n) (coth(s/2) − coth(T/2))).

The indexing is over one period. No global ordering of the
coordinate differences is required. [Paired images](FirstFoot/CoolImages.lean)
give a lower bound of twice the stiffness at T for the modulus
of the periodic force. In a currently maximizing subset all
crossing interactions have the same sign. The [internal interactions](FirstFoot/CoolCross.lean)
cancel. The maximum principle compares the resulting sum with
[T times an exponential](FirstFoot/CoolModel.lean).
[Cooling.End.majorization](FirstFoot/CoolUnique.lean) passes to
prescribed terminal slopes and proves uniqueness for those data.

Comparing with equally spaced sites gives a bound of order T⁵
for each displacement from its affine part at zero. The
[force bound](FirstFoot/CoolForce.lean) is of order T⁻³.
Two applications of the [mean value theorem](FirstFoot/CoolVelocity.lean)
on intervals of length T⁴ then control the velocity error by
a constant times T. The [sum of the positions](FirstFoot/CoolTotal.lean)
is linear and determined by the terminal slopes. The
[continuous velocity extension](FirstFoot/CoolInitial.lean)
therefore supplies all the initial data of the middle row.

### From Gaussian limits to terminal slopes

The tilt is x = vT with −1 < v < 1. At a turn y the nearest integer
to v/2 − y gives the leading term when there is no tie. Every
other lift has an exponentially small contribution, even after
multiplication by any fixed power of T. To treat the repeated
zero turn the proof [removes lower derivatives](FirstFoot/EndPivot.lean)
before taking the limit. The limiting matrix is diagonal with
[positive factorials](FirstFoot/EndProfile.lean). For the single
extra column only the largest order survives the Laplace expansion.

With the winding origin moved to one the limiting mean on the smaller
row is −1 throughout this open interval. On the middle row it is
−2 below 2D−1 and −1 above. A [tail bound](FirstFoot/EndCount.lean)
uses the change of occupation over one period to locate the two
labels bracketing the tilt. [Taking limits](FirstFoot/EndBand.lean)
gives the common slope 1 and the single exceptional slope 1+2D.
This argument works for every 0 < D < 1 in the middle row.

### From alternating signs to a unique law

For degree d write P for the Gaussian determinant with character
(−1)ᵈ, evaluated at x. This is the ray on which zeros occur.
An [alternating cycle](FirstFoot/ZeroAlternate.lean) consists of
d+1 increasing points, the last exactly 2T above the first, with
strictly opposite signs of P on each adjacent pair. The intermediate
value theorem gives d distinct zeros in a period. Extend their indices
to all integers and [divide by the corresponding canonical product](FirstFoot/ZeroFactor.lean).
The quotient is entire in log coordinates and periodic in the imaginary
direction. Translation by 2T multiplies it by a constant, so only
[one Fourier mode](FirstFoot/ZeroMode.lean) can be nonzero. The
integer exponent shifts the labeling. The [product increment](FirstFoot/ZeroTrace.lean)
fixes the sum of one period, hence the labels.

Each zero is simple. Two lines through a given zero with slopes
on either side of its predicted velocity give opposite signs for
all sufficiently close distinct times. The nearest zero to the predicted
position therefore has the right derivative. The [period sum](FirstFoot/ZeroPin.lean)
forces this zero to keep its label. The same sum and the width
of a period give continuity at time zero. These arguments work with
independent choices of zeros at each time.

On the ordinary ray no zero remains. The determinant has constant
sign, fixed by a single value at large T. At the double endpoint y,
evaluate at x = 2yT. After scaling, the first turn derivative contributes
k y^(k−1) at order k. Only [two cofactors](FirstFoot/ZeroCofactor.lean)
survive. Their difference is y^(2m) times a product of positive factorials.

[`FirstLaw`](FirstFoot/ZeroLaw.lean) uses only the lower determinant's
ordered zeros, their period and sum, and the derivatives of the
normalized middle tail. It requires no product. The CDF increments
determine the masses, so existence and uniqueness hold for the law
itself.

### Propagation of alternating signs

Let P be the degree d determinant on the ray with character
(−1)ᵈ. Delete its first column in the formal ordering to get Q.
This is the ordinary ray for the preceding degree. Assume Q never
vanishes and set

```
G(t,v) = exp(t(K − d v²/4)) P(t,tv).
```

Products of two values are unchanged when both arguments increase by
2. On a compact positive time interval maximize the product of d squared
values, taken at a weakly ordered cyclic tuple with weakly alternating
signs. A simultaneous period shift keeps all points in [0,4],
so a maximum exists. If a strict cycle exists at the starting time, the
maximum is positive. Hence the maximizing tuple is strict. Moving
each point separately shows that it is a spatial maximum of G².

The [bilinear identity](FirstFoot/WrBilinear.lean) and first two spatial
derivative tests give the following bound at such a maximum, with
the derivatives of Q taken before evaluating at (t,tv).

```
∂t log |G| ≥ K − d/(2t) − d(d−1)v²/4 − (Qxx − Qt − d v Qx)/Q
```

[Joint continuity](FirstFoot/ParaJoint.lean) permits a single K making
this strictly positive. If the maximizing time were earlier than the
right endpoint, moving slightly forward with all points fixed would
increase every squared value while preserving the signs. Thus a strict
cycle exists at the right endpoint. The argument uses no regularity of
a maximizing tuple as a function of time.

Start with the empty determinant 1. At each degree, propagation gives
the sign changes and the [factorization](FirstFoot/ZeroRoots.lean)
gives the absence of zeros on the other ray, as needed for the next
degree. First add all zero turns and then the two copies of D.

### Constructing the small-time signs

The formal proof of [`Seeds m`](FirstFoot/ParaSeeds.lean) uses Poisson
summation followed by interpolation. Write d for the degree,
v = x/(2T) and λⱼ = 2πi(j−d/2). Spatial derivatives after the Gaussian
change of scale contribute powers of −λⱼ. A column with turn y and
multiplicity index r contributes λⱼʳ exp(λⱼ y).

Invert the matrix of powers of −λⱼ on 0 ≤ j < d and divide row j by
exp(−π²(j−d/2)²/T). Each such row has one surviving term from this
range. Only row zero can also retain the tied frequency d. An
[absolutely summable majorant](FirstFoot/DualDominate.lean) at T = 1
justifies the infinite-series limit as T decreases to zero.
The limiting determinant is

    A exp(π i d v) + B exp(−π i d v).

Here A is the determinant of the confluent matrix on 0 ≤ j < d.
A vector in its left kernel would annihilate all the character
moments at the two turns. Its partial sums annihilate one fewer
moment at zero and keep all the conditions at the other turn.
[Iteration](FirstFoot/DualTwo.lean) reduces the problem to an ordinary
Vandermonde matrix. Thus A is nonzero.

One of v = 0 or v = 1/(2d) has a nonzero limit. Advancing in steps
of 1/d reverses its sign. The [real inner product](FirstFoot/DualPair.lean)
of neighboring complex values is negative for all sufficiently small T.
Since the change of basis has the same nonzero complex determinant at
both points, the underlying real values have opposite signs.
[Propagation](FirstFoot/ParaInduct.lean) and factorization then give all
the required determinants at every time.

The [periodic kernel comparison](FirstFoot/CircleComparison.lean)
itself is unconditional for every T > 0 and −1 < cos θ ≤ 1.
The older interface `mean_lt_one_of_analytic_data` allows a general
kernel satisfying `RatioKernel`. The specialized theorem
`mean_lt_one_of_arc` proves that property for the required series.

### The mixed derivative

For m = n−1 the [normalized first coefficient](FirstFoot/MixedProfile.lean) is

```
G(T,D) = exp(T(1+D)²/n) Edge.coeff(m,T,D,1) / sin(πD)^m.
```

The paper identifies G with the heat profile up to a factor independent
of D. Lean defines `Mixed.spatial m T` as the derivative of log G in D
at 1/m. With only 4 ≤ n and 0 < T, `mixed_identity` gives

```
d/dT Mixed.spatial (n−1) T = 2 (E[L₁] − 1).
```

Theorems `mixed_neg`, `spatial_strictAntiOn` and `spatial_strictMonoOn`
give the strict sign and the orders in T and t = π²/T respectively.

| Step | Proof |
| --- | --- |
| Differentiate the turn score in inverse time | [Gaussian bounds](FirstFoot/MixedTime.lean), [uniqueness of the two parameter expansions](FirstFoot/MixedSwitch.lean) and the [quotient rule](FirstFoot/MixedScore.lean) keep the coefficient index fixed. |
| Subtract the two bilinear equations | A [fixed linear combination](FirstFoot/MixedVariation.lean) of the basic determinant and its turn derivative removes a scalar. The [resulting equation](FirstFoot/MixedEquation.lean) contains the time derivative of the score at coefficient zero. |
| Extract the constant coefficient | [Local Laurent expansions](FirstFoot/MixedExpansion.lean) admit [differentiation](FirstFoot/MixedDifferentiate.lean) on the open strip. [Integration by parts](FirstFoot/MixedConstant.lean) reduces the equation to three tests against the logarithmic derivatives of the lower determinant. |
| Identify the tests | The lower slope is [pinned at each zero](FirstFoot/MixedSite.lean). Differentiating this relation [recovers the CDF](FirstFoot/MixedTrace.lean) without interchanging a probability sum and a derivative. |
| Control the moving zeros | On a neighborhood of T, [the odds at T/4](FirstFoot/MixedMajorant.lean) dominate the product of velocity and odds up to a constant. This justifies [time differentiation](FirstFoot/MixedEnergy.lean) and the [two Laurent expansions](FirstFoot/MixedTransport.lean). |
| Sum over the labels | The [two tails of the law](FirstFoot/MixedTest.lean) leave [twice one minus the mean](FirstFoot/MixedCancel.lean). The [raw score](FirstFoot/MixedIdentity.lean) has derivative 2(E[L₁]−1−1/m). The Gaussian normalization adds 2/m. |

### The zero limit and strict slope

The proof of the endpoint limit uses Gaussian sums throughout. It
also bounds the variation of the log slope across winding labels.
Write Aⱼ for the raw coefficient and

```
gⱼ = ∂D log Aⱼ + (2T/n)(j+D)
ρ  = exp(−2√(3n)(coth(T/2)−1)).
```

The derivative of the log of the normalized edge value is
gⱼ − mπ cot(πD). Here m = n−1, D is any interior turn and T > 0.

1. At w = 1, the [ordinary Poisson expansion](FirstFoot/SlopeDet.lean)
   has [one surviving frequency per row](FirstFoot/SlopeModes.lean).
   [Summation by parts](FirstFoot/SlopeMoment.lean) on the [cofactor vector](FirstFoot/SlopeCofactor.lean)
   gives the [limiting log derivative](FirstFoot/SlopeBulk.lean) mπ cot(πD).
2. The [entrywise comparison](FirstFoot/SlopeOrder.lean) from centered
   majorization gives a [common lower bound](FirstFoot/SlopeShift.lean)
   (2T/n)(1−ρ) on the displacement of each zero per unit turn.
   Comparing [tilted Bernoulli laws](FirstFoot/SlopeTilt.lean) yields
   a [quantitative ratio inequality](FirstFoot/SlopeRatio.lean).
   If j ≥ i then gⱼ − gᵢ ≤ (j−i)(2T/n)ρ. The [period is n](FirstFoot/SlopeAdjusted.lean),
   so every pair of normalized log derivatives differs by at most
   [2Tmρ/n](FirstFoot/SlopeProfile.lean).
3. The log derivative at w = 1 is the [positive weighted average](FirstFoot/SlopeAverage.lean)
   of the **raw** scores. Evaluating the Gaussian series at
   [both adjacent translates](FirstFoot/SlopeBalance.lean) bounds
   its difference from [any gⱼ by 3T](FirstFoot/SlopeError.lean).
   Thus the normalized slopes [tend to zero](FirstFoot/SlopeLimit.lean)
   at each interior D, uniformly over j.
4. At D = 1/m and n ≥ 4, strict decrease from zero makes the log
   slope negative. The profile is positive, so its ordinary slope
   is negative too. [Continuity](FirstFoot/SlopeSmooth.lean) gives
   [(D−1/m) ∂D G > 0](FirstFoot/SlopeRise.lean) for D close to 1/m
   on the left. The product vanishes at 1/m itself.

### Interior values along a minimal segment

[Radial.witnesses](FirstFoot/RadialWitness.lean) yields a complete left
neighborhood of turns y below 1/m. For every such y and any b < 1, two
radii b < u < v < 1, both positive, give a strict rise. This comparison
uses only [ordinary determinant values](FirstFoot/RadialFormula.lean)
at the two radii. Both sine products are nonzero.

Write d = n−2, m = d+1, a = (1+y)/n. The [lift in full turns](FirstFoot/RadialLift.lean)
is w = (y−a, 1−a, −a, …, −a). Each sw for 0 ≤ s ≤ 1 has zero sum and
minimal squared norm among all its traceless integer shifts. The lift
agrees with the paper's edge up to permutation and inversion.
Set h = s−1, z = sy. The [winding-one representation](FirstFoot/RadialTurns.lean)
takes the turns z, h and d copies of zero. Let B(h,z) be coefficient 1
of the [corresponding determinant](FirstFoot/RadialSurface.lean), after
removing the factor exp((h+z)x). Write A(y) for the first coefficient
of the edge determinant at h = 0, with multiplicity m at zero.

1. In the h row [all orders below d vanish](FirstFoot/RadialMeet.lean)
   at h = 0 by repetition. Order d gives A. A [joint translation](FirstFoot/RadialJoint.lean)
   of the rows determines the next order from A and A′.
2. [Removing the zero](FirstFoot/RadialResolve.lean) gives a function
   d! B(h,(1+h)y)/hᵈ with value A(y) at 0 and derivative
   (y−1/m)A′(y) − (2T/m)(1+y)A(y). This uses a [one-variable Taylor argument](FirstFoot/RadialTaylor.lean)
   with a [chain rule for both moving turns](FirstFoot/RadialChain.lean).
3. For interior s, multiply B by d! πᵈ exp(Ts²(1+y)²/n) and divide by
   sin(πh)ᵈ sin(πz)ᵈ sin(π(z−h)). At s = 1 the extension has
   [value G and derivative (y−1/m) ∂y G](FirstFoot/RadialDerivative.lean).
   The derivative is positive there. [Two interior radii](FirstFoot/RadialInterior.lean)
   suffice to witness the increase, even without a value assigned on the wall.
4. [Expand the moving coefficient and its derivative](FirstFoot/RadialContinuity.lean)
   to orders d+1 and d. These expansions give continuity of the derivative
   after division by hᵈ, including the collision at zero.
   [Transfer to the interior](FirstFoot/RadialInterval.lean) uses equality in
   an open neighborhood of each radius in a final interval. Both a positive
   derivative and strict increase hold there. No regularity or boundary
   value of the candidate function is assumed in this transfer.

### From the winding coefficient to the traceless lattice

The [wrapped Gaussian](FirstFoot/LatWrap.lean) uses only the vector
of turns u, T and a sum over k ∈ ℤⁿ with zero sum. The short consumer
spells out `wrapped_sum`, `wrapped_symmetries`, `wrapped_rise` and `wrapped_interval`.
Take the multiplicity order rⱼ to be the number of later coordinates
congruent to uⱼ modulo one. The summand before normalization is the
determinant whose entry in row i and column j is

```
(d/dx)^rⱼ [ x^(n−1−i) exp(−Tx²) ] at x = kⱼ + uⱼ .
```

Divide by the product of rⱼ! and the factors for i < j. The factor
for uᵢ−uⱼ = x is sin(πx) unless x is integral, when it is π cos(πx).
Lean proves the denominator is nonzero. The overall scalar depending
only on time and dimension has been left out. In the paper's conventions,
for traceless u, this sum equals $\Gamma_n(T)K_{\pi^2/T}(\exp(2\pi i\,\mathrm{diag}(u)))$.
Appendix A derives $\Gamma_n$ by Poisson summation. The independent
[interval check](../verify/check_heat_normalization.py) uses absolute
values from both the character and lift series, with both tails bounded.

1. [Translating the center](FirstFoot/LatTranslate.lean) acts by a
   triangular matrix on the spatial moments. On a complete cluster
   of turn derivatives, [lower orders can be removed](FirstFoot/LatComplete.lean).
   This removal takes place in the determinant of sums.
2. [Absolute convergence](FirstFoot/LatRaw.lean) justifies the determinant
   expansion over independent lifts and [grouping by winding](FirstFoot/LatFiber.lean).
   [Uniqueness of the coefficients](FirstFoot/LatIdentify.lean) identifies
   the traceless sum. The [sign of the numerator](FirstFoot/LatMatch.lean)
   cancels with the [sine sign](FirstFoot/LatDenominator.lean).
3. The wrapped value is invariant under [traceless integer shifts](FirstFoot/LatPeriodic.lean),
   [permutations](FirstFoot/LatSwap.lean) and [inversion](FirstFoot/LatInverse.lean).
   These statements allow repeated eigenvalues.
4. [On the radial family](FirstFoot/LatOnRay.lean) the constant that
   divides the interior value above is cₘ = π^(m(m−1)/2) ∏_{0≤r<m} r!.
   Thus the lattice formula itself has a strict rise at two interior
   radii as close to one as desired.
   [Every proper subsegment](FirstFoot/LatUnique.lean) minimizes strictly.
   A nonzero traceless shift k adds at least (1−s) ∑ᵢ kᵢ² to the
   squared norm at radius s.

### Gap comparison and uniform estimates

The [comparison principle](FirstFoot/GapComparison.lean) takes two
infinite ordered solutions of the force equation. Their displacement
repeats up to a nonnegative additive period. Ordering of the initial
displacements and their terminal slopes implies ordering at every
positive time. The period need only be positive at the observation
time for [strictness](FirstFoot/GapStrict.lean).

| Declaration | Content |
| --- | --- |
| `GapOrder.Solution.compare_slopes` | Compare all spacings using the asymptotic displacement per unit time. |
| `GapOrder.Solution.strict_of_order` | At a contact, a single earlier periodic image forces a strict inequality. |
| `Trajectory.distance_strict` | Compare a row with a time shift. Every labeled distance grows strictly, for any positive degree with limiting position ratios. |
| `Trajectory.velocity_strict`, `Trajectory.gap_rate_prob` | At every positive time the velocities are strictly increasing in the label. Half the adjacent differences sum to one over a period. |
| `Motion.pressure_impulse`, `Motion.pressure_spread` | For L(x) = exp(−x)/(1−exp(−x))² the difference of the two extreme values is at most 1/8. |
| `Motion.minimum_gap` | The minimum spacing d satisfies 3d + sinh d ≥ 8T/n. |
| `Motion.correction_eighth` | The regular correction is at most 1/8 in absolute value, via an [injection of geometric sums](FirstFoot/BoseMajorant.lean). |
| `Pressure.past`, `Pressure.price` | The differential inequalities for a block imply a lower bound for its weight in terms of the reflected gap difference. |
| `Motion.scalar` | The [scalar projection bound](FirstFoot/ProjectionScalar.lean) holds for all layers of a motion and any logarithmic field as specified there. |
| `Motion.block_work`, `Motion.block_charge` | The [past estimate](FirstFoot/BlockWork.lean) applies to the impulses of all interior blocks. It bounds the contribution of a reflected gap difference. |
| `Motion.layer_result`, `Motion.extended_weighted` | [Summing by layers](FirstFoot/LayerResult.lean) proves the weighted residual inequality throughout the [larger strip](FirstFoot/WideStrip.lean). |

The first four results only use the general equation and the given
boundary hypotheses. [GapStatement.lean](GapStatement.lean) states
the growth and velocity results directly using the absolute force sum,
period rule and position limits. The pointwise proof retains one earlier
image in a finite displacement estimate. A summable stiffness bound
controls all remaining sources if two velocities agree. The last group concerns estimates from the
[projection paper](../paper/su-projections.pdf).
The structure `Motion n j` accepts every positive j with 2j+2 ≤ n and
every 0 < D ≤ j/(n−1). Omitting j selects the first segment. The wider
strip reaches site ⌊(n−2)/2⌋ while keeping the original left bound.
The proof groups the costs of several reflected pairs by the same
interior block. Individual reflected comparisons can fail.

### Indexed projections

| Declaration | Scope |
| --- | --- |
| `Interlace.interlace` | [Strict interlacing across degrees](FirstFoot/FlatInterlace.lean) for the undisplaced solutions of the force law of sizes d and d+1, for d ≥ 1. |
| `Motion.lower_cover`, `Motion.edge_speed` | The [lower centers](FirstFoot/LowerCover.lean) lie strictly below the marked gap center and its [speed](FirstFoot/ProjectedSpeed.lean) is greater than 2D. |
| `Motion.fold_accel`, `Motion.site_sign` | Both [extreme accelerations](FirstFoot/AxisStrict.lean) have strict signs on each axis, including all [individual sites](FirstFoot/AxisSigns.lean). |
| `RayCount.exact_half_int`, `Motion.strict_gain` | The [signed integral](FirstFoot/SlideHalf.lean) on a half-period is −B with B = (2j−1+2D)T−nq. Here q is the original left midpoint. B/T [decreases strictly](FirstFoot/SlideGain.lean) between the [sharp limits](FirstFoot/SlideEnds.lean) 2j−1 and 2j−1−(n−2)D. |
| `RayCount.margin`, `RayCount.increment` | The [kernel lower bound](FirstFoot/RayBound.lean) and the comparison of all angular increments retain B exactly. |
| `RayCount.Splits.indexed_data`, `Contour.PhaseData.graph_at` | [Phase data](FirstFoot/RayData.lean) for the locally numbered row, with the original left bound q. The [contour graph](FirstFoot/ContourData.lean) stays between q and the right site given the split and interlacing hypotheses. |

In the indexed files p = j−1. We count the sites locally from the
selected gap. The geometric left endpoint q stays at its original
site. The two terms introduced by the change of origin in the
[adjacent equation](FirstFoot/AdjacentLabels.lean) cancel. The
[residual identity](FirstFoot/SlideAdjacent.lean) retains the nonnegative
term (j−mD)/n. Together with the [integrated residual](FirstFoot/SlidePositive.lean)
this gives the [strict mean](FirstFoot/IndexedMinor.lean) for the full CDF.

| Declaration | Role |
| --- | --- |
| `Wronskians.slide_bits` | The [entire tilted law](FirstFoot/SlideValue.lean) translates by −p. Integration of the logarithmic derivative identifies the generating function and analytic uniqueness identifies each coefficient. |
| `Wronskians.Data.shifted_law` | Both [neighboring determinants](FirstFoot/IndexedWronskians.lean) acquire the same exponential shift as the middle determinant. |
| `Gaussian.moved_weights`, `Gaussian.Data.indexed_cdf` | The [weights](FirstFoot/IndexedWeights.lean) use the moving denominator at j. The [translated CDF](FirstFoot/IndexedCDF.lean) restores the original labels. |
| `Edge.tailAt_sum`, `Edge.indexed_iff` | The [tail sum](FirstFoot/PaperTail.lean) with k ≤ j and [invariance](FirstFoot/PaperIndex.lean) under a common, nonzero, turn-dependent scalar factor. |
| `left_segment`, `left_paper_mean` | [Existence and uniqueness](FirstFoot/IndexedSegment.lean) and the [mean inequality](FirstFoot/IndexedResult.lean) without contour or zero hypotheses. |

The [integer translation](FirstFoot/IntegralTurn.lean) of the moving column
multiplies it by a constant sign. The [normalized coefficients](FirstFoot/IntegralCoeff.lean)
translate exactly. At a lower zero the [slope identity](FirstFoot/IndexedSite.lean)
translates along with the index. These facts let us use the same
time derivative argument for every left projection. The derivative in
T of the logarithmic slope in D equals $2(\mathbb E L_j-j)$.
See [the mixed identity](FirstFoot/IndexedSlope.lean), the
[zero-time endpoint](FirstFoot/IndexedLimit.lean) and
[the comparison theorems](FirstFoot/IndexedMonotone.lean).
The corrected profile is strictly decreasing in D and the ratio at
two ordered turns strictly decreases in T.

### Both edges and the exact ranges

[SharpStatement.lean](SharpStatement.lean) states the reflection result,
the two sharp ranges and the exact integrals in the original variables.
Let $m=n-1$, $d=m-j$, and let $F$ denote the corrected profile.
On the left segment $0<D\le j/m$ for $0<2j<m$, the two quantities
$\partial_D\log F(T,D)$ and $F(T,b)/F(T,a)$ for $a<b$ in that segment
decrease strictly and bijectively as $T$ increases. Their respective
ranges are $(-Q_j(D),0)$ and $(B_j(b)/B_j(a),1)$, where

$$
B_j(D)=\frac{D^d(1-D)^j}{\sin^m(\pi D)},\qquad
Q_j(D)=m\pi\cot(\pi D)-\frac{d}{D}+\frac{j}{1-D}.
$$

The [integral of the mean deficit](FirstFoot/IndexedIntegral.lean) is
$Q_j(D)/2$. The endpoint calculations at $T\to\infty$ hold for **every**
$0\le j\le m$ and $0<D<1$, including the two outer coefficients.

1. Apply the real tilt $x=T+(j-d)\log(2T)+s$. After triangular elimination
   only the lifts $0,1$ in the [common block](FirstFoot/SliceAtoms.lean)
   and $D$ in the moving column survive. Put $h=2T$. With $L$ denoting
   the forward shift in the sequence of adjusted derivatives, use the
   [rows](FirstFoot/SliceRows.lean) $h^{-j} L^r(L+h)^j$ for $r<d$
   and $h^{-j} L^d(L+h)^r$ for $r<j$. The same change of basis works
   for every $D,s$. The limit uses ordinary derivatives of orders below
   $d$ at zero and below $j$ at one. A [triangular test](FirstFoot/SliceTriangular.lean)
   gives a nonzero determinant times $D^d(1-D)^j$, with the same factor
   for the [compensated derivative](FirstFoot/SliceScale.lean).
2. Evaluate at $s=0,2,-2$. For the rescaled transforms
   $U(s)=\sum_k u_k e^{(k-j)s}$ and $V(s)=\sum_k b_k u_k e^{(k-j)s}$,
   $u_k\ge0$ and the scores $b_k$ decrease in $k$. Thus
   $3U(0)-U(2)-U(-2)\le u_j\le U(0)$. The [two score comparisons](FirstFoot/SliceScore.lean)
   place $b_j$ between $(2V(0)-V(-2))/(2U(0)-U(-2))$ and
   $(2V(0)-V(2))/(2U(0)-U(2))$ once the denominators are positive.
   Both have the same limit. This avoids any growth estimate on individual
   scores in the tails.
3. At the other endpoint the [logarithmic increment bound](FirstFoot/RotorDifference.lean)
   is uniform over **all** integer indices, so the [uncorrected ratio limit](FirstFoot/RotorRatio.lean)
   remains true even for a varying index.

The two auxiliary determinants can be evaluated exactly. Reversing one
block gives a [triangular matrix](FirstFoot/PivotOrder.lean) and a
[row and column factor](FirstFoot/PivotFactor.lean) of $(2T)^{-j^2}$.
For $d=m-j$, $C_b=\prod_{a=0}^{b-1}a!$, this gives

$$
\lim_{T\to\infty}(2T)^{-dj}e^{T(j+D^2)}a_j(T,D)
=C_d C_j D^d(1-D)^j,
$$

where $a_j$ is the coefficient of the raw Wronskian, before division by
the sine product. The [same limit after one turn derivative](FirstFoot/PivotDerivative.lean)
is proved separately from the time limits of the coefficient and its score.

For $m<2j<2m$ and $j/m\le D<1$ the [right law](FirstFoot/RightSegment.lean)
has full support and mean strictly greater than $j$. The two comparisons
become strict increases. The [slope](FirstFoot/RightIntegral.lean)
ranges over $(0,-Q_j(D))$, the [ratio](FirstFoot/RightRange.lean)
over $(1,B_j(b)/B_j(a))$, and the integral of the mean excess equals
$-Q_j(D)/2$. [Inverting the determinant](FirstFoot/ReverseBank.lean)
and translating a period gives an exact identity of normalized weights.
Both closed half-lines contain their common boundary atom. Subtracting
its [slope term](FirstFoot/ReverseStein.lean) yields the
[CDF reflection](FirstFoot/ReverseLaw.lean)
$L_{m-j}(1-D)\overset{d}=m-L_j(D)$.
At $2j=m$, $D=1/2$, [both derivatives vanish](FirstFoot/RightMixed.lean).
The unique law at this point is symmetric about $j$.

### Reflected arcs

[ArcStatement.lean](ArcStatement.lean) writes out the force law and the
terminal comparison using only spacings. For a fixed integer a the test
uses pairs i < k < i+n with i+k+1 = a. The terminal spacings must
satisfy ΔAᵢ ≥ ΔAₖ for those pairs. This condition is necessary and
sufficient for the same inequalities at every positive time. For any
proper length l and i+k+l = a, all the comparisons of l-step arcs
are then strict unless the terminal spacings have reflection symmetry
about that axis, in which case every comparison is an equality.
See [the dichotomy](FirstFoot/GapDichotomy.lean).

For a marked motion the [strict ranking](FirstFoot/ArcRank.lean)
does not depend on the turn or time. The arc starting at i is longer
than the arc starting at k exactly when (i+k+l+1) mod 2n is below n.

### Matrices and shortest logarithms

[UnitaryTurns](FirstFoot/UnitaryTurns.lean) writes a skew-Hermitian
logarithm as a unitary conjugate of a diagonal generator. If two
diagonal exponentials are conjugate, a nonzero term of the determinant
of the change of basis matches all phases at once. This accounts for
repeated eigenvalues. Tracelessness makes the integer shifts sum to zero.
[Logarithms](FirstFoot/Logarithms.lean) transfers the lattice comparison
to every traceless skew-Hermitian logarithm. At a proper radius,
exchanging any two equal phases would give a second minimizing lift
unless the corresponding real turns were equal. This proves uniqueness
of the minimizing matrix even when the eigenspaces have dimension
greater than one.

[UnitarySpectrum](FirstFoot/UnitarySpectrum.lean) supplies traceless
turns for every special unitary matrix. The principal argument is
continuous on the finite spectrum, including a possible eigenvalue
$-1$. The determinant-one condition permits removal of a whole number
of turns in one coordinate. The wrapped sum has the same value in
every such diagonalization.

[MatrixRise](FirstFoot/MatrixRise.lean) divides this sum by the explicit
positive scalar $\Gamma_n(T)$ in Appendix A of the projection paper.
The result is a class function on the actual matrix group. In
[MatrixStatement.lean](MatrixStatement.lean), at $T=\pi^2/t$ and for
all $t>0$, $n\ge4$, the curve $s\mapsto\exp(sX)$ is a one-parameter
subgroup with velocity $\exp(sX)X$. For $0\le s\le1$, $sX$ minimizes
$-\operatorname{tr}(Y^2)$ among traceless skew-Hermitian logarithms
of $\exp(sX)$, uniquely for $s<1$. The class function has positive
derivative and increases strictly on a final open interval before one.

### Intrinsic length

The speed of a matrix path is the square root of the sum of the squared
moduli of the derivatives of its entries. On the special unitary group
this is the speed for the negative trace metric. [HasLength](FirstFoot/CurveLength.lean)
uses a continuous primitive of the speed away from finitely many corners.
[LengthIntegral](FirstFoot/LengthIntegral.lean) proves the version with the
ordinary integral of any piecewise continuous speed, stated explicitly
in [MatrixStatement.integral](MatrixStatement.lean). This covers every
piecewise $C^1$ competitor, including stationary arcs.

1. [TangentTrace](FirstFoot/TangentTrace.lean) differentiates the
   determinant-one condition to get $\operatorname{tr}(g^*g')=0$.
   [ColumnAngle](FirstFoot/ColumnAngle.lean) bounds the derivative
   of a regularized spherical angle by the speed of its unit column.
2. With endpoint angles $\theta_j$ centered so $|\theta_j-c|\le\pi$,
   rotate the competitor by a common phase $-cq(s)$. For any $R>L$ take
   $q(s)=(\ell(s)+(R-L)s)/R$ with length function $\ell$ and total
   length $L$. The [speed estimate](FirstFoot/PhaseSpeed.lean) and
   [angle comparison](FirstFoot/AngleLength.lean) bound the weighted
   angular displacement by $\|\theta-c\mathbf{1}\|\sqrt{R^2+nc^2}$.
3. [LengthBound](FirstFoot/LengthBound.lean) takes both limits. The
   displacement tends to $\|\theta-c\mathbf{1}\|^2=\|\theta\|^2+nc^2$,
   so $L\ge\|\theta\|$. The [exponential realizes the bound](FirstFoot/PointLength.lean).
   [Subsegments](FirstFoot/Subsegments.lean) proves the same comparison
   on each closed subinterval, including one ending at the cut point.

### From the lattice to the Weyl series

[SpectralStatement.lean](SpectralStatement.lean) gives a formula for
each spectral summand using integer lists, determinant ratios and
the explicit Casimir in the negative trace metric. It contains no
unevaluated representation-theoretic constants. Use traceless turns
$u$, descending powers $n-1,\ldots,0$ and collision orders as above.

* [WeylDenominator](FirstFoot/WeylDenominator.lean) proves the determinant
  in the denominator is nonzero, including coincident eigenvalues
  represented by different turns. The proof uses a [triangular polynomial
  basis](FirstFoot/WeylBasis.lean) with a [confluent evaluation](FirstFoot/WeylConfluent.lean).
  [WeylOrigin](FirstFoot/WeylOrigin.lean) evaluates the ratio at the
  identity as the dimension product.
* [WeylPeriod](FirstFoot/WeylPeriod.lean) and [WeylTheta](FirstFoot/WeylTheta.lean)
  group the lattice numerator by total winding modulo $n$. The
  [dual determinant](FirstFoot/WeylFourier.lean) yields a second
  Fourier expansion of the same function. [Coefficient comparison](FirstFoot/WeylCoefficients.lean)
  and a [finite Fourier sum](FirstFoot/WeylExtract.lean) recover
  the traceless term from the frequencies with total $0,\ldots,n-1$.
* [Alternation](FirstFoot/WeylAlternating.lean) gives both determinant
  factors. [WeylScale](FirstFoot/WeylScale.lean) supplies the constants.
  [WeylPoisson](FirstFoot/WeylPoisson.lean) gives absolute convergence
  and equality with the wrapped sum divided by $\Gamma_n(\pi^2/t)$.
  [WeylDensity](FirstFoot/WeylDensity.lean) proves reality, independence
  of coordinates, permutation invariance of the summand and vanishing
  at repeated frequencies. Summing over all orders accounts for $n!$.

The conclusion of [SpectralStatement.main](SpectralStatement.lean)
requires just $n\ge4$ and $t>0$. The one-parameter path in the group
has nonzero constant speed, minimizes on every subsegment and has a
unique shortest logarithm at every proper radius. The spectral series
has positive derivative and is strictly increasing on some $b<s<1$.

### Character moments and uniqueness

[HeatStatement.lean](HeatStatement.lean) tests a class function using
the determinant-one torus. For a fixed coordinate $b$ use
$u=x-(\sum_i x_i)e_b$, with $x$ uniform on the unit cube. Coordinate
$x_b$ drops out. Let $A_p(u)=\det[\exp(2\pi i p_a u_j)]$ and
$k=(n-1,\ldots,0)$. The weight is $|A_k|^2/n!$ and $\chi_p$ is
the continuous quotient $A_p/A_k$. With $g(u)$ the diagonal matrix
of phases, the moments are

$$
M_p(t)=\frac{1}{n!}\int K_t(g(u))\overline{\chi_p(u)}|A_k(u)|^2\,dx .
$$

* [The moment evaluation](FirstFoot/WeylMoment.lean) gives
  $M_p(t)=\chi_p(0)e^{-tc_p}$ for the spectral solution, where
  $c_p=\sum p_i^2-(\sum p_i)^2/n-n(n^2-1)/12$. In particular the
  [mass is one](FirstFoot/WeylHeat.lean) and
  $\chi_p(0)M_p(t+s)=M_p(t)M_p(s)$. This last identity is an
  identity of moments. It does not assume a Haar convolution theorem.
* [Finite differences at collisions](FirstFoot/WeylRecover.lean)
  recover the determinant columns without dividing by a vanishing
  ordinary denominator. A [Newton basis](FirstFoot/WeylNewton.lean)
  gives a [polynomial formula](FirstFoot/WeylPolynomial.lean)
  and a bound uniform in the nodes. [Uniform summation](FirstFoot/WeylUniform.lean)
  and [compact diagonalization](FirstFoot/WeylCompact.lean) prove
  continuity of the function on the matrix group.
* [Fourier uniqueness](FirstFoot/WeylFourierUnique.lean) uses
  nonnegative trigonometric polynomials peaking at a prescribed list
  of phases. [Alternation](FirstFoot/WeylAnti.lean) turns orthogonality
  to all determinant tests into orthogonality to individual waves.
  The scalar [evolution equation](FirstFoot/WeylEvolution.lean)
  $M'_p=-c_p M_p$, $M_p(0+)=\chi_p(0)$ now determines all group
  values of any continuous class solution. [Existence and uniqueness](FirstFoot/WeylSolution.lean)
  in this moment formulation are both formalized.

### The heat equation in matrix directions

[GeometricStatement.main](GeometricStatement.lean) starts from a
**classical** solution. Its hypotheses are spatial $C^2$ regularity
expressed by extensions to matrices at each positive time, class
invariance, continuous time derivative given by the group heat
equation, positivity and locally uniform decay to zero away from the
identity at time zero. It does not assume a heat expansion, any
normalization constant, or a weak initial condition. It proves
proportionality to the spectral solution with a **single** positive
constant for all times. For $n\ge4$ it also proves the rise on a
minimizing exponential and negates nonincrease even on proper
interior radii. See Appendix C of the [paper](../paper/su-projections.pdf).

1. The [metric](FirstFoot/GeometricSpeed.lean) is minus the real trace
   of $XY$ on traceless skew-Hermitian matrices. Its squared speed is
   exactly the one used in the length comparison. The
   [operator on group values](FirstFoot/GeometricIntrinsic.lean)
   sums the second derivatives at $r=0$ of $K_t(g\exp(rX))$ over
   directions resolving the identity $\sum_X\langle Y,X\rangle X=Y$.
   This holds for an orthonormal basis and for the
   [explicit Parseval frame](FirstFoot/GeometricCanonical.lean)
   supplied here. The [contraction](FirstFoot/GeometricContraction.lean)
   and [quadratic expansion](FirstFoot/GeometricFrame.lean) equate
   the sum to a formula in diagonal and two-entry rotations.
2. [Comparing accelerations](FirstFoot/GeometricOrbit.lean) with a
   conjugation path gives the two [rotation terms](FirstFoot/GeometricRotation.lean).
   Their cotangent factors cancel in the product rule for $K_t d$,
   where $d=A_k(u)$. [The radial identity](FirstFoot/GeometricRadial.lean)
   extends to [all multiplicities](FirstFoot/GeometricWall.lean).
   With $D_{\bf 1}=\sum_i\partial_i$ in the cube coordinates the
   resulting [torus equation](FirstFoot/GeometricFlow.lean) is

$$
\partial_t(K_t d)
=\left(\frac{\sum_i\partial_i^2-D_{\bf 1}^2/n}{4\pi^2}
       +\frac{n(n^2-1)}{12}\right)(K_t d).
$$

3. [Translation of the periodic integral](FirstFoot/TorusTranslate.lean)
   and [differentiation](FirstFoot/TorusIntegral.lean) give
   the [Fourier multiplier](FirstFoot/TorusLaplacian.lean) and
   [moment evolution](FirstFoot/TorusIdentification.lean).
   The constant character gives [positive conserved mass](FirstFoot/GeometricMass.lean).
   A [compactness estimate](FirstFoot/GeometricConcentration.lean)
   and [off-pole decay](FirstFoot/GeometricPole.lean) give the weak
   point-source limit after dividing by that mass.
   [Uniqueness](FirstFoot/GeometricScale.lean) gives proportionality.
   If the unit point-source condition is supplied directly,
   [GeometricStatement.normalized](GeometricStatement.lean) gives
   equality without a free scalar.

### Group values on every central edge

[CentralStatement.lean](CentralStatement.lean) places the distinguished
entry first. Write $m=n-1$, $a=(j+D)/n$, $T=\pi^2/t$. The point is
$\operatorname{diag}(e^{2\pi i(a-D)},e^{2\pi i a}I_m)$, for every integer
$j$ and $0<D<1$. Its [density](FirstFoot/CentralEdge.lean) is

$$
\frac{\exp(T(j+D)^2/n) A_j(T,D)}
     {c_m\Gamma_n(T)\sin^m(\pi D)}.
$$

The [projection formula](FirstFoot/CentralProjection.lean) gives
the signs of the logarithmic slope and its physical-time derivative
at $D=j/m$, $1\le j<m$. The [sharp ranges](FirstFoot/CentralRanges.lean)
give the exact open images of the corrected slopes and ratios.

### The classical kernel at every pole

[MatrixHeat.lean](MatrixHeat.lean) imports the first projection proof
and constructs the heat kernel without a hypothesis about the existence
of a classical solution. Read [KernelStatement.lean](KernelStatement.lean)
for statements at the level of matrices, lengths and integrals. In the
notation of the paper, write $S_t$ for the explicit spectral series and
$K_t(a,x)=S_t(a^{-1}x)$. Here $t$ is physical time and the generator is
$\Delta$, with no factor $1/2$.

* [Companion matrices](MatrixHeat/Companion.lean) supply ambient
  polynomial versions of all determinant ratios. [Finite differences](MatrixHeat/Evaluation.lean)
  identify them at collisions. [Normal convergence](MatrixHeat/Series.lean)
  on complex time with positive real part gives smoothness on the entire
  matrix space. The [eigenvalue identity](MatrixHeat/Eigen.lean) and
  [termwise differentiation](MatrixHeat/Block.lean) give the
  [classical equation](MatrixHeat/Flow.lean) in every Parseval frame.
  The [two-point extension](MatrixHeat/Joint.lean) is jointly smooth.
* The [minimum principle](MatrixHeat/Maximum.lean) applies first to
  [finite sums](MatrixHeat/Finite.lean). Symmetrized powers of a
  [peaked torus polynomial](MatrixHeat/Localized.lean) detect a
  hypothetical negative value. [Nonnegativity](MatrixHeat/Positive.lean)
  extends through collisions. [Concentration](MatrixHeat/Source.lean)
  follows by controlling the first moment of $n-\operatorname{Re}\operatorname{tr}g$.
* [Haar probability](MatrixHeat/Haar.lean) is constructed on the actual
  compact group. [Green's identity](MatrixHeat/Green.lean) and
  [constancy of harmonic functions](MatrixHeat/Harmonic.lean) compare
  the group and torus means of each determinant ratio.
  [Density](MatrixHeat/Dense.lean) gives the [Weyl integration formula](MatrixHeat/WeylFormula.lean)
  for continuous class functions. [Mass and the point-source limit](MatrixHeat/Pole.lean)
  then hold for Haar probability, the latter against arbitrary continuous
  tests, including tests without conjugation symmetry.
* [Uniqueness](MatrixHeat/Uniqueness.lean) uses neither a sign condition
  nor a symmetry assumption on the competitor. The
  [integral of two solutions at opposite times](MatrixHeat/Dual.lean)
  is constant. [Uniform boundedness](MatrixHeat/Varying.lean) justifies
  [passing to the initial time](MatrixHeat/Reproduction.lean) even for
  signed densities. Translations give the [two-point identities](MatrixHeat/TwoPoint.lean),
  including $\int K_s(a,x)K_t(x,b)\,dx=K_{s+t}(a,b)$ for Haar probability.
  [Strict positivity](MatrixHeat/Strict.lean) uses this identity and
  analytic continuation along exponentials.
* The [on-diagonal limit](MatrixHeat/Diagonal.lean) is

$$
\lim_{t\downarrow0}t^{(n^2-1)/2}K_t(a,a)
=\frac{\sqrt n\,\pi^{(n-1)/2}}{2^{n(n-1)/2}\prod_{j=0}^{n-1}j!}.
$$

  A [Gaussian upper bound](MatrixHeat/Gaussian.lean) from exponential
  moments implies [locally uniform decay](MatrixHeat/Joint.lean)
  faster than every power off the diagonal.
* [Translated length comparison](MatrixHeat/Lengths.lean) gives an
  isometric interval after division by the speed. The [final proof](MatrixHeat.lean)
  transfers the strict derivative and strict order from the spectral
  ray. At any fixed $t>0$ the same generator works at all poles.

## The Riemannian formulation

The [intrinsic proof](MetricHeat.lean) uses the same metric for the
heat equation and the geodesic test. [Appendix F.1](../paper/su-projections.pdf#page=49)
sets out the calculation. In [MetricStatement](MetricStatement.lean)
the following steps can be read independently.

* `basis` proves that the [orthonormal axes](MetricHeat/Axes.lean)
  exist in [dimension $n^2-1$](MetricHeat/Dimension.lean). The
  [local matrix logarithm](MetricHeat/Logarithm.lean) inverts
  $x\mapsto g\exp(\sum_i x_i B_i)$ near its center. The
  [charts](MetricHeat/Neighborhood.lean) give a [smooth atlas](MetricHeat/Atlas.lean)
  for the existing group topology. `geometry` proves that this
  [Lie group](MetricHeat/Group.lean) has a [bi-invariant metric](MetricHeat/Invariant.lean).
* `trace_metric` computes the [smooth tensor](MetricHeat/Riemann.lean)
  on the tangent bundle by the differential of the inclusion.
  `coefficients` identifies the [coordinate matrix](MetricHeat/Coordinates.lean)
  with this tensor on the chart vectors and proves positive definiteness.
  At the identity the Frobenius form restricts to $-\operatorname{tr}(XY)$.
* `laplacian` expands the [divergence formula](MetricHeat/Laplacian.lean)
  at each center. The [metric is even](MetricHeat/Metric.lean)
  and equals the identity at zero. Thus the first derivatives of
  $\sqrt{\det G}\,G^{-1}$ vanish. `sum_of_squares` identifies the
  result with the operator in **every** Parseval frame, on every
  $C^2$ function. Local regularity in the atlas agrees with mathlib's
  `ContMDiff`. The [extension proof](MetricHeat/Extension.lean)
  builds an ambient extension by a partition of unity.
* `equation` and `independent` specify the [point-source problem](MetricHeat/Equation.lean)
  and show it is independent of the chosen orthonormal coordinates.
  It requires joint continuity of the values and the spatial operator,
  the time derivative, $C^2$ spatial slices and weak convergence
  against all continuous real tests. Haar probability fixes the scale.
* `lengths` checks speed, path length and `Manifold.riemannianEDist`.
  [Every $C^1$ competitor](MetricHeat/Closed.lean) has
  [the same length](MetricHeat/Path.lean) under the tangent-bundle
  and matrix formulas. The [exponential](MetricHeat/Arc.lean)
  attains the [distance bound](MetricHeat/Distance.lean) on every
  subsegment. [Smooth joining paths](MetricHeat/Space.lean) ensure
  finiteness for every pair of endpoints. `h.space.dist` explicitly
  selects this intrinsic distance on the matrix subtype.
* `main` gives a smooth [isometric embedding](MetricHeat/Isometry.lean)
  of the entire closed interval and a positive derivative on a final
  open subinterval. `any_solution` rules out geodesic nonincrease
  directly for any solution at a single pole.

### One interval for a set of times

[CommonStatement.lean](CommonStatement.lean) contains 23 reader
statements for [Sections 6–8](../paper/short-rises.pdf#page=8).

* `main` subtracts the identity value in the character series.
  [The first frequency](CommonRay/Modes.lean) has energy
  $\lambda=(n^2-1)/n$. The defining and dual characters agree
  in real part, including on [singular spectra](CommonRay/Trace.lean).
  After multiplication by $e^{\lambda(t-\tau)}$ the differences
  extend with [continuous derivatives](CommonRay/Uniform.lean) to
  $e^{\tau-t}=0$. At the perpendicular projection the edge slope
  has [strict sign](CommonRay/Selection.lean) at finite times
  by the mean inequality, and [at infinity](CommonRay/Limit.lean)
  by the first frequency. Two compactness arguments choose the
  displacement and then the closed interval. [Rescaling](CommonRay/Arc.lean)
  supplies a common lower bound in arclength after the same exponential
  factor, including at both ends of the interval.
* `short_time` proves the [pointwise logarithmic heat limit](CommonRay/Varadhan.lean)
  for every pair, including cut points. The [shortest logarithm](CommonRay/Intrinsic.lean)
  realizes the Riemannian distance. The [confluent determinant](CommonRay/Newton.lean)
  and [Gaussian estimates](CommonRay/Local.lean) supply a global upper
  and a local lower estimate. The [midpoint argument](CommonRay/Midpoint.lean)
  propagates the lower estimate by convolution.
* `criterion` and `comparison` give the [sharp condition](CommonRay/Criterion.lean)
  $\inf E>0$ for a nonempty set of positive times. It is equivalent
  to having one rising interval and also to the existence of a
  fixed comparison with the farther point at least as hot every
  time. [Two family statements](CommonRay/Families.lean) give a
  countable cover by fixed intervals and simultaneous ordering for
  any finite list of fixed pairs at sufficiently small times.
* `gradient` bounds the [squared slope](CommonRay/Gradient.lean) by
  $4|X|^2 K_{t/2}(a,a)K_t(a,g)/t$ using the [semigroup](CommonRay/Differences.lean)
  and [second derivatives](CommonRay/Hessian.lean). `mixtures`
  requires a nonzero measure supported at positive times and one
  [integrable weight](CommonRay/Measure.lean), equal to $t^k$ below
  time one and $e^{-\lambda t}$ thereafter. The
  [derivative under the integral](CommonRay/Mixture.lean) preserves
  the [strict sign](CommonRay/Signs.lean) at the projection.
  `increasing` expands the [conclusion](CommonRay/Positive.lean).
  `finite` gives [uncentered finite mixtures](CommonRay/Offsets.lean).
* `curvature` bounds second derivatives by
  $8|X|^2 K_{t/4}(a,a)\sqrt{K_t(a,g)}/t$. Split the time in half
  and [differentiate once in each factor](CommonRay/Overlap.lean).
  Apply [the gradient estimate twice](CommonRay/CurvatureDecay.lean).
  This gives exponential decay off the pole through two derivatives.
* `maximal` characterizes [absolute convergence](CommonRay/Maximal.lean)
  away from the pole. For every $b>0$ the required weight is now
  $e^{-b/t}$ below time one and $e^{-\lambda t}$ thereafter.
  A [nearby point](CommonRay/NearZero.lean) forces each condition
  at zero. A [fixed pair](CommonRay/FarTest.lean) forces the one at
  infinity. `off_pole` proves a rise assuming only this convergence,
  nonzero mass and positive times.
* `fractional` proves convergence off the pole and a rise for
  [every Mellin exponent](CommonRay/Fractional.lean) $\beta>0$.
  `mean_zero` proves the [Haar integral and normalization](CommonRay/Fubini.lean).
  `green` gives the [distributional Green identity](CommonRay/Green.lean)
  on all intrinsic $C^2$ tests. `multiplier` gives the factor
  $\mu^{-\beta}$ on every [positive eigenmode](CommonRay/Eigen.lean)
  with $-\Delta f=\mu f$. Each integral kernel gets its own
  increasing segment.
* `schedule_geometry` gives the [rational directions](CommonRay/Straight.lean)
  in dimension $n=\ell+2$, including the speed change to arclength.
  Put $u=1/(k+1)$ and $y=1/(\ell+1)-u$. In turns the entries are
  $y,1,0,\ldots,0$ minus their average. Then `schedule_times`
  gives a derivative bound $c u e^{-\lambda t}$ in the parameter
  $r\in[1-u^2,1]$ for all large $k$ and all $t\ge\tau$.
  The [bound for each time cutoff](CommonRay/TimeWedge.lean)
  and [the bound for each measure](CommonRay/MixWedge.lean)
  hold in a larger triangle of width proportional to $u$.
* The [same list](CommonRay/Schedule.lean) works in `schedule_mixture`,
  `schedule_finite` and `schedule_fractional`. In particular the
  index in these statements can depend on the measure or Mellin
  exponent. The joint results below remove the dependence on
  positive order. The
  `schedule` result allows any $u_k>0$ tending to zero and
  $v_k>0$ with $v_k/u_k\to0$. See [the two conditions](CommonRay/Series.lean)
  for the width and the slope. All these directions use the first edge.

### The exact degree criterion

[DegreeStatement.main](DegreeStatement.lean) assumes $2\le n$ and
$0<t$. It gives a metric realization on SU(n), the normalized
heat kernel with uniqueness and, for each pole, both equivalences

$$
\text{nonincrease on every minimizing segment}
\quad\Longleftrightarrow\quad n\le3
\quad\Longleftrightarrow\quad
\text{strict decrease on every nonconstant minimizing segment}.
$$

For $n\ge4$ the conclusion includes an interval of strict increase.
See `any_solution` for a solution specified just by the PDE and
point source, and `all_segments` and `strict` for the quantifiers on
isometric intervals. The same distinction holds for positive mixtures
at positive radii, including the Green kernel. See
[Appendix C](../paper/su-n-heat-kernel.pdf#page=49) of the group paper.

* [The column estimate](SmallRanks/Columns.lean) controls the sum of
  squares of real spherical angles by the squared distance. Equality
  for the two halves of a short diagonal segment forces
  [a unique midpoint](SmallRanks/Midpoint.lean). Iteration and
  [continuation](SmallRanks/Increment.lean) give [a fixed diagonal
  representation](SmallRanks/Shape.lean) of any isometric interval,
  with a [minimal traceless lift](SmallRanks/Width.lean). There is no
  initial smoothness assumption in this step.
* In degrees two and three start with the powers of
  $n+\operatorname{Re}\operatorname{tr}$. These are
  [finite character sums](SmallRanks/Peak.lean). Normalize the powers
  by their integrals to [approximate a point source](SmallRanks/Testing.lean).
  Multiplying by a [Weyl denominator](SmallRanks/Gauges.lean) turns
  the evolution into a flat heat equation after including the
  corresponding scalar exponential in the denominator.
* On the triangle $0\le3y\le x\le\pi$, use the two derivatives
  of the evolving function, each times the time-dependent denominator.
  They vanish on $3y=x$ and $x=\pi$. At $y=0$ the vertical component
  vanishes and the horizontal one is even under reflection.
  At a possible positive maximum of either,
  [subtract the value times the denominator](SmallRanks/Curvature.lean)
  before differentiating. The off-diagonal signs and negative row
  sums in the [two derivative equations](SmallRanks/Rows.lean)
  exclude that maximum by the [comparison argument](SmallRanks/Barrier.lean).
  The [chamber inequalities](SmallRanks/Chamber.lean) imply
  nonincrease on rays. [Analyticity and separation from the pole](SmallRanks/NoPlateaus.lean)
  give strict comparison. This last step makes no assertion about
  a strict derivative at every radius.
* [Dichotomy](SmallRanks/Dichotomy.lean) combines the positive cases
  with the winding argument in degree four and above. For positive
  mixtures, [absolute convergence near the pole](SmallRanks/Centering.lean)
  already forces the exact two tails and integrable change of
  subtraction. [Integration](SmallRanks/Average.lean) preserves the
  comparison at positive radii in the low degrees.

### Analyticity and the value at the pole

[RegularityStatement.main](RegularityStatement.lean) concerns the function

$$
(a,x)\mapsto \int (K_t(a,x)-\rho(t))\,d\nu(t)
$$

with a nonzero positive measure on positive times. The hypothesis
`Along` asks for absolute integrability along **one** sequence of
off-diagonal pairs approaching a point on the diagonal. In `criterion`
this is equivalent to integrability of $\exp(-b/t)$ near zero for
every $b>0$, of $\exp(-\lambda t)$ at infinity and of
$\rho-\mathbf1_{[1,\infty)}$ over the whole time range.
Here $\lambda=(n^2-1)/n$. [Translation](AnalyticMix/Local.lean)
allows both points to move. The result then holds at every pair
away from the diagonal and gives joint real analyticity there.

[Analytic changes of charts](AnalyticMix/Change.lean) use the same
exponential coordinates as `MetricStatement`. A [complex bound](AnalyticMix/FieldGrowth.lean)
and the real short-time decay propagate into a complex neighborhood
by a [half-disk estimate](AnalyticMix/Barrier.lean). A [power-series
integration theorem](AnalyticMix/Integral.lean) handles the integral.
At the pole, [the diagonal comparison](AnalyticMix/Scale.lean)
gives a continuous extension exactly when $t^{-(n^2-1)/2}$ is
integrable on $(0,1)$. In that case there is a strict peak. Otherwise
[the limit is positive infinity](AnalyticMix/Continuity.lean).
For a [positive inverse power](AnalyticMix/Mellin.lean) the threshold
is $\beta>(n^2-1)/2$, with divergence at equality.

### The two widths on the first edge

[WidthStatement.main](WidthStatement.lean) proves both directions of
[Theorem 8.1](../paper/short-rises.pdf#page=14) for $j=1$ with
$d=n-2\ge2$. Write $u_k>0$ for displacement from the projection
in turns, $u_k\to0$, and $0<v_k\le1$ for the terminal width
as a fraction of the distance. Even [a weak endpoint comparison](FootCurvature/Equivalence.lean)
for arbitrarily small fixed times and all sufficiently large $k$
is equivalent to $v_k/u_k\to0$. The index may depend on the time.
That condition suffices for a strictly positive slope on the whole
interval uniformly above each positive time cutoff, and for each
admissible mixture.

* The [short-time distance test](FootCurvature/Collapse.lean) first
  forces $v_k\to0$. With $p=1/(d+1)$, let $A_t$ be minus the edge
  derivative of the log density at $p$ and $C_t$ its radial second
  derivative there. The [endpoint test](FootCurvature/ChordLimit.lean)
  and [slope test](FootCurvature/Linear.lean) use derivatives of the
  density itself. At the foot the radial derivative vanishes, so the
  ratio $A_t/C_t$ is unchanged by this convention.
* A [Laurent coefficient](FootCurvature/Extraction.lean) selects
  winding one. The [leading determinant](FootCurvature/Initial.lean)
  and [derivative ratios](FootCurvature/Selected.lean) give the
  [curvature limit](FootCurvature/Rate.lean)
  $t^2 C_t\to 4\pi^4d/((d+1)^2(d+2))$. Meanwhile
  [the edge derivative](FootCurvature/Physical.lean) has a finite
  nonzero limit. These estimates give [necessity](FootCurvature/Necessity.lean).
* At fixed small time the [two local crossings](FootCurvature/Crossings.lean)
  have widths asymptotic to $u A_t/C_t$ for zero slope and
  $2u A_t/C_t$ for equal height. `unique` spells out the sign on
  either side of each crossing. The joint expansion when the time
  also varies is a separate argument in the paper.

### Common intervals for families of measures

[OrderStatement.interval](OrderStatement.lean) gives one unit-speed
minimizing segment at each pole and one closed subinterval with
a positive lower bound on the derivative of **every** positive
inverse power. A constant independent of the order multiplies
$\lambda^{-\beta}-(2\lambda)^{-\beta}$. The statement `explicit`
uses the rational list and includes the extra factor $1/(k+1)$.
See [Theorem 8.3](../paper/short-rises.pdf#page=19).

* [Weight](JointRays/Weight.lean) uses $e^{-b/t}$ before time one
  and $e^{-\lambda t}$ thereafter. A lower bound on the fraction
  of this weighted mass above a positive time gives a [uniform
  rising interval](JointRays/Uniform.lean). Every admissible base
  measure works simultaneously with all its admissible reweightings
  by [nonnegative nondecreasing functions](JointRays/Tilt.lean).
  The [width criterion](JointRays/FamilyTest.lean) remains sharp
  with this quantifier.
* For [every real order](JointRays/RealOrder.lean) use the weight
  $t^{\beta-1}dt$ and subtract $\mathbf1_{[1,\infty)}(t)$.
  The [positive case](JointRays/AllPowers.lean) also gives the
  centered, Gamma-normalized powers, by [a scalar estimate](JointRays/Normalize.lean).
  For a set of real orders both the existence of one rising interval
  and the weaker reversed comparison at two fixed distinct positive
  distances are [equivalent to boundedness below](JointRays/Criterion.lean).
  Necessity follows from the [distance limit](JointRays/Distance.lean)
  for inverse moments, including on the cut locus.

### Scope boundary

The [geometric theorem](GeometricStatement.lean) is a separate
implication for class solutions with arbitrary positive pole strength.
The [classical construction](KernelStatement.lean) proves existence,
uniqueness, positivity, off-diagonal decay and Haar normalization in
matrix coordinates. It works with the sum of exponential second
derivatives for the negative-trace metric and lengths of actual
matrix paths. [The intrinsic proof](MetricStatement.lean) defines
the Laplace–Beltrami operator by its coordinate divergence formula,
then derives the matrix equation. There is no comparison to a
separate pre-existing heat kernel library. The alternative Peter–Weyl argument in Appendix A
is external. The global symmetric-space classification,
moving-zero asymptotics,
the quantitative margin of Appendix E and
higher total positivity results are outside this development.
The short-time limit for fixed comparisons does not assert a
uniform sign for a derivative along an entire fixed ray. The
general fixed-ray theorem, the sharp onset and the optimal width
in the [short-time paper](../paper/short-rises.pdf) use the analytic
proofs there. In particular the two-term width and onset expansions
in Theorem 8.2 are separate from the fixed-time local limits in
`WidthStatement`. The [complete SU(4) ray](../paper/short-rises.pdf#page=21)
uses separate finite bounds in Python. The SO and Sp comparisons,
central transitions and Morse–Bott results of the group paper
remain outside Lean.

## Earlier bounds

The file [HeatKernel.lean](HeatKernel.lean) checks the **arithmetic of the fixed large-time witness**
in Proposition 4.1 of the [paper](../paper/su-n-heat-kernel.pdf).

| Lean declaration | Statement |
| --- | --- |
| `xstar_sum` | The four angles sum to zero. |
| `xstar_minimal` | The witness satisfies all the lattice inequalities of Lemma 2.1. |
| `S_xstar_closed_form` | S(x*) = 2(6−2π) cos(2) sin(4). |
| `S_xstar_neg` | S(x*) < 0. |
| `counterexample` | The zero sum, inequalities and sign hold jointly. |
| `counterexample_pad` | These statements hold after padding to 4 + m coordinates. |

The witness lies within π of the common center 2−π. The proof uses
the zero sum of the integer shifts and |k| ≤ k² for an integer k.
All trigonometric signs follow from 3 < π < 4.

The predicate `IsMinimalDirection` encodes the inequalities. Zero sum is
a separate conjunct. Theorems `not_isMinimalDirection_four` and
`S_pos_somewhere` check that neither part of the construction is vacuous.

The separate [Bounds.lean](Bounds.lean) checks selected real inequalities.

| Lean declaration in HeatKernel.Bounds | Statement |
| --- | --- |
| `amplitude_sign` | The final trigonometric inequality of Proposition 5.1 for m = 3 or m ≥ 4. |
| `constants`, `exp_lower`, `q_upper` | Bounds on π², 4π√3, exp(13/2) and exp(−t/4) at t ≥ 1. |
| `gaussian_bound` | The bound on the weighted exponentials for integer powers from 0 through 4. |
| `shortest_lower`, `small_tail_constants` | The nearest-shell quadratic exceeds 9 and the numerical tail constants satisfy the stated inequalities. |
| `spectral_bounds` | The inequalities for the first two layers, the bound on the third, and the geometric ratio for 0 ≤ q ≤ 39/50. |

For the [rank-one paper](../paper/rank-one.pdf), [RankOne.lean](RankOne.lean)
checks four further statements under the hypotheses in that file.

| Lean declaration in HeatKernel.RankOne | Statement |
| --- | --- |
| `slope` | A bound on the second derivative controls the difference between a tangent slope and the secant from zero. |
| `trig` | Both inequalities involving the cotangent in the maximum calculation of Proposition 2.1. |
| `reaction` | After multiplication by sin² r the combined singular terms for a cotangent drift are nonpositive at a positive maximum, given the slope bound. |
| `four_distances` | A nondecreasing concave cost vanishing at zero satisfies the four-distance estimate, given the squared-distance bound. |

These earlier files check only the stated ingredients. They do not
derive their starting polynomial expressions from the heat kernel.

## Build and audit

The Lean toolchain and mathlib are pinned at v4.32.2. With
[elan](https://github.com/leanprover/elan) installed, run in this directory.

```
lake exe cache get
lake build
lake env lean OrderImportAudit.lean
lake env lean OrderAudit.lean
lake env lean OrderStatement.lean
lake env lean WidthImportAudit.lean
lake env lean WidthAudit.lean
lake env lean WidthStatement.lean
lake env lean AnalyticImportAudit.lean
lake env lean AnalyticAudit.lean
lake env lean RegularityStatement.lean
lake env lean RankImportAudit.lean
lake env lean RankAudit.lean
lake env lean DegreeStatement.lean
lake env lean CommonImportAudit.lean
lake env lean CommonAudit.lean
lake env lean CommonStatement.lean
lake env lean MetricImportAudit.lean
lake env lean MetricAudit.lean
lake env lean MetricStatement.lean
lake env lean KernelImportAudit.lean
lake env lean KernelAudit.lean
lake env lean KernelStatement.lean
lake env lean ImportAudit.lean
lake env lean FirstFootAudit.lean
lake env lean FirstFootStatement.lean
lake env lean MatrixStatement.lean
lake env lean SpectralStatement.lean
lake env lean HeatStatement.lean
lake env lean GeometricStatement.lean
lake env lean CentralStatement.lean
lake env lean GapStatement.lean
lake env lean ArcStatement.lean
lake env lean IndexedStatement.lean
lake env lean SharpStatement.lean
lake env lean CycleStatement.lean
lake env lean IntegerStatement.lean
lake env lean Audit.lean
lake env lean Bounds.lean
lake env lean RankOne.lean
```

The first command fetches mathlib binaries on a fresh checkout.
[FirstFootStatement.lean](FirstFootStatement.lean) is a standalone
consumer that expands the ordered zeros, CDF, full support, normalization,
absolute convergence, strict sum, mixed derivative, zero limit,
strict signs, two interior values and the traceless Gaussian sum.
The 18 checks include the interval of increase, the integral of the first moment deficit
and the exact range of the corrected ratio.
From the repository root, [the audit script](../verify/check_first_foot.py)
builds the library and verifies the named dependency reports, including the
matrix, spectral, moment, geometric, central, arc, indexed, sharp, cycle
and integer statements.

```
python verify/check_first_foot.py
python verify/check_first_foot.py --fresh
python verify/check_matrix_heat.py --fresh
python verify/check_metric_heat.py --fresh
python verify/check_common_ray.py --fresh
python verify/check_small_ranks.py --fresh
python verify/check_analytic_mix.py --fresh
python verify/check_foot_curvature.py --fresh
python verify/check_joint_rays.py --fresh
python verify/check_proof_paths.py
```

The `--fresh` flag runs `lake env leanchecker --fresh --verbose` on
the corresponding library. It replays all declarations including
imports into an empty Lean environment. This uses the same Lean
kernel and can take several minutes.

[Checking the same terms in other implementations](../verify/EXTERNAL.md)
is optional. The driver compiles unmodified copies of the nineteen
readers, replays their joint imports and sends the logical declarations
to Nanoda. Its negative control substitutes a proposition for its proof
in a disposable export. This step leaves the Lean files untouched.
[In the recorded run](../submission/verification/external-kernels.txt),
Nanoda checked 81,325 declarations and rejected the altered copy.
Lean4Lean replayed the entire import graph including unused imports.
Both reports included all 1,168 requested theorem names.

[ImportAudit.lean](ImportAudit.lean) uses [ProofAudit.lean](ProofAudit.lean)
to walk the kernel
expressions of every declaration in the 885 FirstFoot modules and
the root import, including private and generated declarations.
It checks 9,603 starting declarations (7,820 theorem entries)
and follows 71,983 distinct constants in their dependency closure.
It rejects any further axiom. The Python script checks that every
FirstFoot source file occurs in the import graph.

[FirstFootAudit.lean](FirstFootAudit.lean) prints the dependencies of 2,615 selected results.
The twelve standalone statement files check 85 further declarations.
[KernelAudit.lean](KernelAudit.lean) and [KernelStatement.lean](KernelStatement.lean)
add all 279 named theorems of MatrixHeat and 14 reader statements.
[KernelImportAudit.lean](KernelImportAudit.lean) walks both libraries
together. It starts at 10,185 declarations (8,280 theorem entries)
across 951 modules, including the two roots, and reaches 73,559
constants. [The second script](../verify/check_matrix_heat.py) compares
the actual module list with both source trees and checks the named list
against the new library's source files.

[MetricAudit.lean](MetricAudit.lean) covers all 145 named theorems
of MetricHeat. [MetricStatement.lean](MetricStatement.lean) adds
11 reader statements. [The third script](../verify/check_metric_heat.py)
checks both reports and verifies coverage of all three trees by
[MetricImportAudit.lean](MetricImportAudit.lean). There are 981
modules with the roots included, 10,526 declarations, 8,573 theorem
entries and 78,151 constants in the joint dependency closure. The
three named reports cover 3,039 results, plus 110 reader statements.

[CommonAudit.lean](CommonAudit.lean) covers 313 further results and
[CommonStatement.lean](CommonStatement.lean) adds 23 reader statements.
[The fourth script](../verify/check_common_ray.py) checks names and
the coverage of all four trees by [CommonImportAudit.lean](CommonImportAudit.lean).
The joint audit covers 1,048 project modules, 11,186 declarations,
9,142 theorem entries and 78,977 reachable constants. The four
named reports cover 3,352 results, plus 133 reader statements.

The four further libraries extend that audit cumulatively. The
two last columns count names added by that library and its reader.
The module and declaration counts include the roots and generated
entries. “Reachable” includes the dependency closure.

| Library and driver | Modules | Declarations | Theorem entries | Reachable | Named | Reader |
|---|---:|---:|---:|---:|---:|---:|
| [SmallRanks](../verify/check_small_ranks.py) | 1,096 | 11,697 | 9,539 | 79,532 | [231](RankAudit.lean) | [17](DegreeStatement.lean) |
| [AnalyticMix](../verify/check_analytic_mix.py) | 1,121 | 11,881 | 9,700 | 79,825 | [101](AnalyticAudit.lean) | [14](RegularityStatement.lean) |
| [FootCurvature](../verify/check_foot_curvature.py) | 1,158 | 12,211 | 9,988 | 80,162 | [139](WidthAudit.lean) | [14](WidthStatement.lean) |
| [JointRays](../verify/check_joint_rays.py) | 1,177 | 12,339 | 10,097 | 80,308 | [69](OrderAudit.lean) | [17](OrderStatement.lean) |

Across all eight libraries the named reports cover 3,892 results,
plus 195 reader statements. [OrderImportAudit](OrderImportAudit.lean)
visits the entire project proof tree. To replay that tree once,
use `python verify/check_joint_rays.py --fresh` after fetching the
cache. The previous seven checks add the individual named lists
and reader audits.

[The path check](../verify/check_proof_paths.py) also inspects actual
theorem proof expressions for 1,577 direct references. Start at
`MetricStatement.main` and follow `MetricHeat.rise`, `MatrixHeat.rise`, `spectral_rise`,
`matrix_rise` and `radial_examples`, then take the branch through
`spatial_negative`, `spatial_strictAntiOn`, `mixed_neg` and
`mean_lt_one`. This is the very bound used by
`FirstFootStatement.conclusion`. The check continues to the
conditional signs, contour and block estimates. Other branches
lead to Weyl integration, the generator, uniqueness, the length
comparison and the conversion to arclength. In the Riemannian
part, follow `Axes.isometry` to `Axes.arcEDist` and `Axes.distance_le`,
and `intrinsic_heat` to `Axes.all_frames` and `Axes.contract`.
For the common interval start at `CommonStatement.main`. Follow
`CommonRay.common` to `select_interval`, `select_endpoint`,
`strict_edge` and `finite_edge` to see where `profile_negative`
uses the same `spatial_negative`. For the rational list,
`schedule_times` uses `time_terminal`, `endpoint_rate` and
`strict_edge`. The path through `schedule_mixture` passes through
`mix_terminal`, `mean_rate`, `mean_foot` and `finite_edge`.
For the two lower degrees follow `DegreeStatement.main` to
`SmallRanks.main` and `degree`, then the reductions for isometric
segments and diagonal rays. For the order criterion start from
`OrderStatement.orders` and compare `sufficient_lower` with
`necessary_lower`. These paths are a selection from the full
dependency graph checked by the eight import audits.

The earlier audit, Bounds.lean and RankOne.lean check 13, 8 and 4 results
respectively. Every declaration in these audits should report
only `[propext, Classical.choice, Quot.sound]`. In particular the list
must contain neither `sorryAx` nor `Lean.trustCompiler`.
