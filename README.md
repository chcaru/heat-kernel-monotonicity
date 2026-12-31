# Heat kernel monotonicity

## Current preprints · v1.0

[Download the two-paper release](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/su-pair-v1.0) · [Sources and reproduction guide](su-pair/) · [Theorems and proof coverage](su-pair/VERIFY.md)

| Paper | Result | Files |
|---|---|---|
| **01** | On SU(n) for every n ≥ 4 and every positive time, the heat kernel rises along part of a minimizing geodesic before the cut. | [PDF](su-pair/paper/su-projections.pdf) · [TeX](su-pair/paper/su-projections.tex) |
| **02** | The heat kernel decreases strictly on SO(N), Sp(r), SU(2) and SU(3). The paper also identifies critical sets, trace levels and the first central transition. | [PDF](su-pair/paper/su-n-heat-kernel.pdf) · [TeX sources](su-pair/paper/) |

For these editions use **[su-pair/](su-pair/)**. It contains the shared Lean proofs and the additional [classical group](su-pair/lean/ClassicalGroups/Decrease.lean), [central transition](su-pair/lean/ClassicalGroups/AllCenters.lean) and [spin](su-pair/lean/SpinCover/SpinResult.lean) proofs. Paper 02 uses 01 for the formal obstruction in higher SU degrees. Both preprints disclose substantial AI involvement. The checks are internal and do not cover every written argument.

## Paper 03 · Compact symmetric spaces · v2.0

[Preprint](symmetric/paper/classification.pdf) · [Independent release](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v2.0) · [Lean statements](symmetric/lean/ClassificationStatement.lean) · [Verification guide](symmetric/VERIFY.md)

If the heat kernel is nonincreasing on every shortest path from its pole at infinitely many distinct positive times, it decreases strictly along every nonconstant such path at every positive time. [Paper 03](symmetric/) gives the classification on compact connected globally Riemannian symmetric spaces, including arbitrary flat tori and quotients that couple factors.

Lean proves Theorems 1.1–1.3 and 12.1 from the smooth metric and point symmetries, with a separate construction for any full discrete lattice. It also proves the differentiated expansion in Lemma 11.1. See the [statement guide](symmetric/STATEMENTS.md) and [proof map](symmetric/MANIFOLD.md). The [v1.0 checkpoint](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v1.0) preserves the earlier conditional form. This AI-generated preprint has not undergone independent peer review.

## Development history and other manuscripts

The original collection below retains its paths and numbering. Its top-level `paper/` copies of 01–03, numerical records, proof counts and proposed submission material describe earlier work. Use [su-pair/](su-pair/) for the two-paper release and [symmetric/](symmetric/) for paper 03.

[Main proof](paper/su-projections.pdf) · [Proof map](results/su-projections.md) · [Lean classification](lean/DegreeStatement.lean) · [Submission guide](SUBMISSION.md) · [All papers](PAPERS.md) · [Searchable catalogue](submission/RELATED.md)

**On $\mathrm{SU}(n)$ for every $n\ge4$ and every $t>0$, the heat kernel increases along part of a minimizing geodesic.** The same direction works for every pole at that time. The [single proof in all degrees](paper/su-projections.pdf) shows that the first winding mean satisfies $\mathbb E L_1<1$. Its deficit controls the time derivative of a spatial slope on the edge, and a displacement from the perpendicular projection turns that slope into an increase before the cut.

[FirstFootStatement.conclusion](lean/FirstFootStatement.lean) constructs the law and proves the strict mean bound. [KernelStatement.main](lean/KernelStatement.lean) constructs the unique classical heat kernel for Haar probability. [MetricStatement.main](lean/MetricStatement.lean) proves the rise from each pole on a smooth isometric copy of a real interval. It uses the same Riemannian metric for the coordinate Laplace–Beltrami formula and mathlib’s path distance. See the [scope and reproduction guide](lean/README.md).

To see the three central claims without any definitions from the
proof libraries, read the [questions](submission/ReviewQuestions.lean).
They define the winding statistic by Gaussian sums and the heat
equation by matrix exponentials, then give the formula connecting
the two. The [answers](submission/ReviewAnswers.lean) prove the
claims. Run `python submission/check_questions.py --fresh` after
[fetching the mathlib cache](lean/README.md#build-and-audit).

[DegreeStatement.main](lean/DegreeStatement.lean) also resolves the
two lower degrees. For $n\ge2$, even one positive time with
nonincrease on every minimizing geodesic is possible exactly for
$n=2,3$. In those degrees the comparison is strict at all times
on every isometric interval from the pole. See
[Appendix C of the group paper](paper/su-n-heat-kernel.pdf#page=49).

For a concrete example on SU(4), [Proposition C.7](paper/su-projections.pdf#page=42)
gives a fixed ray and a derivative bound on its final half percent for
every $t\ge3/2$. The [calculation](results/su-projections.md#a-fixed-ray-and-a-moving-minimum)
also locates a moving minimum. The [Lean proof](submission/SU4/Answer.lean)
starts from the [same point-source equation](submission/SU4/Question.lean).
Run `python submission/check_witness.py --fresh` to verify it.
For the all-degree theorem, the
[additional checks](verify/EXTERNAL.md) export the formal proofs
and replay all nineteen reader files.

For **every positive cutoff** one direction and one closed interval
work at all later times. [Theorem 7.1](paper/short-rises.pdf#page=10)
gives an exponential lower bound in arclength. A fixed pair of
points at distinct distances cannot witness even a weak reversal
down to time zero. [The Lean proof](lean/CommonStatement.lean)
gives one [explicit list of rays and intervals](paper/short-rises.pdf#page=14).
It works eventually for each positive cutoff and for each nonzero
positive heat mixture with absolute convergence off the pole,
including the Green kernel. In fact,
[one interval works simultaneously](paper/short-rises.pdf#page=19)
for **every positive power of the inverse Laplacian**. See
[the common order result](lean/OrderStatement.lean).

The [classical groups paper](paper/su-n-heat-kernel.pdf) gives a second, analytic proof by cases. On SU(2) and SU(3) the heat kernel
decreases strictly along every nonconstant shortest path from the
pole. On each SU(n) for n ≥ 4, at each positive time some shortest
path has an interval of strict increase. For n ≥ 5 we also locate
a change from a local minimum through a saddle to a local maximum
at a fixed central point. In degree four the point stays a local minimum,
as follows analytically by lifting the antipode of SO(6).

[Combined paper](paper/su-n-heat-kernel.pdf) · [Earlier central transition note](paper/su-uniform.pdf) · [Source](paper/su-n-heat-kernel.tex) · [Shared sections](paper/su-center-sections.tex) · [Verification guide](results/su-uniform.md)

### A heat kernel test for beta scale mixtures

[Paper](paper/winding-averages.pdf) · [Source](paper/winding-averages.tex) · [Proof and checks](results/winding-averages.md)

Which averages of the increment $\mathbb E L_{j+1}-\mathbb E L_j$
are bounded by one at every degree, turn and time? On the inverse-time
scale the answer is exactly the laws of $UV$ with $U$ uniform on
$[0,1]$ and independent of $V\ge0$. Just the pair $j=1,2$ suffices
in unbounded degrees near the right endpoint. The same test can
recover a signed time measure. Other derivatives characterize every
beta scale mixture.

The instantaneous bound fails. At sufficiently short physical times,
each pair with $0\le j<n-1$ and $2j+2\ne n$ breaks it on exactly
one interval of turns. The middle pair in even degree and the pair
across the period keep the strict bound. The paper locates both ends
of the negative interval, including degrees where the first
displacement from the midpoint cancels.

### Cyclic variation and order-preserving couplings for circle heat zeros

[Paper](paper/cyclic-order.pdf) · [Source](paper/cyclic-order.tex) · [Proof and checks](results/cyclic-order.md) · [Lean velocity theorem](lean/GapStatement.lean)

For a graph on points of a circle, the optimal contraction rate
per vertex for cyclic variation, over all finite samples, is the
antipodal interaction minus twice its upward variation. Decreasing
interactions admit a coupling by maps preserving cyclic order.
For two heat determinants, the coupling contracts differences of
the normalized gaps over unions of any number of arcs.

Near equal spacing, all these discrepancies have the same sharp
expansion through the first term sensitive to the spectrum. That
term cancels in degrees congruent to two modulo four and is
positive in the other degrees. A separate comparison proves that
each individual unnormalized gap has strictly positive derivative.

### A convergent expansion at the cut locus of SU(n) uniform in the degree

[Paper](paper/cut-expansion.pdf) · [Source](paper/cut-expansion.tex) · [Proof and checks](results/cut-expansion.md)

When the distinct eigenangles stay separated, the logarithm
of the shortest contribution has a **convergent series in nt**
on a disk independent of the degree. Arbitrary multiplicities
are allowed. The longer lifts contribute a relative error
exponentially small in inverse heat time.

At fixed multiplicity proportions, the corrected log heat per
extreme pair has an expansion in even inverse powers of n with
a factorial bound on the error. At sufficiently small nt the
correction decreases as the spectrum is replicated. The paper
also computes every internal zero gap and the first four
coefficients of the mixed zero on the central edges. The
fourth changes sign, including within degree 24.

### Third derivatives of bridge probabilities and a time inequality on compact symmetric spaces

[Paper](paper/gap-derivatives.pdf) · [Source](paper/gap-derivatives.tex) · [Proof and checks](results/gap-derivatives.md)

At every degree the scaled winding covariance decreases even
when the point moves to **keep the winding means fixed**.
This includes the point on each consecutive central edge
where the winding mean equals its label. The result also
bounds the speed there.

The proof gives a third derivative inequality for a Gaussian
field on a graph. On compact symmetric spaces it classifies
a third derivative in heat time and gives the sharp leading
bound for heat between two isotropy orbits, including all
singular pairs.

### Endpoint comparison for radial bridges on compact symmetric spaces

[Paper](paper/radial-bridges.pdf) · [Source](paper/radial-bridges.tex) · [Proof and checks](results/radial-bridges.md)

Exactly on the simply connected spaces with longest restricted
root multiplicities at least two, one can couple radial bridges
so that distances along the paths are bounded by linear interpolation
of the endpoint distances. The proof also classifies a mixed
derivative of orbit-averaged heat. On SU(n) all winding classes of
circular noncolliding bridges admit a common coupling. The increments
form a path of doubly stochastic matrices.

### Sharp covariance comparison for Dirichlet bridges and ground states

[Paper](paper/bridge-covariance.pdf) · [Source](paper/bridge-covariance.tex) · [Proof and checks](results/bridge-covariance.md)

In a convex domain of diameter D, the **bridge from zero to zero**
in (−D/2,D/2) bounds the absolute covariance of two
1-Lipschitz observations on a Dirichlet bridge at arbitrary times,
including with a convex potential. The sharp constant for the mixed
derivative of log heat is the central value on the same interval.
The stationary limit gives sharp bounds on ground-state variance
and on the second derivative of the lowest eigenvalue.

### Convex log ratios of characters and the mixed Hessian of spherical functions

[Paper](paper/character-ratios.pdf) · [Source](paper/character-ratios.tex) · [Proof and checks](results/character-ratios.md)

The ratio of two Schur polynomials is log convex in logarithmic
variables **exactly when the difference of their partitions is
weakly decreasing**. The result compares complete covariance
matrices of tilted weights and extends to Weyl characters,
Jack polynomials for 0 < α ≤ 1, and two continuous families
of spherical functions.

The mixed Hessian of the logarithm of the unitary orbital integral
in its two spectra is a strictly positive doubly stochastic matrix.
The general bound uses the convex hull of the reflection group.

### Strict monotonicity of the matrix Harnack expression on compact symmetric spaces

[Paper](paper/heat-hessian.pdf) · [Source](paper/heat-hessian.tex) · [Proof and checks](results/heat-hessian.md)

For heat from a point, the Hessian of log heat plus the metric
divided by twice the heat time has **negative definite time
derivative** exactly on the spaces in the heat and bridges
classification. The estimate extends to heat from an isotropy
orbit and to Euclidean Hessians in normal coordinates.

On SU(n) this proves the sharp inverse-time bound in every
torus direction. The vector of winding means is a gradient
diffeomorphism on the trace-zero space preserving every
alcove face. A Brownian bridge comparison controls each
individual gap between consecutive eigenangles. A tangent
space limit gives a covariance comparison for tilted orbital
measures.

### Heat kernel concavity and Brownian bridge comparison on compact symmetric spaces

[Paper](paper/time-concavity.pdf) · [Source](paper/time-concavity.tex) · [Proof and checks](results/time-concavity.md)

The heat kernel divided by the shifted shortest Gaussian
is strictly increasing and strictly log concave in inverse time
at every point exactly when the space is simply connected and
the longest restricted roots of every irreducible factor have
multiplicity at least two. Equivalently, every Brownian bridge
admits a coupling with the matching Euclidean bridge that
keeps its distance from the pole smaller at all interior times.
For SU(n) the coupling controls every proper partial sum of the
ordered eigenangles of a shortest traceless logarithm.

The smallest shift for **both monotonicity and log concavity**
is one sixth of scalar curvature. A change of clock also gives
coordinatewise path order at different durations, including for
the principal angles on quaternionic Grassmannians.
At the spectral shift, inverse-time log concavity survives
removal of the **full** power contributed by the shortest
geodesics at the cut locus. Two independent endpoint scales
give the sharp leading coefficient as a strict upper bound.

### Heat on all consecutive central edges of SU(n)

[Combined paper](paper/su-projections.pdf) · [Source](paper/su-projections.tex) · [Proof and checks](results/su-projections.md) · [Earlier extension](paper/su-feet.pdf)

For n ≥ 4 write m = n−1. On the edge from central vertex j to
vertex j+1, the perpendicular from the identity meets the edge
at D = j/m. These points form the nonidentity center of the
embedded SU(m). At **every positive time**, the logarithmic edge
slope and its inverse-time derivative both have sign **2j−m**.
The proof compares consecutive degrees and controls simultaneous
reversals of reflected weights by a differential inequality for
blocks of zeros. Theorem 7.1 bounds the smallest gap $d$ by
$3d+\sinh d\ge 8T/n$ and the spread of the interaction potentials
by **1/8**. The paper bounds the winding mean on a whole
segment before each left foot, with the reversed comparison
on the right.

The combined paper computes the exact total change of that slope
and gives sharp bounds at every time. It locates the point on the
edge where the winding mean reaches j for both small and large T.
For large T this point is **1/2 − (m−2j)/(2T) + O(T⁻²)**.
[Lean verifies both families of segments](lean/README.md#sharp-left-and-right-segments),
the exact integral and the sharp slope and ratio ranges. The
[projection statements](lean/CycleStatement.lean) include the symmetric
case. For every integer label the [law and its symmetries](lean/IntegerStatement.lean)
give an integrated comparison. The successive differences of the
deficits $j-\mathbb E L_j$, averaged over $[0,T]$, are positive and
sum to one over a period. The [instantaneous differences](paper/winding-averages.pdf)
can change sign. [CentralStatement.lean](lean/CentralStatement.lean) relates the determinant and its derivatives to the classical group kernel.

### Total positivity of the edge law and a Hessian inequality on SU(n)

[Paper](paper/su-order.pdf) · [Source](paper/su-order.tex) · [Proof and checks](results/su-order.md)

For **every n ≥ 2 and every positive time**, the winding mean is
strictly increasing in the moving turn D, even with arbitrary
fixed values of the other turns. Each cumulative probability
has strictly negative derivative. The masses and the negatives of
the cumulative derivatives form strictly totally positive kernels
of every order. This gives the sharp directional inequality
$\partial_T\partial_D^2\log F> -2(n-1)/n$ for heat.

On every inner central edge, the corrected minimum and the zero
of the mixed derivative are now both **unique on the whole edge
for all times**. The proof removes any finite list of roots in
a walk model before taking a Gaussian limit. It uses no degree
cutoff or sign certificate.

### Threshold laws for clusters of angles on SU(n)

[Paper](paper/su-thresholds.pdf) · [Source](paper/su-thresholds.tex) · [Proof and checks](results/su-thresholds.md)

At short heat times one threshold recovers the entire local
cluster of retained angles. For a known index, a cluster of
size k needs exactly k call prices. Repeated angles are
allowed. The neighboring zeros control rare events and the
logarithmic variance. On SU(3) a changing angular gap can
leave the limit law unchanged while changing the limiting
variance by any nonnegative amount. For each fixed degree,
every density has infinitely many peaks in each tail at
sufficiently short times and a single peak at sufficiently
long times.

### A covariance formula for inverse-time curvature on SU(n) and transport of winding laws

[Paper](paper/winding-flow.pdf) · [Source](paper/winding-flow.tex) · [Proof and checks](results/winding-flow.md)

For every n ≥ 2 and every point of SU(n), the logarithm of heat
after removal of the spectral shift and the shortest Euclidean
Gaussian is strictly increasing and strictly concave in inverse
time. The negative second derivative is four times a positive
covariance. The formula also holds on the cut locus. It gives
a strict comparison in convex order for the threshold laws
at two times and a matrix monotone ratio of tilted expectations.

### The winding transition for Brownian bridges on a circle

[Paper](paper/winding-limit.pdf) · [Source](paper/winding-limit.tex) · [Proof and checks](results/winding-limit.md)

A proposed solution of the periodic phase diagram in
[Buckingham and Liechty, Figure 4](https://arxiv.org/pdf/1707.07211#page=6).
Two moments of a discrete Gaussian determine the limiting mean
winding per particle for every drift and return time. In the open
transition the paper determines the probabilities on the integer
scale, including their phase. The response to drift oscillates
with degree. Its average distinguishes even and odd denominators
of rational winding fractions. The same calculation evaluates
the large-degree rate of heat on the center of SU(n).

### A theta deformation of the Mehler–Fock transform

[Paper](paper/theta-string.pdf) · [Source](paper/theta-string.tex) · [Proof and checks](results/theta-string.md)

The divisor-sum coefficient from the winding transition is the
density of a vibrating string with an explicit spectral measure.
A family of theta quotients connects it to the classical
Mehler–Fock transform. The paper gives a sharp heat kernel
supremum at every positive time.

### Motion on the central edges of SU(n) at all heat times

[Paper](paper/su-times.pdf) · [Source](paper/su-times.tex) · [Proof and checks](results/su-times.md)

For **all sufficiently large degrees, every positive heat time
and every nonsymmetric inner edge**, both the corrected minimum
and the zero of the winding deficit move strictly toward the
projection as heat time increases. The degree threshold is
independent of time. It is nonexplicit. A [separate finite proof](paper/su-motion.pdf)
covers degrees 4 through 12. A possible finite set of degrees
above 12 remains for the motion question.

The endpoint laws are uniform over **every degree from 4 on**.
At long scaled heat times they resolve an exponentially small
displacement. At short scaled heat times a quadratic describes
the minimum, its velocity and the distance still to travel.
The second term for the mixed zero includes a contribution from
the two neighboring gaps. In sufficiently large degree this
zero passes the final minimum before $s=2$. The bound $2$
is sharp, and in some smaller degrees the order at $2$ reverses.

### Critical motion on the central edges of SU(n) and Painlevé II

[Paper](paper/su-critical.pdf) · [Source](paper/su-critical.tex) · [Proof and checks](results/su-critical.md)

On **any compact interval of positive scaled inverse time**
$s=\pi^2/((n-1)t)$, including the transition at $2$, both
moving points approach the projection in physical heat time
on all nonsymmetric inner edges in sufficiently large degree.
In the critical limit near the first edge the mixed zero
is determined by two neighboring Hastings–McLeod solutions of
Painlevé II. The approximation controls relative error in
both location and velocity, also for growing labels.

### The first correction to heat on the central edges of SU(n)

[Paper](paper/su-bulk.pdf) · [Source](paper/su-bulk.tex) · [Proof and checks](results/su-bulk.md)

For $s=\pi^2/((n-1)t)$ in a compact range of positive values
away from $2$, **all nonsymmetric inner edges in sufficiently
large degree** exhibit strict motion of both the corrected minimum
and the mixed zero. The argument combines two large-degree
results. On regular compact sets a discrete Gaussian gives the
limiting locations and the first correction for each. The
correction equals a delay in $s$ determined by the variance.
The regular region includes $s=2$ at interior edge fractions.

### A moving angle and large winding numbers on SU(n)

[Paper](paper/su-saddle.pdf) · [Source](paper/su-saddle.tex) · [Proof and checks](results/su-saddle.md)

A uniform motion theorem for a **positive fraction of the edges**
at large degree. For every fixed $\epsilon>0$ the estimates hold
throughout $c=2\pi^2/((n-1)t)\ge4+\epsilon$. For fixed index and
fixed $c>4$, the zero of the mixed derivative approaches
$\tfrac12\sqrt{1-4/c}$. The paper computes its first correction
and the spacing of adjacent zeros. It also connects two-site and
discrete Gaussian laws for the total winding under a tilt.

### Recovery from one tail of a heat law on SU(n)

[Paper](paper/su-recovery.pdf) · [Source](paper/su-recovery.tex) · [Proof and checks](results/su-recovery.md)

The degree, time and fixed angle data are determined by cumulative
probabilities on **any infinite set of labels** of a single edge
law. On compact parameter ranges in known degree, **n consecutive
probabilities** sufficiently far in one tail suffice, and the count
is sharp. A second theorem recovers the data from the survival
of one threshold sampled at integer turns. The paper gives the
loss of accuracy for distant observations.

### Tilted beta means

[Paper](paper/beta-schwarz.pdf) · [Source](paper/beta-schwarz.tex) · [Proof and checks](results/beta-schwarz.md)

The limiting survival functions near a central vertex carry
a separate comparison theorem. For **all positive real beta parameters**
the paper classifies the Schwarzian sign of the scaled tilted
mean. For the survival functions it counts the crossings and
all critical points of the ratio. A crossing can move to infinity
at the inverse of the parameter gap. The Schwarzian zeros have
logarithmic escape rates.

### Two moving points on central edges of SU(n)

[Paper](paper/su-motion.pdf) · [Source](paper/su-motion.tex) · [Proof and checks](results/su-motion.md)

In degrees **4 through 12** the minimum of the corrected profile
moves strictly toward the perpendicular projection as physical
time increases. The zero of the mixed derivative stays farther
from the projection and moves the same way. In particular
**E[Lⱼ] < j at the moving minimum** on every left edge. The
proof checks two inequalities over all positive times, with
1,419,955 strict Bernstein coefficient tests. Independent expansion by
column subsets matched all 4,206 nonzero cofactor rows. A family of weighted
time integrals interpolates between the two motions.

### A strict mixed derivative on SU(n)

[Paper](paper/su-mean.pdf) · [Source](paper/su-mean.tex) · [Proof and checks](results/su-mean.md) · [Lean scope](lean/README.md#first-foot-inequality)

For every **n ≥ 4 and every positive time**, the first-foot
winding law satisfies **E[L₁] < 1**. This proves strict decrease
of the logarithmic edge slope in inverse time T = π²/t.
Its limit at T = 0 is zero. The same argument therefore proves
the fixed slope sign at all positive times, including degree four.
It uses reflected pairs of zeros, two conditional means and a
positive integral on a contour. It needs no numerical certificates.

[Lean 4](lean/FirstFoot.lean) proves `HeatKernel.FirstFoot.mean_lt_one`
with the only hypotheses **4 ≤ n** and **0 < T**. The proof constructs
the unique law from the [differentiated Gaussian tail](lean/FirstFoot/ZeroLaw.lean)
and proves absolute convergence of its first moment. It includes
[Poisson summation](lean/FirstFoot/DualPoisson.lean), a [maximum principle](lean/FirstFoot/ParaPropagate.lean)
for alternating cycles, [canonical products](lean/FirstFoot/ZeroRoots.lean),
[zero dynamics](lean/README.md#from-the-bilinear-equation-to-the-force),
[phase signs](lean/FirstFoot/PhaseSigns.lean) and the
[contour measure](lean/FirstFoot/ContourCoefficient.lean).
The [formal mixed identity](lean/README.md#the-mixed-derivative)
then proves that the log slope of the normalized first coefficient has
inverse-time derivative 2(E[L₁]−1) < 0.
The [zero limit and strict signs](lean/README.md#the-zero-limit-and-strict-slope)
also follow directly from the Gaussian sums. This proves strict negativity
of the first-foot slope and positivity of (D−1/m) times the ordinary
derivative in a left neighborhood. Lean also proves a strict increase
between [two interior determinant values](lean/README.md#interior-values-along-a-minimal-segment)
and identifies them with a [sum over the traceless lattice](lean/README.md#from-the-winding-coefficient-to-the-traceless-lattice).
Both comparison points minimize strictly against nonzero integer
shifts of sum zero.
The [spectral identity](lean/SpectralStatement.lean) and
[classical construction](lean/KernelStatement.lean) transfer this
increase to the heat kernel on a whole open subinterval. The length
comparison includes all piecewise smooth competitors. The
[intrinsic proof](lean/MetricStatement.lean) identifies the operator in
exponential coordinates and checks the minimizing property with
mathlib's Riemannian distance. See the
[formal scope](lean/README.md#scope-boundary) and
[reproduction steps](lean/README.md#build-and-audit). A separate
[character sum](results/su-mean.md#two-interior-values) certifies an
SU(4) example at t = 3/2 with rational radii 199/200 and 999/1000.

### Price’s four-point heat inequality on SU(3)

[Paper](paper/price-su3.pdf) · [Source](paper/price-su3.tex) · [Proof and checks](results/price-su3.md)

At **every positive time** and for all x and y in SU(3),
the heat kernel from the identity satisfies

```
k(xy) k(xy⁻¹) k(e)² ≥ k(x)² k(y)².
```

Equality holds precisely when one displacement is the identity.
This answers [Price’s question](https://arxiv.org/pdf/1612.07306#page=7)
on an irreducible rank-two group. The proof uses angular order
on distance spheres, a bound on the logarithmic Hessian and
curvature comparison along a geodesic. It includes a finite
verification with interval arithmetic. A second character calculation
checks all retained Fourier coefficients and 810 examples.

### The four-point heat inequality with rank-one local factors

[Paper](paper/price-products.pdf) · [Source](paper/price-products.tex) · [Proof and checks](results/price-products.md)

At **every positive time** the four-point inequality holds on a
compact connected symmetric space whenever each irreducible
nonflat factor of its universal cover has rank one. The global
rank can be arbitrarily large. This covers all antipodal quotients
of products of spheres, including couplings to arbitrary flat tori.
Examples include U(2) and SO(4) with any bi-invariant metric.

Equality requires disjoint displacements in the finest metric
product. The logarithmic gap is comparable to the sum over those
factors of the products of squared distances. The proof reduces
spherical triples to great circles, then represents heat on the
resulting flat as a positive mixture of torus kernels.

### The sharp four-point heat inequality at short times

[Paper](paper/price-short.pdf) · [Source](paper/price-short.tex) · [Proof and checks](results/price-short.md)

On **every locally irreducible symmetric space of compact type**,
the four-point inequality in [Price’s question](https://arxiv.org/pdf/1612.07306#page=7)
holds for all points at sufficiently small positive times.
The optimal coefficient of the product of squared distances is a
fourth derivative at the pole minimized over commuting directions.
On SU(n) with the trace metric it tends to 1/120, 1/320 and 1/480
in degrees 2, 3 and ≥ 4 respectively. A horizontal lift compares
the energies of entire families of paths. A quarter-time heat
integral controls the Hessian even at conjugate endpoints.
Products follow by addition. Coupled quotients of distinct local
factors and intermediate times in higher rank require further work.

### Price’s inequality on compact Lie groups at large times

[Paper](paper/price-groups.pdf) · [Source](paper/price-groups.tex) · [Proof and checks](results/price-groups.md)

For every compact connected group with simple Lie algebra and
bi-invariant metric, the four-point heat inequality in
[Price’s question](https://arxiv.org/pdf/1612.07306#page=7)
holds for all pairs at sufficiently large times. The proof uses
a strict Casimir comparison in a real tensor product. It yields
the sharp matrix Harnack coefficient, with equality cases.
On SU(n) in the trace metric, (n−1/n)t ≥ 4 log n + 9 suffices.
Disjoint coordinate blocks give the exact leading worst-case
relative error of the character estimate in degrees n ≥ 4.

The [general theorem](paper/price-quotients.pdf)
([source](paper/price-quotients.tex), [checks](results/price-quotients.md))
proves the large-time inequality for **every compact connected
Lie group with any bi-invariant metric**. Equality means the two
displacements act on disjoint factors in the finest metric
product decomposition. The leading character sum for log heat
keeps the representations that cannot split at equal or lower
total Casimir. A cancellation argument handles arbitrary central
quotients, even with orthogonal torus frequencies.

### Equality on flat tori and relative entropy

[Paper](paper/gaussian-heat.pdf) · [Source](paper/gaussian-heat.tex) · [Proof and checks](results/gaussian-heat.md)

At every positive time on every flat torus, equality in the
[Regev–Stephens-Davidowitz heat inequality](https://arxiv.org/abs/1502.04796)
holds precisely when the two displacements use disjoint orthogonal
factors. The gap is comparable to the sum over factors of the
products of squared distances. The same Kummer embedding determines
all equality cases in a fourth-moment inequality for quadratic forms.

For two centered Gaussians with distinct covariances, replacing
each by the maximum entropy integer law of the same covariance
**strictly decreases KL divergence**. The improvement can be of
fourth order at a product law. The paper computes the leading
coefficient, gives an upper bound for mutual information, and
identifies the first terms involving any number of coordinates.

### Positive interpolation of central heat values

[Paper](paper/central-heat.pdf) · [Source](paper/central-heat.tex) · [Proof and checks](results/central-heat.md)

On the flat torus of an irreducible coroot lattice, the normalized
heat values on translates of the center lie in a simplex. Every
interpolation weight is strictly positive off the center. The values
at the center evolve by a finite random walk with strictly positive
rates for all nonzero displacements. On SU(n) the winding zeros
identify all central heat ratios with flat ratios at a single
transformed point. The paper also gives simultaneous bounds for the
gradients of these ratios, sharp to leading order at short times.

### Contraction and classification for the zeros of circle heat determinants

[Paper](paper/zero-contraction.pdf) · [Source](paper/zero-contraction.tex) · [Proof and checks](results/zero-contraction.md) · [Lean scope](lean/README.md#comparison-of-two-rows)

The ordered solutions of the moving-period force equation are
classified by their terminal velocities. A quantitative majorization
bound compares any two solutions at any two positive times.
In reciprocal time their normalized differences evolve under a
Markov generator with symmetric rates. A character formula gives
the exact leading mode. It quantifies recovery of the endpoints
from the zeros at a single time.

### Strict total positivity of winding coefficients on a continuous line

[Paper](paper/winding-tp.pdf) · [Source](paper/winding-tp.tex) · [Proof and checks](results/winding-tp.md)

Fix all circle endpoints except one. As that point moves, the
winding coefficients have strictly positive ordered minors of
every size, including repeated derivatives with the indicated
orientation. The proof uses determinants on larger circles.
The tilted law can be generated by subtracting a fixed centered
random variable from its mean and randomly rounding to an integer.

### Strict minors of doubly infinite Hurwitz matrices

[Paper](paper/strict-hurwitz.pdf) · [Source](paper/strict-hurwitz.tex) · [Proof and checks](results/strict-hurwitz.md)

A test with integer inequalities gives the exact zero pattern of
the minors for two interlacing products with a common Edrei factor.
For the circle heat determinant it gives strict positivity in
every order after a partial turn. It also applies to a moving
endpoint when each derivative row follows its value row.

### Brownian cutoff profiles on compact classical groups

[Paper](paper/cutoff.pdf) · [Source](paper/cutoff.tex) · [Proof and checks](results/cutoff.md)

At log n + s, the trace describes the density in every fixed finite
Lᵖ norm. The limiting total variation distance is
**2Φ(√v exp(−s)/2) − 1**, with v = 2 for U(n) and SU(n) and
v = 1 for SO(n), Spin(n) and Sp(n/2). Here Φ is the standard
normal distribution function, n the complex vector dimension
and time is scaled to defining decay rate one. The paper gives
the first correction, a uniform approximation at 2 log n + s,
and limiting profiles for central quotients.

On SU(n) this also determines the time derivative at **every**
central element from 2 log n − B onward, for each fixed B and
sufficiently large n. In the other SU(n) papers this starting
time is (2 log n − B)/(n−1/n).

### One edge detects a rise in every degree

[Paper](paper/su-fixed.pdf) · [Source](paper/su-fixed.tex) · [Proof and checks](results/su-fixed.md)

On SU(n) for **every n ≥ 4 and every t > 0**, the heat kernel
has strictly negative slope along the edge from z₁ to z₂ at the
fraction D = 1/(n−1) of its length. Just to the z₁ side, the
outward radial derivative is positive. This gives the same way of
finding a rise in every degree. This earlier proof of the fixed sign
uses interval estimates. The [mixed derivative proof](results/su-mean.md)
above is analytic.

### Ordered edge minima and winding numbers

[Paper](paper/su-winding.pdf) · [Source](paper/su-winding.tex) · [Proof and checks](results/su-winding.md)

At any positive time, removing the shortest Gaussian on each edge
of SU(n) gives minima in strict order. A displaced minimum detects
geodesic increase. We compute their first motion at short and long
times. The proof uses the motion of the zeros of the winding
determinant for arbitrary starting and ending configurations.
There is also a positive projection that preserves all foot slopes.
The [mixed derivative proof](results/su-mean.md) combines these
zero formulas with the motion of the zeros in inverse time.

### Neighboring determinants and a comparison at two heat times

[Paper](paper/su-neighbors.pdf) · [Source](paper/su-neighbors.tex) · [Proof and checks](results/su-neighbors.md)

The spatial derivative on an edge is a weighted average over the
zeros of a circle determinant, with explicit elementary corrections.
Two rotations in a complex plane give a geometric bound for every
positive time. Comparing the tests at the center and on the edges
gives an analytic proof of geodesic increase for **all n ≥ 10**
without degree tables. It uses different estimates across time.
Sections 8–11 express a mixed derivative as the difference between
an expected index and the target index. The [first-foot theorem](results/su-mean.md)
gives the strict sign for the full mean at j = 1. The law has
a logistic convolution limit at
long heat times. At short times its two tails change order.

### Heat kernel ratios on the center of SU(n)

[Paper](paper/su-central-order.pdf) · [Source](paper/su-central-order.tex) · [Proof and checks](results/su-central-order.md)

For any two central distances, the nearer heat-kernel value divided
by the farther one **decreases strictly with heat time**. This holds
in every degree and at every positive time. The proof orders the gaps
between the zeros of a winding determinant and transfers a comparison
of their velocities to the central heat values. The same equations
give an energy formula for the noncentral mixed derivative.

### A phase inequality for neighboring heat determinants

[Paper](paper/su-phase.pdf) · [Source](paper/su-phase.tex) · [Proof and checks](results/su-phase.md)

The conditional winding mean in the first contribution to E[L₁]
is **strictly below one** in every degree n ≥ 4 at every positive
time. The proof orders reflected pairs of zeros, then uses the sign
of a harmonic function to compare coefficients. The second
contribution has the desired sign on unweighted reflected blocks.
Its actual weights can differ across a pair.

### Heat peaks on a positive fraction of the center

[Paper](paper/su-linear.pdf) · [Source](paper/su-linear.tex) · [Proof and checks](results/su-linear.md)

On SU(n) let zₖ = exp(2πik/n) I. For some absolute ε > 0 and
**every 1 ≤ k ≤ εn**, the density at zₖ has just one critical
time, a nondegenerate maximum. For k = o(n) the peak time is
asymptotic to 2π²k/n², with relative error O(k/n). The peaks
occur in increasing order through c₀√n. The proof is analytic.
The constants ε and c₀ are unspecified.

On the entire center, the logarithm of the density and its time
derivative have uniform cosine profiles as nt grows. The estimate
in Theorem 1.2 applies even before the density is close to one.

Theorem 2.2 proves log concavity in inverse time after an explicit
normalization, including at cut points, for every simply connected
compact semisimple Lie group with a bi-invariant metric. At z₁
it gives an early uniqueness test starting in degree eight.

### Successive central heat peaks

[Paper](paper/su-peaks.pdf) · [Source](paper/su-peaks.tex) · [Scope and checks](results/su-peaks.md)

For all sufficiently large n, each of the first ε(log n)¹ᐟ⁴
central points has a unique peak in time. The peaks occur in increasing order of k, at times asymptotic
to 2π²k/n². The paper gives two correction terms and describes the
spatial transition at each peak. The proof is analytic and gives
no explicit value for ε or the first applicable degree.

For every 1 ≤ k ≤ n/2, the time derivative at zₖ is eventually
negative exactly when 4k < n. This last test holds in every degree.
A classification over the entire time axis for arbitrary k remains open.

### Where rises occur at short times

[Paper](paper/short-rises.pdf) · [Source](paper/short-rises.tex) · [Checks and scope](results/short-rises.md)

On any simply connected compact symmetric space, **each fixed
minimizing segment** has strict decrease for all sufficiently short
times. The time bound can depend on the segment. In particular, on
SU(n) with n ≥ 4 even a finite set of paths misses all rises when
the time is small enough.

The paper reduces the small-time sign on the whole space to a
finite set of tangent gradients on a maximal flat. On SU(n) it gives
the sharp leading constants for two different maxima. The largest
logarithmic dilation derivative is of order t. The largest increase
in log density along a shortest path is of order t⁴, over a terminal
interval of order t³. These estimates hold at fixed degree n ≥ 4.

There is a converse to the fixed path statement for these groups.
**One ray has a common rising interval for a nonempty set of times
exactly when the times are bounded away from zero.**
[Theorem 6.1](paper/short-rises.pdf#page=8) proves persistence of every
sufficiently early rise on rays ending between consecutive nonidentity
central vertices. [Corollary 6.2](paper/short-rises.pdf#page=9)
gives a rise for positive mixtures and for the Green kernel.
[The further estimates](paper/short-rises.pdf#page=11) include a
short-time limit on the entire cut locus and a bound on spatial
derivatives by heat values.

[Section 8](paper/short-rises.pdf#page=14) gives a sharp condition
on a prescribed sequence of widths and a two-term onset time.
Comparing only the endpoint values doubles the optimal width to
the same order. The [criterion on the first edge](lean/WidthStatement.lean)
is exact even for weak comparison at arbitrarily small fixed times.

[Section 9](paper/short-rises.pdf#page=21) tracks every slope and
every two-point comparison along the ray in Proposition C.7.
The endpoint first exceeds the value at $143/144$ after a time
between 1.211212990849 and 1.211212990850. The kernel increases
on $[143/144,1]$ only from a later time between 1.534821781936 and
1.534821781937. The [rational check](verify/check_su4_ray.py)
and [second calculation](verify/audit_su4_ray.py) cover all radii
and times. The [order comparison](paper/short-rises.pdf#page=24)
gives the largest interval on this particular ray shared by all
positive inverse powers. The [numerical record](results/short-rises.md)
distinguishes the finite calculations from the general theorems.
See [the scope of the formal proof](lean/README.md#one-interval-for-a-set-of-times).

## Classification on compact symmetric spaces

[Paper](paper/classification.pdf) · [LaTeX](paper/classification.tex) · [Exact checks](verify/check_classification.py) · [Independent calculation](verify/audit_classification.py)

On any compact connected Riemannian symmetric space, geodesic decrease
at **infinitely many distinct positive times** forces strict decrease at
**every positive time**. The positive spaces are exactly the Riemannian products
of these building blocks, with independent metric scales.

- The irreducible global forms in the table below
- Circles, triangular two-tori and flat tori of the D₄ lattice
- Two identical round spheres of dimension at least two modulo
  simultaneous antipodes

| Restricted roots | Which forms have decrease at all times? |
| --- | --- |
| A₁, A₂, B₂ = C₂, D₄, BC, G₂, F₄ | All |
| Aₙ₋₁ for n ≥ 4 | Only n = 4 with covering degree two |
| B and C in rank ≥ 3, D in rank ≥ 5 | Exactly the form with period lattice ℤʳ in the paper's coordinates |
| E₆, E₇, E₈ | None |

Section 7 treats **all flat tori**. Even infinitely many distinct good
heat times force the lattice to split as an orthogonal sum of the listed
flat blocks. Sections 8–10 treat central identifications across factors.
The proof compares a regular shortest lift with a conjugate shortest
lift. Sections 11–12 treat the short-time behavior on a singular face.
Every excluded space has an interval of increase at every positive
time except possibly a finite set. The next two papers give examples
where that set consists of exactly one time.

## A unique time of geodesic heat kernel decrease on adjoint spaces of type C₃

[Paper](paper/psp3.pdf) · [LaTeX](paper/psp3.tex) · [Group proof](verify/check_psp3.py) · [Integer calculation](verify/audit_psp3.py) · [Six cases](verify/check_c3.py) · [Polynomial calculation](verify/audit_c3.py)

An irreducible compact symmetric space can have **exactly one good
time**. On Sp(3) the heat kernel decreases along all shortest paths
from its pole for every positive time. On the central quotient
**PSp(3) = Sp(3)/{±I}** this happens only once, at a time in
**(0.3720387024543639, 0.3720387024543640)**. The generator is Δ
and the metric is −tr(XY)/2 in the defining complex representation
of the cover.

At every other time there is a rise before the endpoint on one of
two fixed shortest paths to the same point. At the crossing there
are exactly five critical conjugacy classes. One saddle passes
through the cut. For nearby times the largest increase in density
ends at the same cut point up to conjugacy. As equal time offsets
shrink to zero, the ratio of the earlier increase to the later one
tends to a number between 12.4 and 12.5.

Theorem 9.1 gives exactly one good time in **every irreducible adjoint
compact symmetric space of restricted type C₃**. The table lists
that time to six decimal places, with angular metric and
generator as in Section 9. The paper gives brackets of width 10⁻¹⁴.

| Local type | Dimension | Unique good time, rounded |
| --- | ---: | ---: |
| CI | 12 | 0.343127 |
| AIII | 18 | 0.284836 |
| Group | 21 | 0.372039 |
| DIII | 30 | 0.212776 |
| CII | 36 | 0.309513 |
| EVII | 54 | 0.140505 |

At each crossing the paper determines the five critical isotropy
orbits, their indices and the two paths maximizing the rise nearby.
The two endpoint derivatives have opposite signs at every other time.
For all six spaces, comparison of two lifts in the radial heat
equation controls times through 1/64. A Pieri recurrence for
spherical polynomials handles the interval from 1/64 to 1/8.
At later times the test reduces to a single change of sign.

## A compact symmetric space with exactly one time of geodesic heat kernel decrease

[Paper](paper/isolated.pdf) · [LaTeX](paper/isolated.tex) · [Verification details](results/isolated.md)

On three identical round spheres of dimension **m ≥ 2** modulo
simultaneous antipodes, the kernel decreases strictly along every
minimizing segment from the pole at **exactly one positive time**.
For unit two-spheres this time lies in
**(0.432396381318, 0.432396381319)** with generator Δ.
At all other times one of two paths to the same cut point has a
rise before the endpoint. The largest density increase vanishes
quadratically as the time approaches the crossing from either side.

For a simultaneous flip at any **fixed dimension m ≥ 2**, Theorem 10.1
allows arbitrary radii.
If even two radii differ, no positive time works. For three or more
factors of unequal radii, rises occur arbitrarily close to the point
where every angular distance is π/2.

| Simultaneous antipodes on spheres of dimension m ≥ 2 | Good times |
| --- | --- |
| One or two identical factors | All positive times |
| Three identical factors | Exactly one positive time |
| Four or more identical factors | None, with a fixed path witnessing every time |
| Any unequal radii | None |

At a common radius, unequal dimensions give no good times. For
identical circles the good counts are one, two and four, each at
all times. Corollary 12.1 gives partial exclusions when dimensions
and radii both vary.

For unit spheres the unique time increases up to dimension four,
then decreases strictly to log(1 + √2)/2. Scaling the common radius
by R multiplies the time by R². Thus any prescribed positive time
can be the only good one on a six-dimensional compact symmetric space.

[Theorem 1.3](paper/isolated.pdf#page=2) handles **arbitrary subgroups of
coordinate antipodes** at common radius or common dimension at least
two. At a good time the identifications on the factors of dimension
at least two split into independent simultaneous flips on disjoint
sets of at most three identical spheres. Each triple must be at its
exceptional time. At common radius the circle part splits off and is
covered by the flat paper below. For example, on four unit two-spheres
the two generators 1100 and 0011 give decrease at all times. Switching
to 1110 and 0001 gives just one time. With 1100 and 0110 none works.

## Geodesic heat kernel monotonicity on flat surfaces and two classes of tori with reflections

[Paper](paper/flat-surfaces.pdf) · [LaTeX](paper/flat-surfaces.tex) · [Proof and calculations](results/flat-surfaces.md)

The heat kernel on a connected closed flat surface decreases along every
minimizing geodesic from every pole at **some positive time** precisely
for rectangular and regular triangular flat tori. Both have strict
decrease at every time. This addresses the two questions in the
[remark after Proposition 4.4 of Burchard and Martínez](https://arxiv.org/pdf/2502.08212#page=18).

In all dimensions, a connected closed flat manifold has a constant
heat diagonal at some positive time precisely when it is a torus.
On every excluded two-torus the heat kernel has nonzero gradient at
every point farthest from the pole for every time. The proof of the
three-sphere comparison used in this paper also appears in a more
general form in the rank-one paper below.

On an oblique torus, [two reflection inequalities](paper/flat-surfaces.pdf#page=8)
locate every minimum of a positive finite sum of heat kernels in one
strip and its inverse, with one possible boundary point. The
[checks](verify/check_flat_reflections.py) compare values, gradients
and a second derivative in two different expansions.

In higher dimensions, [Theorems 1.3 and 1.4](paper/flat-surfaces.pdf#page=2)
treat every lattice between a simply laced root lattice and its dual,
and orthogonal sums at independent scales. This covers tori whose
lattice reflections act irreducibly and orthogonal products of such
tori. Even one good time forces the lattice to be an orthogonal sum
of scaled copies of $A_1,A_2,D_4$. Conversely, these give strict
decrease at all positive times.

[Theorem 1.6](paper/flat-surfaces.pdf#page=3) gives the same
single-time conclusion whenever the lattice admits independent
changes of sign in some orthonormal basis. This covers every
quotient of a rectangular torus by a subgroup of the half-periods.
For example, under a simultaneous antipodal shift on three or more
circles of arbitrary radii, only four equal circles work. See the
[unequal circle and binary projection arguments](results/flat-surfaces.md#independent-changes-of-sign).

In [type A](paper/flat-surfaces.pdf#page=18) a three-coordinate
comparison reduces both time ranges on intermediate lattices to
the same sign problem. Poisson summation exchanges two integer
indices. [Two calculations](results/flat-surfaces.md#the-three-coordinate-calculation)
cover the finite range in the proof. For a general lattice in higher
dimensions the [classification paper](paper/classification.pdf)
requires infinitely many distinct good times.

## A sharp heat inequality in compact rank one

[Paper](paper/rank-one.pdf) · [LaTeX](paper/rank-one.tex)

On spheres and real, complex, quaternionic and Cayley projective spaces,
the third derivative of the log heat kernel in geodesic distance is
strictly positive between the pole and the cut locus. The proof also
covers the endpoint Jacobi heat kernel with parameters α, β ≥ −1/2.

It gives an affirmative answer in compact rank one to the four-factor
question of [Price, Section 5](https://arxiv.org/pdf/1612.07306#page=7).
For every positive heat solution, the geometric mean of the values at
two points reflected across b is bounded below by the value at b
times the heat kernel from b normalized by its diagonal value.
The bound is attained by the heat kernel based at b. In dimension m,
the optimal lower bound for the Hessian of log u is the metric times
the time derivative of log heat trace divided by m.

Section 5 proves a strict comparison in both time and the Jacobi
parameters. In particular the distance
`sqrt(4t log(K_t(x,x)/K_t(x,y)))` is a metric at every positive time.
It increases to the geodesic distance as time decreases to zero,
uniformly on pairs of points. This also holds on Riemannian products
of the rank-one spaces considered here.

## Geodesic monotonicity on compact classical groups

[Combined paper](paper/su-n-heat-kernel.pdf) · [Earlier central transition note](paper/su-uniform.pdf) · [Source](paper/su-n-heat-kernel.tex) · [Shared sections](paper/su-center-sections.tex) · [Verification guide](results/su-uniform.md)

For a fixed time, does the heat kernel decrease as one travels from its
pole along any minimizing geodesic, all the way to the cut point? The
paper studies the standard bi-invariant metrics. On SU(n) the metric is
−tr(XY). On SO(N) and compact Sp(r) in U(2r) it is −tr(XY)/2.

| Group | Result in Theorem 1.1 |
| --- | --- |
| SO(N), N ≥ 2, and Sp(r), r ≥ 1 | Strict decrease at every positive time |
| SU(2) and SU(3) | Strict decrease at every positive time |
| SU(4) | A rise before the cut point at **every** positive time |
| SU(5) through SU(13) | A rise at **every** positive time by edge estimates, finite character sums and a central comparison |
| SU(14) through SU(48) | A rise at **every** positive time by an analytic comparison of three adjacent sizes |
| SU(n), every n ≥ 49 | A rise at **every** positive time, using a single comparison across seven adjacent sizes |

In particular, SU(4) and its quotient SO(6) give opposite answers at every
positive time. Theorems 1.3 and 1.4 describe what happens at the
single point z₁ = exp(2πi/n) I in every degree n ≥ 5. As a function
of time the heat density there has a unique peak at

$$
\tau_n=\frac{2\pi^2}{n^2}\left(1+\frac{\pi^2/3-3}{n}+O(n^{-2})\right).
$$

In space this point is a strict local minimum earlier and a strict
local maximum later. At the peak the Hessian is zero and the cubic
term gives a saddle. Nearby noncentral critical orbits are complex
Grassmannians. In even degree the family of half-dimensional planes
occurs only before the peak, locally. Section 15 gives the rates at which the orbits approach z₁ and
their exact normal indices. The peak first appears in degree five.
In degree four the heat density at z₁ increases strictly in time
and its spatial Hessian is always positive definite.

### How the group proofs work

- **Positive cases.** Section 3 uses the Weyl integration density to
  control the positive parts of angular derivatives. On SU(3) there are
  exactly thirteen minimizing logarithms in the diagonal algebra with zero
  radial derivative at each positive time. The critical set on SU(3)
  consists of the center and a conjugacy class of saddles diffeomorphic
  to the complex projective plane. The two nonidentity central elements
  are the minima. On SO(N) and Sp(r) the critical set is given by g² = I.
- **Level sets.** On SO(N), Sp(r) and SU(3), Theorem 3.4 compares the
  angular derivatives with those of the real trace up to the chamber
  walls. At every positive time the heat kernel is Morse–Bott. An
  equivariant diffeomorphism matches all trace levels to heat levels,
  preserving their order. Corollary 3.5 gives strict local minima at
  both points above −I in Spin(2r) for r ≥ 3.
- **A fixed large-time example.** Proposition 4.1 uses the angles
  `(2, 2, 2π−6, 2−2π)`, padded with zeros. Their spread is 2π, and
  `Σ xⱼ sin xⱼ = 2(6−2π) cos(2) sin(4) < 0`. The character expansion then
  gives an increase for sufficiently large times.
- **Individual times.** On an edge of the minimizing region, symmetry gives
  `R_t(x(u)) = (u − 1/(n−1)) F_t′(u)`. A nonzero edge derivative at
  `u = 1/(n−1)` forces a rise on one side. Section 5 proves its sign for
  small times. Appendix A settles SU(4). Sections 6–7 and Appendix B
  settle SU(5) through SU(48) using the same edge.
- **A fixed central point.** For n ≥ 49 the edge argument covers
  t ≤ 3π²/n². At every t > τₙ the Hessian at z₁ is negative definite.
  Every minimizing geodesic to this point then has a rise just before
  the endpoint. The two ranges overlap. The [new edge paper](paper/su-fixed.pdf)
  also settles the original derivative throughout this range.
- **Winding numbers.** Theorem 11.1 locates all zeros of a shifted
  discrete Gaussian determinant. Corollary 11.2 factors the circular
  Brownian bridge winding distribution into differences of independent
  Bernoulli variables. Sections 12–14 turn the zero theorem and two
  neighboring determinant identities into bounds on a variance.

Theorem 6.2 gives the large-degree logarithmic profile with three
spatial derivatives near a central element. Corollary 6.3 gives its
next term and Corollary 6.4 locates the largest endpoint derivative on
a specified part of the edge. The scale nt = π²/2 limits the range
of this profile. The all-time exclusion holds on both sides of it.

**Analytic proof.** All parts of Theorem 1.1 now follow from
[explicit estimates in the paper](results/su-uniform.md). Section 18
uses short-time determinant bounds and one finite character sum per
degree for **5 ≤ n ≤ 13**. Partial summation and a heat trace bound
control every later time. Four central comparisons cover the intervening
times in degrees nine through thirteen. Section 17 uses the first two
Fourier coefficients and five polynomial comparisons for **14 ≤ n ≤ 48**.
Section 13 proves a variance bound at every size by comparison with a
convex sequence. Section 14 uses a single profile on seven sites and
prints all ten elementary estimates for **all** n ≥ 49.

**Other proofs and stronger statements.** The [interval proof](results/su-edge.md)
in Appendix B finds a rise using one specified edge in degrees five
through 48. The [earlier Appendix B](https://github.com/chcaru/heat-kernel-monotonicity/blob/d3fb061efcbdf8fdd52bb72293b937b2f70faab0/paper/su-n-heat-kernel.pdf)
uses exact rational inequalities in degrees five through ten.
The [central transition proof](results/su-center.md) uses a separate
interval computation in Section 16 for degrees five through 48.
The same calculation also checks degree four independently.

## Heat profiles and angular order

The [heat profiles paper](paper/heat-profiles.pdf) ([LaTeX](paper/heat-profiles.tex)) proves strict geodesic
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
inequality for higher-rank real Grassmannians. The following paper
settles the two-orbit comparison on Gr₂(ℝ⁴).

## Moving zeros of Jacobi heat kernels

[Paper](paper/moving-zeros.pdf) · [LaTeX](paper/moving-zeros.tex) · [Checks](verify/check_moving_zeros.py)

In the coordinate 0 ≤ x ≤ 1 the Jacobi heat kernel from 1 has only
simple negative zeros in the complex plane. Every zero moves strictly
to the left as time increases. Raising both Jacobi parameters by one
interlaces the zeros. The product gives strict alternating signs for
the logarithmic derivatives of every positive order and their changes
in time, for both Jacobi parameters greater than −1. Theorem 4.1
gives the first correction to the position of the nth zero and the
asymptotic speed of its logarithm. The ratio of consecutive zero
magnitudes tends to exp(2t).

For a fixed zero index the degree-N approximations approach from
above in magnitude. Theorem 4.2 identifies the leading error as the
speed divided by N. A spectral time shift and one further correction
give a remainder of order N⁻⁵. The finite root dynamics agree with
[Voit's noncompact Jacobi system](https://arxiv.org/pdf/2312.02685#page=24).

The moving factors give a strict time comparison on Gr₂(ℝ⁴) for every
pair of distinct coordinatewise ordered principal angles. The earlier
result from the pole is a special case. The comparison on other real
Grassmannians of rank at least two remains open here.

## Entropy in finite Ising systems

[Paper](paper/entropy.pdf) · [LaTeX](paper/entropy.tex) · [Exact checks](verify/check_entropy.py)

Taking absolute values of all couplings in a finite Ising model can
only decrease the Shannon entropy and the Rényi entropy of every
positive finite order. This covers fields and interactions of any
order. Equality means that some spin configuration satisfies all
nonzero interactions. The proof compares entropy on a binary subspace
and a translate. The resulting inequality for varying costs in (2)
applies directly to the heat kernel sums on antipodal quotients.

For a graph with nonnegative pair couplings and zero field, the
effective coupling between two vertices increases with inverse
temperature from their direct edge weight to the minimum weight of
a separating cut. Its derivative is positive precisely when another
positive-weight path joins the vertices.

## Antipodal quotients

[Paper](paper/antipodal.pdf) · [LaTeX](paper/antipodal.tex)

For a product of round spheres modulo any subgroup of coordinate
antipodal flips, the heat kernel divided by its diagonal value has
strictly positive time derivative off the diagonal. The logarithm
of the ratio multiplied by time also increases strictly for every
subgroup. The proof uses the [entropy comparison](paper/entropy.pdf).
This covers Gr₂(ℝ⁴) with one point fixed at the pole.
On the quotient of three or more equal-radius spheres of unequal
dimensions by simultaneous antipodes, one fixed minimizing geodesic
has an interval of heat increase at every positive time.
For simultaneous flips of two spheres of unequal radii, Section 5
gives an all-time family and a regime where two minimizing paths
exchange the signs of their endpoint derivatives as time varies.
For two round two-spheres of squared radii 3/4 and 1, Section 6
proves a **unique reversal** at a time in (0.072302358, 0.072302359).
A second cut point detects failure there too. At every positive time
a minimizing geodesic has a rise on this quotient.

## Exceptional symmetric spaces and the dual checkerboard tori

[Paper](paper/exceptional.pdf) · [LaTeX](paper/exceptional.tex) · [Checks](verify/check_exceptional.py)

The pole heat kernel decreases strictly along minimizing geodesics
at every positive time on the simply connected compact symmetric
spaces with restricted roots G₂ or F₄. On the two compact groups we
also obtain a strict time comparison between ordered orbits. For
the five nongroup spaces a transition-density inequality fails
near a wall. The comparison from the pole remains open there.

For **n equal circles modulo simultaneous antipodes**, geodesic
decrease holds at some positive time exactly when **n = 1, 2, 4**.
The four-torus has 72 nondegenerate critical points at every time.
On simultaneous quotients of at least five spheres of equal radius,
geodesic decrease fails at every time in all dimensions.

## Critical manifolds and cold spots on simultaneous antipodal quotients

[Paper](paper/cold-spots.pdf) · [LaTeX](paper/cold-spots.tex) · [Certificate](verify/check_cold_spots.py) · [Second check](verify/audit_cold_spots.py)

For any product of round spheres modulo simultaneous antipodes there
is at most one critical orbit per face of the cosine cube. A scalar
equation and explicit Hessian signs give all of them. Global minima
can be found by testing only edges and corners. For identical spheres
the heat kernel is Morse–Bott and every local minimum is a farthest
point, at every time. Section 4 distinguishes fixed and moving saddles.

For two round two-spheres of squared radii 1 and 3/4 the coldest set
shrinks from a circle to a point at a unique time in
**(0.268738483723, 0.268738483724)**. This is later than the geodesic
derivative reversal in the antipodal paper. At the collapse the
minimum has a positive fourth-order term in two directions.

## Reproduction

The [submission guide](SUBMISSION.md#reproduce-the-release)
lists the full commands for the seven papers. For the general
SU(n) result, see [the Lean instructions](lean/README.md#build-and-audit).
For the individual calculations use the commands below.

The PSp(3) proof uses Python 3.12. The first two programs import the
subdivision procedures from the sphere calculations in this directory.
Section 8 of the paper explains both implementations.

```
python -m pip install -r verify/requirements-papers.txt
python verify/check_psp3.py
python verify/audit_psp3.py
```

The first verifies all 1,788 Bernstein signs with real balls, compares
the bracket signs with a Gaussian expansion and covers space with
1,011 tetrahedra. The second uses only the standard library. It
checks the coefficients over ℤ[√2], divides Laurent polynomials
for the characters and covers space with 747 tetrahedra. Both
verify the critical values and curvature bounds. They share the
geometric argument and the analytic tail estimates.

For Theorem 9.1, run the following commands in the same environment.

```
python verify/check_c3.py
python verify/audit_c3.py
python verify/audit_c3_signs.py
python verify/check_c3_bounds.py
python verify/check_c3_early.py
python verify/audit_c3_early.py
```

The first checks the inequalities from 1/8 onward for all six cases,
including 52,684 tetrahedra. The second independently constructs all
2,543 retained spherical polynomials and their spectral weights using
exact polynomial integration. The [third](verify/audit_c3_signs.py)
uses those coefficients to verify the signs in time and space with
integer arithmetic and a second subdivision of 27,453 tetrahedra.
The [fourth](verify/check_c3_bounds.py) checks the constants of the
short-time comparison. The [direct](verify/check_c3_early.py) and
[transposed](verify/audit_c3_early.py) recurrences give the same
six derivative polynomials. Each method proves 216,006 strict
Bernstein bounds on the intervening interval.
See [the check record](results/psp3.md).

The [isolated-time proof](results/isolated.md) requires the first four
programs below, tested with Python 3.12 and python-flint 0.9.0.
The next six repeat the interval calculations or check the algebra
and the projection to subsets of sphere coordinates. The last uses
mpmath to illustrate the asymptotic formula.

```
python -m pip install -r verify/requirements-papers.txt
python verify/check_isolated.py
python verify/check_isolated_times.py
python verify/check_radii.py
python verify/check_sphere_codes.py
python verify/audit_isolated.py
python verify/audit_isolated_times.py
python verify/audit_radii.py
python verify/audit_sphere_codes.py
python verify/audit_sphere_fourier.py
python verify/audit_sphere_geometry.py
python verify/diagnose_isolated.py
```

The classification paper gives the finite recurrences in Section 6.
The first program uses only Python 3.9+ and rational arithmetic. The
second uses SymPy (tested with 1.14.0) to project the Euclidean E₈ roots,
simplify the derivative sums independently and reconstruct the
short-time correction for the oriented Grassmannian of three-planes
in ℝ⁸. The third checks
examples of the triangle inequalities and all binary subspaces through
six coordinates for three choices of scales. The geometric and
analytic arguments are in the paper.

```
python verify/check_classification.py
python verify/audit_classification.py
python verify/check_global.py
```

For an optional numerical comparison run
`python verify/diagnose_grassmannian.py` with mpmath. This computes
the logarithmic edge derivative divided by t in the oriented
Grassmannian of three-planes in ℝ⁸, using the triangular orbit
recurrence and SO(8) dimensions. It compares two spectral cutoffs and
extrapolates to t = 0. The exact expression in Section 12 is
405/4 − 27√3π/4 − 6π², approximately 5.30293647.
The larger run used 6,284 dominant weights. Extrapolating from
five, six and seven points gave 5.30292058, 5.30293931 and 5.30293577.
Truncation, roundoff and extrapolation errors are uncontrolled.
The theorem uses the analytic expansion.

The interval proof of Theorem 5.2 of the cold spots paper uses the
standard library and the integer arithmetic primitives in
`verify/check_reversal.py`. The second verification uses python-flint
0.9 and a Taylor expansion of the determinant. The mpmath diagnostic
checks the Hessian on 210 orbits, six quartic growth examples and
the torus Euler characteristic in dimensions 1 through 50.

```
python verify/check_cold_spots.py
python verify/audit_cold_spots.py
python verify/check_orbits.py
```

The exceptional spaces proof is analytic. Its optional check uses
fractions for roots, walls and vertex counts, then mpmath for
2,610 mixed Hessian signs, 840 four-torus derivatives and 220 cut tests.

```
python verify/check_exceptional.py
```

The moving zeros paper is analytic. Its optional spectral diagnostic
uses mpmath to check 60 zero speeds and shift identities, 18 distant
zeros, 1,944 signs of logarithmic derivatives and 1,080 angle derivatives.
The second diagnostic solves the finite monomial equations directly up
to degree 385 and compares three approximation orders. Small degrees
can show substantial cancellation in the observed errors.

```
python verify/check_moving_zeros.py
python verify/check_finite_zeros.py
```

The entropy proof is analytic. A standard-library check of the entropy
inequality, equality conditions and the graph criterion uses exact
integer comparisons for Shannon entropy and Rényi orders two and three.
It checks 90,480 subspace cases, 4,374 three-spin comparisons and
4,374 vertex pairs across all four-vertex graphs with edge weights
chosen from zero, one and two in units of log(2)/2.

```
python verify/check_entropy.py
```

The single-time proof for surfaces is analytic. The following
diagnostics include the rectangular and triangular limits. The
[proof notes](results/flat-surfaces.md#reproduction) list the
additional calculations for tori in higher dimensions. Some of
those finite calculations enter the proofs.

```
python verify/check_flat_surfaces.py
python verify/audit_flat_surfaces.py
python verify/check_flat_reflections.py
```

The rank-one proof is analytic. An optional mpmath diagnostic compares
two spectral cutoffs, tests the radial equation, the pole evolution and
the predicted signs, and checks the circle against its wrapped Gaussian.

```
python verify/check_rank_one.py
python verify/check_antipodal.py
```

The second command checks the finite coset inequality with integer
weights and tests examples of the quotient results by spectral sums.
Sections 1 through 5 of the antipodal paper are analytic.

For Section 6 run the first command below with standard Python 3.10
or later. It proves the required signs with outward rounding on
3,784 closed intervals and a separate calculation across the reversal.
The optional second command requires python-flint 0.9.0. It uses Arb
balls, 3,744 intervals obtained by subdividing in reciprocal time,
and the dimension shift for equatorial derivatives. The analytic
reductions and monotonicity inputs are shared.

```
python verify/check_reversal.py
python verify/audit_reversal.py
```

For the cutoff profiles paper, the optional check uses exact Weyl
characters and floating point spectral comparisons. Run it with
Python 3.12 and python-flint 0.9.0.

```
python verify/audit_cutoff.py
```

For the successive peaks paper, the optional check compares the
central values and their derivatives with a character sum and tests
the shortest-term asymptotic. Use Python 3.12 with python-flint 0.9.0.

```
python verify/audit_su_peaks.py
```

For the larger range of central peaks, the optional checks cover
the finite lattice identities, normalized derivative and tilted
Fourier series. Use the same environment.

```
python verify/audit_su_linear.py
```

For Section 16 of the classical groups paper, run the following
with Python 3.12 and python-flint 0.9.0. The first command verifies
the signs and the brackets. The second compares two formulas at
one time per degree. Both accept a list of degrees for shorter runs.

```
python verify/check_su_center.py
python verify/audit_su_center.py
```

The following optional checks cover the printed estimates in Sections
17 and 18. The first two use Python 3.12 with python-flint 0.9.0.
The last checks the finite character sums again by a different
formula, using only the Python standard library.

```
python verify/audit_su_middle.py
python verify/audit_su_low.py
python verify/audit_su_low_exact.py
```

The first command below is an optional exact check of the ten
rows printed in Section 14. The remaining commands reproduce the
[earlier comparison](results/su-uniform.md) with 230 time intervals
and the additional 40 intervals of the initial proof. The first two
commands use the Python standard library, the rest python-flint 0.9.0.

```
python verify/audit_su_analytic.py
python verify/check_su_uniform.py
python verify/audit_su_uniform.py
python verify/audit_su_uniform.py --turns
python verify/audit_su_uniform.py --moments
```

The third calculation uses different series bounds. The fourth encloses
five transition times with the analytic tail estimate. The last tests
truncated moment determinants with no guarantee on the omitted tails.

For Section 7 and Appendix B of the classical groups paper, use Python
3.12 with python-flint 0.9.0. The first command covers the finite
proof. It accepts individual degrees, for example
`python verify/check_su_edge.py 5 11 24`. The largest degrees take
several minutes each on the test machine. Each row lists the degree,
then the image cutoff, polynomial degree, twice the ellipse parameter
and number of terminal intervals for each time interval, then seconds.

```
python verify/check_su_edge.py
python verify/audit_su_edge.py
python verify/audit_su_edge.py --profile
```

The [proof run](results/su-edge.md) covers **194** time intervals using **15,714** node
values and **6,995** terminal intervals. The second command compares
the Gaussian determinant with the earlier character code at T = n,
including a separate spectral tail bound. The truncated series, using
47,973 highest weights in total, agree to relative error below
2 × 10⁻¹² in all 44 comparisons. The final command checks the slope
expansion on nine examples. These last two commands are diagnostics.
They do not independently verify the full interval proof.

For the [fixed edge in all degrees](results/su-fixed.md), the first
command below checks the new inequalities for n ≥ 49. The second is
an independent diagnostic for the two moment formulas.

```
python verify/check_su_fixed.py
python verify/audit_su_fixed.py
```

For the previous Appendix B covering SU(5) through SU(10), run the following with
Python 3.10 or later. Each takes an optional list of degrees, e.g.
`python verify/check_extended.py 8 9`. The first command alone covers
the finite part of the proof. Both use the standard library and
require `verify/check_higher.py` in the same directory.

```
python verify/check_extended.py
python verify/audit_extended.py
```

The full calculation covers 58,321 Gaussian lifts, 2,112,420 highest
weights and 16,757 transformed coefficients. The audit also recomputes
the shell coefficients after a change of direction and checks the
frequency sums using a differentiated character quotient. It shares
the interval arithmetic and final polynomial test with the primary check.

For the historical SU(5)–SU(7) addendum, run these with Python 3.10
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

These optional numerical checks of the heat profiles paper use mpmath.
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
selected bounds in Appendix A of the group paper. It also checks the
slope, cotangent and concave-cost inequalities of the rank-one paper.
For the [winding](lean/FirstFootAudit.lean), [matrix kernel](lean/KernelAudit.lean)
and [Riemannian](lean/MetricAudit.lean) proofs, build with the pinned
toolchain. The first three commands below check those libraries.
The following five check common intervals, the SU(n) classification,
analyticity of mixtures, widths and uniformity in order.
The classification on all compact symmetric spaces uses a written proof.

```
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

The [preprint checker](verify/check_preprints.py) builds every paper
from its source in a new directory and compares the text, links, outline
and rendered pages against each release PDF.

```
python -m pip install -r verify/requirements-papers.txt
python verify/check_printed_tables.py
python verify/check_preprints.py --rebuild build-compare --compare --history
```

To build the papers, run twice in `paper/` with an AMS LaTeX installation
that includes TikZ, microtype, geometry, booktabs, mathtools and hyperref.
The combined paper and the shorter uniform note both load `su-center-sections.tex`.

```
pdflatex -halt-on-error su-projections.tex
pdflatex -halt-on-error su-n-heat-kernel.tex
pdflatex -halt-on-error su-uniform.tex
pdflatex -halt-on-error su-fixed.tex
pdflatex -halt-on-error short-rises.tex
pdflatex -halt-on-error su-linear.tex
pdflatex -halt-on-error cutoff.tex
pdflatex -halt-on-error su-peaks.tex
pdflatex -halt-on-error higher-su.tex
pdflatex -halt-on-error heat-profiles.tex
pdflatex -halt-on-error rank-one.tex
pdflatex -halt-on-error antipodal.tex
pdflatex -halt-on-error flat-surfaces.tex
pdflatex -halt-on-error entropy.tex
pdflatex -halt-on-error moving-zeros.tex
pdflatex -halt-on-error exceptional.tex
pdflatex -halt-on-error cold-spots.tex
pdflatex -halt-on-error classification.tex
pdflatex -halt-on-error isolated.tex
pdflatex -halt-on-error psp3.tex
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
