# Paper guide

> **Current editions of 01 and 02** are in the [two-paper release](su-pair/). Follow its [verification map](su-pair/VERIFY.md) for the expanded coverage. This catalogue preserves the older development editions and the wider project.

December 2026. Start with the [seven-paper submission guide](SUBMISSION.md)
for the geodesic monotonicity results, exact versions, overlap decisions
and verification record. The [companion catalogue](submission/RELATED.md)
explains how to search the full collection and reproduce the additional
checks. This longer guide includes independent projects and superseded
drafts. There is no claim of priority or
independent peer review.

## Proposed alphaXiv papers

### A heat kernel test for beta scale mixtures

[Paper](paper/winding-averages.pdf) · [Source](paper/winding-averages.tex) · [Proof and checks](results/winding-averages.md)

**Strong candidate for independent review.** Lead with the
characterization by one adjacent pair and its equivalent orbital
matrix inequality. The beta scale mixture theorem gives the range
of the method. Keep the time recovery and the sign classification
together. The latter explains how averaging can repair the inequality.
The main converse has a self-contained proof independent of the
project's zero motion arguments.

Khintchine's representation, beta product identities and the
multiply monotone representations are classical. The claim to
check for priority is the sufficiency of these restricted heat
measurements. Seek review of the chamber boundary argument in
Proposition 2.2, the absence of moment conditions in Theorem 1.2,
the two-term uniform asymptotics in Theorem 9.3, and the overlap
and midpoint cancellations in Theorem 10.1. The negative result
concerns a difference of means away from the projection in general.
It is compatible with the strict projection inequality.

### Cyclic variation and order-preserving couplings for circle heat zeros

[Paper](paper/cyclic-order.pdf) · [Source](paper/cyclic-order.tex) · [Proof and checks](results/cyclic-order.md) · [Lean velocity theorem](lean/GapStatement.lean)

**Strong candidate for separate review after the zero classification.**
The fixed-graph formula and the sharp all-samples criterion have a
short independent proof. The second-order transfer and the sharp
expansion near a regular row give the link to heat determinants.
They address a different question from classification and inversion
of the rows. Keep the exact asymptotics with the coupling theorem.

Ask a reviewer to check the transpose argument in Theorem 4.1,
the stability of the maximizing tests for very short intervals,
the switch of frequencies in (24) and the sign calculation in
Lemma 9.3. The sharp coefficient in Section 9 uses local openness
in [the companion paper](paper/zero-contraction.pdf). Its lower
bound requires realizable perturbations. The parity effect concerns
the first contribution of the terminal spectrum to that optimum.
The all-time bound in Section 6 is a separate estimate.

### A convergent expansion at the cut locus of SU(n) uniform in the degree

[Paper](paper/cut-expansion.pdf) · [Source](paper/cut-expansion.tex) · [Proof and checks](results/cut-expansion.md)

**High priority for independent review as a separate paper.**
The shortest polynomial, the bounds on connected traces and
the exponential estimate for the remaining lifts are one argument.
Keep the dimension comparison with the expansion. The fourth
coefficient of the moving zero and the reversal of reflected
weights are applications. The latter explains why the all-edge
proof controls several reflected pairs at a time.

Ask a reviewer to check the rectangular operator norm and signs
after joining traces in Section 3, the exceptional selections in
Section 5 and the auxiliary sizes in Section 6. Distinguish the
convergent small-time expansion from the factorial error estimate
in the expansion by inverse degree. The [checks](verify/check_cut_expansion.py)
compare 429 polynomials with confluent determinants and include
ball arithmetic for the replicated spectra.

### Third derivatives of bridge probabilities and a time inequality on compact symmetric spaces

[Paper](paper/gap-derivatives.pdf) · [Source](paper/gap-derivatives.tex) · [Proof and checks](results/gap-derivatives.md)

**High priority for independent probability and geometric
analysis review.** The graph theorem, temporal inequality
and moving endpoints fit together in one paper. If shortening,
keep the time classification and the moving endpoint application
connected by the proof in scaled gaps.

Check the weighted harmonic extension in Section 2, the
quadratic regularization with only interior variables and
the tensor cone under the reaction in (12). Check the shift
constant against the two different constants for the second
derivative in the earlier heat papers. In Section 5 verify
the normal volume when both orbit endpoints are singular.
In Section 7 distinguish the decrease of the covariance along
the moving point from the sign of that point's velocity.

### Endpoint comparison for radial bridges on compact symmetric spaces

[Paper](paper/radial-bridges.pdf) · [Source](paper/radial-bridges.tex) · [Proof and checks](results/radial-bridges.md)

**Candidate for a geometric probability paper.** The endpoint
classification, the common coupling and the winding interpretation
belong together. The argument uses specific estimates from the
next two drafts. Review the three papers together before deciding
whether to repeat those estimates or cite them.

Check the extension of the chamber argument to an affine wall,
the stabilizer average in Section 3, and the simultaneous coupling
through singular endpoints. In the converse check the scaling in
the finite quotient and the orbit integral at the outer wall.
Distinguish the orbital rectangle estimate from the unaveraged
midpoint question.

### Sharp covariance comparison for Dirichlet bridges and ground states

[Paper](paper/bridge-covariance.pdf) · [Source](paper/bridge-covariance.tex) · [Proof and checks](results/bridge-covariance.md)

**High priority for independent probability and analysis review.**
This is a self-contained candidate for a separate submission.
The interval comparison and the first moment argument are the
central results. The large-time calculation recovers the known
fundamental gap exponent and gives the sharp variance and
response constants.

Ask a reviewer to check Lemma 2.2 and the signs of (13)–(14) in
the asymmetric case. Review the passage to time-dependent killing,
the reflection coupling and the Gaussian end segments in Section 4.
Check earlier work on sharp bounds for log concave measures,
Dirichlet bridges and ground-state perturbations before making
any priority claim.

### Convex log ratios of characters and the mixed Hessian of spherical functions

[Paper](paper/character-ratios.pdf) · [Source](paper/character-ratios.tex) · [Proof and checks](results/character-ratios.md)

**High priority for independent review in representation theory
and probability.** Treat this as a separate submission. The character
test, the covariance comparison and the bound by the group hull
share a single argument. The paper handles the two arguments of
the Heckman–Opdam function independently.

Check the quadratic infimum and the factor of two in Proposition 3.1,
the normalization of the large-time limit in Lemma 4.3, and the
two different strictness arguments at intersections of walls in
Section 6. Check the conjugated boundary behavior below threshold
in Lemma 7.1. Keep the remaining nonreduced parameter range explicit.
Check prior work on Schur ratios, covariance order, majorization
and derivative estimates for orbital integrals before assigning
priority.

### Strict monotonicity of the matrix Harnack expression on compact symmetric spaces

[Paper](paper/heat-hessian.pdf) · [Source](paper/heat-hessian.tex) · [Proof and checks](results/heat-hessian.md)

**Priority for independent review in geometric analysis.**
The matrix derivative, the comparison of all gaps of a bridge
and the gradient map for the winding means give this draft
its own focus. Section 8 is a second proof of the scalar time
theorem in the heat and bridges paper. Keep that overlap
explicit and present the scalar result once if combining them.

Check the affine root pairs in Lemma 2.1, the comparison of
conditional laws and the transport up to the initial time in
Proposition 3.1. Review the signs of both changes of scale in
Theorem 4.1 and the cancellation at simultaneous walls in
Theorem 5.1. Compare with the literature on matrix Harnack
inequalities and on Brownian bridges in alcoves. The
[character paper](paper/character-ratios.pdf) develops the
orbital integral result further with a separate proof.

### Heat kernel concavity and Brownian bridge comparison on compact symmetric spaces

[Paper](paper/time-concavity.pdf) · [Source](paper/time-concavity.tex) · [Proof and checks](results/time-concavity.md)

**Priority for independent geometry and probability review.**
This stands alone. The classification, the coupling in the Weyl
chamber and the sharp time derivative belong together. The
second moment identity connects the bridge comparison to the
smallest shift for monotonicity. Sections 7–8 prove that
exactly the same shift works for concavity at every point.
On SU(n) the coupling gives pathwise
majorization by a Hermitian bridge. The application to the
winding covariance can stay as a short corollary.

For review, check the nonreduced root terms in Lemma 2.1, the
singular Dirichlet boundary in Lemma 4.1, the full Hessian and
the shortest-geodesic volume in Section 5. Have a probabilist
audit the conditioning on Brownian increments and the treatment
of singular endpoints in Section 6. Check earlier work on
semiclassical bridges, majorization and time concavity before
making a priority claim. The sharp two-endpoint constant in
Section 3 is a different question from the optimal shift at
a fixed pole. Check the paired-pole estimate and the weighted
Dirichlet inequality in Section 7, the type-A multiplicities,
the moving-alcove marginals and the pole argument in Section 8.
Keep the full logarithm distinct from the stronger result after
subtracting the full cut-locus power in inverse time.
The new proof uses unequal scales at the two endpoints of the
bridge. Check (7), the transformed time in Section 4 and the
limit in Section 5. The revision note explains the earlier
factor of two.

### The winding transition for Brownian bridges on a circle

[Paper](paper/winding-limit.pdf) · [Source](paper/winding-limit.tex) · [Proof and checks](results/winding-limit.md)

**High priority for independent probability review.** Submit
separately if the main estimate holds up. This gives a proposed
solution of the winding transition in
[Buckingham and Liechty, Figure 4](https://arxiv.org/pdf/1707.07211#page=6).
It identifies the integer-scale phase in the open transition, a
parity effect in the average response to drift, and a central heat
rate function. The paper includes the finite zero equations and
uses a different argument from the one-moving-angle expansion.

Ask a reviewer to check the elliptic identity in Lemma 3.1, the
two discretizations in Section 4, the cut error through the critical
time in Section 5 and the uniform point estimate. Distinguish
the open transition from the previously studied windows at its
boundary. Recheck the literature on the full drift regime.

### A theta deformation of the Mehler–Fock transform and a string with divisor sums

[Paper](paper/theta-string.pdf) · [Source](paper/theta-string.tex) · [Proof and checks](results/theta-string.md)

A separate candidate for analysis review. Its main result is a
one-parameter family of explicit unitary transforms and spectral
measures. It connects a divisor-sum equation from the winding
problem to the classical Mehler–Fock transform using the charge on
a planar slit. Theorem 1.2 and the sharp heat maximum are natural
consequences in the same paper.

Ask a spectral theorist to check the Green identity and operator
domain, the period calculation, and the normalization at the two
ends of the family. Search the literature on explicit strings,
theta periods and planar condenser capacities before making any
claim of priority.

### Brownian cutoff profiles on compact classical groups

[Paper](paper/cutoff.pdf) · [Source](paper/cutoff.tex) · [Proof and checks](results/cutoff.md)

Another candidate for independent probability review. Submit this one
separately. It gives profiles for the classical group families in
[Teyssier, Question 5.1](https://arxiv.org/pdf/2509.23069#page=15),
following [Méliot's cutoff theorem](https://arxiv.org/abs/1210.0480).
Check recent work on profiles and stable character expansions before
making any novelty claim. The other symmetric spaces remain open here.

Review the Hermite character identities, the summation over tall
columns and the effect of the determinant characters in Theorem 5.1.
Check the change of time units when citing the sign theorem in
Section 7. Its proof is independent of the asymptotic peak papers.

### Geodesic monotonicity of heat kernels on compact classical groups

[Combined paper](paper/su-n-heat-kernel.pdf) · [Uniform proof](paper/su-uniform.pdf) · [Source](paper/su-n-heat-kernel.tex) · [Shared sections](paper/su-center-sections.tex) · [Verification guide](results/su-uniform.md)

A separate geometry preprint after independent review. The time
quantifier is the main point. For every n ≥ 4 and **every** positive
time, some minimizing geodesic in SU(n) has an interval of increase.
The proof is analytic by cases. It includes finite arithmetic in
small degrees, with every estimate in the paper. A second route
applies the structural inequality from the [central edge paper](paper/su-projections.pdf)
at the first projection. The interval computations for the central
transition are separate from the all-time obstruction. On SU(2), SU(3),
SO(N) and Sp(r) there is strict decrease at all
times. In particular SU(4) and its quotient SO(6) give opposite
answers at each time. Theorem 1.3 gives a unique maximum **in time**
at the first central element exactly for n ≥ 5. In degree four
the heat density there increases at every positive time, by lifting
the antipode of SO(6). Theorem 1.4 identifies
the nearby spatial critical manifolds and their normal indices.
This local description has no implication that these are the only
critical points on the whole group.

[Appendix C](paper/su-n-heat-kernel.pdf#page=49) supplies a
second argument in degrees two and three. The [formal dichotomy](lean/DegreeStatement.lean)
covers every degree $n\ge2$ at each positive time. Review the
boundary on the reflection side of the triangle and the extension
from matrices on the diagonal to every isometric interval. The
[angle check](verify/check_low_angles.py) compares the character
sum and image determinant, including at repeated angles.
The orthogonal and symplectic cases and the central transitions
use the analytic and computational arguments in the paper.

Submit the combined paper once. The shorter note explains the
central transition, with the earlier inputs pinned to
[revision 4853f8e](https://github.com/chcaru/heat-kernel-monotonicity/blob/4853f8e0f1cc8febb8c7b674abb6ecf5ca2332d1/paper/su-n-heat-kernel.pdf).
It shares Sections 8–18 of the combined paper. Keep the winding
number result with its application unless it is developed into a
substantially broader result. Compare the original winding formula
of [Liechty and Wang](https://arxiv.org/pdf/1312.7390#page=39) and
the permutation-symmetric bifurcation model of
[Arjevani and Field](https://arxiv.org/pdf/2107.02422#page=29).

For Theorem 3.4 check both local comparisons at chamber walls,
the signs on the two normal blocks and the matching of levels.
The trace itself is classical. Compare Frankel and
[Bozma, Gillam and Öztürk, Section 3](https://arxiv.org/pdf/1807.05863#page=16).
The assertion here concerns every positive-time heat kernel.
The short note gives a separate semigroup argument in degree four.
Keep the trace comparison with the group paper.

Review Sections 6–8, the projected sign-change count in Theorem 11.1,
the first Fourier coefficient in Proposition 12.4, the variance
bound for large scaled times and the equal-block sign in Section 15.
For n ≥ 49 check the new comparison with the convex sequence in
Section 13 and the seven-site argument in Section 14. All ten sets
of bounds are printed, with an optional [rational check](verify/audit_su_analytic.py).
The previous proof used 230 intervals. Section 17 gives a second
argument for degrees 14–48. Check the second Fourier coefficient,
the two energy bounds and the [five comparisons](verify/audit_su_middle.py).
It suffices there to find some central point with a negative time
derivative. In Section 18 review the row bounds and lift count,
the four further comparisons and the heat trace remainder.
The [character sums](verify/audit_su_low.py) have a second
[exact check](verify/audit_su_low_exact.py). Appendix B proves the
stronger [fixed edge result](results/su-edge.md) by intervals.
Section 16 needs a separate review of the
[central derivative and spatial jets](results/su-center.md),
particularly the error estimates at the thirteen simple zeros.
The [earlier Appendix B](https://github.com/chcaru/heat-kernel-monotonicity/blob/d3fb061efcbdf8fdd52bb72293b937b2f70faab0/paper/su-n-heat-kernel.pdf)
and [original addendum](paper/higher-su.pdf) remain useful as
independent calculations in lower degrees. Both are superseded.

### A mixed derivative of heat on all consecutive central edges of SU(n)

[Combined paper](paper/su-projections.pdf) · [Source](paper/su-projections.tex) · [Proof and checks](results/su-projections.md)

Use this version for **one analysis submission**. The normal
logarithmic slope on the nonidentity center of the embedded SU(n−1)
and its derivative in inverse time both have a prescribed sign.
After removing the shortest Gaussian, the strict comparison extends
to an entire segment. The paper computes the exact total change
of slope, then locates the sign change of the mixed derivative at
both ends of time. The zero theorem, probability law, contour and
uniform block estimates are included. Theorem 7.1 sums future
accelerations to replace the earlier approximation by an equally
spaced grid. The [gap checks](verify/check_zero_gaps.py) test this
estimate directly on the Gaussian determinant.

The [Lean theorem](lean/FirstFoot.lean) proves the strict mean bound
on both families of segments, the mixed derivative identity for every
[integer label](lean/IntegerStatement.lean), and both signs and the
equality case at [every inner projection](lean/CycleStatement.lean).
The [sharp limits](lean/SharpStatement.lean) include the exact slope
and ratio ranges. The [interior comparison](lean/README.md#interior-values-along-a-minimal-segment)
gives a positive derivative on a whole open interval. The
[Poisson formula](lean/SpectralStatement.lean) includes all repeated
eigenvalues. [KernelStatement.main](lean/KernelStatement.lean)
constructs the unique classical heat kernel in matrix coordinates
and proves the rise on a unit-speed minimizing exponential from
every pole. [Appendix F](paper/su-projections.pdf#page=47) includes
the Weyl integration argument and uniqueness even among signed
solutions. [MetricStatement.main](lean/MetricStatement.lean) uses
an explicit smooth, bi-invariant Riemannian metric for both the
divergence formula and the intrinsic distance. [Appendix F.1](paper/su-projections.pdf#page=49)
gives the calculation in exponential coordinates. Link the
[scope and reproduction guide](lean/README.md) in the submission
and ask reviewers to check the time and arclength conventions.

Retain the [first edge](paper/su-mean.pdf) and the [extension](paper/su-feet.pdf)
as supporting drafts. Three real exponential tilts now give a single
formal endpoint argument for all the winding amplitudes. The
asymptotics of the moving mixed zero are analytic. The geodesic
consequence overlaps the classical
groups paper. Keep the earlier fixed-sign certificate as supplementary
evidence. Avoid counting different proofs of this consequence as
separate papers.

Independent review should check the cancellation in Proposition 2.1,
the boundary derivative at coincident poles, the real contour in
Theorem 6.1 and the use of interlacing after the index shift in
Sections 5–6. Check the force estimate in Theorem 7.1 and the reduction
to (49), including the exceptional term in even degree.
In Appendix A check the angular normalization, the compact maximum
argument and the terminal step function for repeated turns. Check the alternating
polynomial identity and its use at D = 1/2 in Appendix A.4. In
Appendix B check the parity factor in the dilation, the moving
argument in the time derivative and the two tail limits. In Appendix C
check the mean correction, the displacement direction and the factor
d! πᵈ in the interior quotient. The [independent character check](verify/check_radial_values.py)
includes an explicit SU(4) example. [Proposition C.7](paper/su-projections.pdf#page=42)
proves a terminal derivative bound on this fixed ray for $t\ge3/2$.
The local minimum in its final fortieth moves strictly toward the pole.
See [the two checks](results/su-projections.md#a-fixed-ray-and-a-moving-minimum).
Check the literature before making a priority claim.

### Total positivity of the edge law and a Hessian inequality on SU(n)

[Paper](paper/su-order.pdf) · [Source](paper/su-order.tex) · [Proof and checks](results/su-order.md)

A separate analysis and probability candidate. This gives
all-order strict total positivity for the masses and threshold
densities of the edge law, even at arbitrary fixed eigenangles.
It implies a sharp directional inequality for the inverse-time
derivative of log heat and global uniqueness of both edge locations.
The proof works independently of the comparison at the projection.
Only the displacement part of Corollary 1.2 uses that comparison.
For submission, consider combining the Gaussian determinant
preliminaries with the [winding minors paper](paper/winding-tp.pdf).
The results for distinct sources in that paper have separate scope.

Review the support and parity in Lemmas 3.1–3.2, the exact
hypotheses of the periodic factorization and the order of roots
in Lemma 4.1. Check simultaneous division before confluence, the
appended columns in Proposition 5.1, the jet argument in Lemma 6.1
and the sign for derivative rows of the mass kernel.
This paper tests one commuting direction. The [matrix time
derivative](paper/heat-hessian.pdf) extends the inequality to all directions.
Strict motion in time requires a separate argument.

#### Recovery from one tail of a heat law on SU(n)

[Paper](paper/su-recovery.pdf) · [Source](paper/su-recovery.tex) · [Proof and checks](results/su-recovery.md)

A candidate for a separate inverse problems submission if the
edge law and the [inverse theorem for a row](paper/zero-contraction.pdf)
have been independently checked. It determines the degree, time and
angle data from any infinite subset of a single tail, gives a sharp
finite count for the integer law in fixed degree and computes the
condition number. Consider pairing it with the distributional
properties of the thresholds. Review the role of the derivative
in Lemma 2.2, the integer lift ambiguity, uniform first derivatives
at collisions, compactness after rescaling and the two limiting
rates in Section 5. The observations require exact probabilities.
Avoid presenting the theorem as a numerical reconstruction algorithm.

### Threshold laws for clusters of angles on SU(n)

[Paper](paper/su-thresholds.pdf) · [Source](paper/su-thresholds.tex) · [Proof and checks](results/su-thresholds.md)

A probability paper with a separate inverse problem in
Sections 1–2. The finite price count, stability at collisions,
signed minors and tridiagonal reconstruction concern orbital
integrals and can be read independently. Keep the two scales
of the moment theorem, the sharp extremizers and the criterion
for infinitely many modes with the heat application. For an
independent submission include the needed threshold identities
from the order paper and distinguish the limiting recovery
theorem from recovery at a fixed positive time.

Ask for review of the simultaneous confluence in the determinant
identity, derivatives transverse to the repeated-root locus,
the estimate with no separation among outside turns, the second
center in the large-moment argument and complex neighborhoods
in the proof of exact maximization. Check the sampling results
against inverse problems for exponential polynomials and orbital
integrals before making any priority claim.

### A covariance formula for inverse-time curvature on SU(n) and transport of winding laws

[Paper](paper/winding-flow.pdf) · [Source](paper/winding-flow.tex) · [Proof and checks](results/winding-flow.md)

A separate candidate for probability and analysis review. Keep
the conditioned covariance, the equations for consecutive rows,
the convex order comparison and the matrix monotone function in
one paper. The local sum rule connects them. For submission include
the determinant lemmas needed from the combined projection draft
and make the dependence on the order paper explicit.

Ask a reviewer to check the KP constant term on a moving annulus,
the cancellation of triples after conditioning, the Gaussian
normalization at the cut, the time direction of the label mixture
and the limiting Cauchy minors. Search for related comparison
results for heat and conditioned Bernoulli laws before claiming
novelty.

### Motion on the central edges of SU(n) at all heat times

[Paper](paper/su-times.pdf) · [Source](paper/su-times.tex) · [Proof and checks](results/su-times.md)

I would lead a motion submission with this all-time result. It
removes the dependence of the degree threshold on the time
interval. The two endpoint theorems give relative estimates
across every degree and every left edge. The all-time theorem
has a nonexplicit lower degree threshold. The companion
[finite-degree proof](paper/su-motion.pdf) covers degrees 4
through 12. Neither determines the possible exceptional degrees.

The proof uses the compact-interval motion theorem in the
critical paper, so include the critical argument or secure an
independently reviewed reference before submitting. Give the
regular estimates and the winding transition their own review.
For the new arguments check the spectral constant in Section 3,
the accuracy after calibrating the uniform spacings at a
vertex, and the two-sided comparison with the boundary gap
fixed in Section 4. In Section 5 check both spatial scales
and the first correction to the force. In Section 6 check
the neighbor coefficient, the derivative estimates at shrinking
turns and the loss of precision near the symmetric edge. The sharp
crossing time in Section 7 uses a reweighted discrete Gaussian
and the asymptotics below the transition. Check the finite
exceptions in Section 8 separately from the limit theorem.

### Critical motion on the central edges of SU(n) and Painlevé II

[Paper](paper/su-critical.pdf) · [Source](paper/su-critical.tex) · [Proof and checks](results/su-critical.md)

A strong candidate for a separate probability and analysis
submission after the winding and first correction arguments
are reviewed. The new claim concerns one moving endpoint and
relative errors for both location and velocity, with no fixed
bound on the critical label or the scaled time displacement.
Compare the observable carefully with the winding and tacnode
laws of [Liechty and Wang](https://arxiv.org/abs/1312.7390)
and [Buckingham and Liechty](https://arxiv.org/abs/1709.07141).

Prioritize review of localization in Lemma 3.1, the integration
constant in Proposition 4.1, the two weighted maxima in
Section 5.2 and the matching argument in (35). The compact
interval result is an essential input to the all-time paper.
If submitted together, separate the claim about the critical
limit from the uniform conclusion for all times.

### The first correction to heat on the central edges of SU(n)

[Paper](paper/su-bulk.pdf) · [Source](paper/su-bulk.tex) · [Proof and checks](results/su-bulk.md)

A follow-up to the winding paper. The common first correction
for two moving points and the proof by adjacent coefficient
ratios warrant a separate analysis submission after review.
The zero estimates in the winding paper and the finite angular
order theorem should be checked first. Combine with the growing
winding estimates below for a review of all edges away from
scaled inverse time two. The spectral integral in Section 7
uses the theta transform separately.

Ask for particular scrutiny of the semidiscrete estimates in
Lemma 3.1, the passage to turn derivatives in Lemma 4.1, and
the argument eliminating a function of time and angle in
Section 5. The estimates prove strict signs arbitrarily close
to the two regular symmetry points. They leave a separate
critical corner where both degree and proximity to the end
of the range matter.

### A moving angle and large winding numbers on SU(n)

[Paper](paper/su-saddle.pdf) · [Source](paper/su-saddle.tex) · [Proof and checks](results/su-saddle.md)

A separate large-degree analysis candidate. This gives time
monotonicity on a positive fraction of edges for scaled inverse
time above the transition by any fixed amount. It estimates the
individual winding coefficients, their ratios and log zeros, and
the tilt that changes a two-site distribution into a discrete
Gaussian. Include the movement of the mixed zero and the minimum
as applications of the same estimate.

For review, compare the coincident contour to Ochiai (14)–(15)
and the fixed-index coefficient to Buckingham and Liechty (1.21).
Check the uniform disk in Lemma 4.1, centering including diagonal
terms, the clipped trace estimates, the relative errors in
Section 6 and the argument index in Theorem 7.1. Check the
difference of adjacent locations via (17), including the
finite-size term. The degree and edge-fraction thresholds
are nonexplicit and depend on distance from the transition.

#### Two moving points on central edges of SU(n)

[Paper](paper/su-motion.pdf) · [Source](paper/su-motion.tex) · [Proof and checks](results/su-motion.md)

Keep this as a computational companion to the combined analysis
paper. It controls the moving minimum and a separate zero of the
winding deficit for every positive time in degrees 4 through 12.
The weighted integrals in Theorem 2.1 yield a family of strictly
ordered locations and two logarithmic rates. Review the two
Wronskian recurrences, the spectral product, the interpolation
error and the exact zero in the limiting Bernstein array.
A uniform analytic proof of the sign criterion would give this
follow-up a stronger case for an independent submission.

#### One edge detects heat kernel increase on SU(n)

[Paper](paper/su-fixed.pdf) · [Source](paper/su-fixed.tex) · [Proof and checks](results/su-fixed.md)

I would include this result with the classical groups paper, either
as an appendix or a companion supplement. It resolves the derivative
question in degrees n ≥ 49. Together with the earlier bounded degrees
this gives one edge, one specified point and the same strict sign at
every positive time for every n ≥ 4. The actual rising ray may depend
on time. Keep the independent analytic geodesic proof in the paper.

Review the lift before the orbital average in Section 2, the signed
cubic moment in Section 3 and the comparison between a time derivative
at the center and a spatial derivative on the edge. Check the range of
each imported estimate in Section 4. For a self-contained submission
move the two short moment calculations used here from the central
peaks paper into the supplement.

#### Zeros of circle heat determinants and the edges of SU(n)

[Paper](paper/su-winding.pdf) · [Source](paper/su-winding.tex) · [Proof and checks](results/su-winding.md)

Keep this as a companion to the classical groups paper during review.
Theorem 2.1 could anchor a separate probability paper if a literature
comparison with cylindrical path determinants supports that choice.
Count the work with classical groups for now. Check the projection
argument at confluent knots, the derivative of each logarithmic zero,
the first correction to each minimum and the projection in Section 9.
The note has a single argument for the ordering of the corrected
minima. The [combined paper](paper/su-projections.pdf) gives
strict displacement in all degrees. The [two moving points](paper/su-motion.pdf)
companion gives all-time monotonicity through degree twelve.

#### Neighboring circle heat determinants and a spatial derivative on SU(n)

[Paper](paper/su-neighbors.pdf) · [Source](paper/su-neighbors.tex) · [Proof and checks](results/su-neighbors.md)

Review this with the preceding winding paper. Keep them as companions
to the classical groups paper for now. Theorem 7.1 offers a replacement
for part of the geodesic proof if the dependencies can be shortened.
It covers n ≥ 10 with the same hypotheses and constants and permits
the witness to change. The [mixed derivative paper](paper/su-mean.pdf) now
proves the stronger fixed-point statement. Review the two determinant identities, the projection
onto ordered eigenvalues, the rotations in Section 6 and the comparison
at two heat times in Lemma 7.2. Check the annulus used for the
repeated factor in Lemma 9.2 and the marked extension in Theorem
10.1 together with the winding paper. Do not count the same geodesic theorem
as a separate alphaXiv result.

### Schwarzian signs and ratios of derivatives for tilted beta means

[Paper](paper/beta-schwarz.pdf) · [Source](paper/beta-schwarz.tex) · [Proof and checks](results/beta-schwarz.md)

Consider separately for special-functions review. The real
parameters, the pole, the two different half-lines and the sharp
escape laws give it a distinct scope. The proofs use no heat
kernel results. The short-time threshold calculation needs only
part of the integer case.

Review the two boundary signs in Lemma 3.1, the continuation
argument after (18) and the coefficients in Table 1 for Lemma 5.1.
Check the differentiated shape limit in Corollary 6.1 and the
exponentially small terms at the two degenerate parameters
in Theorem 7.2. Check recent work on ratios of contiguous Kummer
functions and on quotients after differentiation before making
a priority claim.

### Contraction and classification for the zeros of circle heat determinants

[Paper](paper/zero-contraction.pdf) · [Source](paper/zero-contraction.tex) · [Proof and checks](results/zero-contraction.md) · [Lean scope](lean/README.md#comparison-of-two-rows)

A candidate for an independent paper on integrable systems.
Sections 1–5 give a self-contained real boundary value problem,
a classification by terminal velocities, a quantitative comparison
and a limiting Markov generator. The application to heat determinants
uses the winding zero theorem. The first differing fundamental
character selects the exact rate of approach. The last result
quantifies inversion at a fixed time, including multiple turns in
character coordinates.

The earlier winding paper has qualitative endpoint majorization.
Keep that distinction explicit. Check the singular boundary problem
against the literature on nonautonomous elliptic Calogero–Moser
systems, including [Takasaki](https://arxiv.org/abs/math/9905101).
Seek independent review of compactness at the cut, the symmetric
generator and the uniformity argument in Theorem 8.1 before
submission. The Lean checks cover the comparison, uniqueness and
initial velocities under the hypotheses named in the proof guide.

### Strict total positivity of winding coefficients on a continuous line

[Paper](paper/winding-tp.pdf) · [Source](paper/winding-tp.tex) · [Proof and checks](results/winding-tp.md)

A stand-alone candidate in total positivity and probability.
Theorem 1.1 treats every number of offsets and all confluent
derivative blocks of a single moving coordinate. Theorem 3.1
gives a criterion using larger circles. Theorem 6.1 gives a
centered noise law with a strictly totally positive density
under integer translates.

The two-offset application overlaps with the Hurwitz paper.
If submitting both, keep the common-factor classification there
and present the many-offset heat theorem here. Review the
uniform interpolation bound, the Schur complement and the
imaginary shifts independently. Check prior work on cyclic
variation diminution, integer translates and probabilistic
representations of positive approximation operators before
claiming priority. This draft has no Lean verification.

### Strict minors of doubly infinite Hurwitz matrices

[Paper](paper/strict-hurwitz.pdf) · [Source](paper/strict-hurwitz.tex) · [Proof and checks](results/strict-hurwitz.md)

A candidate for a separate matrix analysis paper. The main result
decides strictness of any individual minor from the reduced supports
and the numbers of common factors. The winding application covers
arbitrary circle endpoints, partial turns and pairs of value and
derivative rows. It depends on the zero motion in the winding draft
and Proposition 6.2 of the mixed derivative draft.

Before submission check the bilateral criterion against the
literature on Toeplitz minors and almost totally positive matrices.
The finite positive-diagonal test for stable polynomials has a
precedent in [Kemperman](https://doi.org/10.1137/0513025). Credit
[Dyachenko](https://arxiv.org/abs/1608.04440) for the product
classification. Review the passage to strictness for infinite
products and the orientation of the partial turn independently.

### The four-point heat inequality on SU(3) at every positive time

[Paper](paper/price-su3.pdf) · [Source](paper/price-su3.tex) · [Proof and checks](results/price-su3.md)

A candidate for a separate computer-assisted paper. It treats
[Price’s question](https://arxiv.org/pdf/1612.07306#page=7)
at every time on an irreducible rank-two space. The resulting
matrix Harnack coefficient is sharp. The angular comparison on
distance spheres applies to other multiplicities and has a short
analytic proof. Keep it here as part of the geometric reduction.

I would seek separate readings of the wall limit in Section 6
and the error propagation in Section 8. In particular check the
affine wall, the normalization by the fourth power of q only on
the two left panels and the analytic division at a = 0. Rebuild
both scripts and compare the direct checks at noncommuting pairs.
The full inequality on PSU(3) remains open in these drafts.

### The four-point heat inequality on compact symmetric spaces with rank-one local factors

[Paper](paper/price-products.pdf) · [Source](paper/price-products.tex) · [Proof and checks](results/price-products.md)

For alphaXiv I would combine this result with the analytic part
of the [rank-one paper](paper/rank-one.pdf). Lead with the
all-time theorem for arbitrary spherical identifications and
flat translations. Include the Jacobi slope proof for the remaining
irreducible factors and make the flat quantitative input easy to
locate. Keep the [flat entropy paper](paper/gaussian-heat.pdf)
independent. Retain the earlier [antipodal quotient study](paper/antipodal.pdf)
for its scaled-time theorem, fixed geodesics and reversal examples.

Review the maximization at fixed crossed inner products in
Lemma 2.1, the conditioning and the spectral lower bound in
Lemma 3.1, association after reweighting in Section 4 and the
finite projection argument in Lemma 5.1. The local rank restriction
matters. The theorem already allows high global rank.

### The sharp four-point heat inequality at short times on compact symmetric spaces

[Paper](paper/price-short.pdf) · [Source](paper/price-short.tex) · [Proof and checks](results/price-short.md)

I recommend a separate geometry and analysis paper. Its main
theorem gives a time interval uniform in all points on every
locally irreducible symmetric space of compact type, including
non-simply-connected spaces. The exact best constant, the
strict remainder and the proof at the cut locus are reasons
to present it independently of the character estimates at
large times. The theorem applies to products factor by factor.

For review, prioritize the normal-fiber Laplace expansion in
Lemma 4.1, the moved tubes and the quarter-time calculation in
Proposition 5.1 and the volume and energy comparisons in
Lemmas 6.1 and 6.2. Check the sharp coefficient against the rank-one
literature. This does not resolve the intermediate times in
higher rank or quotients coupling different local factors.

### Price’s heat inequality on compact Lie groups at large times

[Paper](paper/price-groups.pdf) · [Source](paper/price-groups.tex) · [Proof and checks](results/price-groups.md)

A priority for independent review as a separate representation
theory and heat kernel paper. Its result on [Price’s question](https://arxiv.org/pdf/1612.07306#page=7)
holds for all pairs at sufficiently large times. It is independent
of the rank-one argument and the winding papers. Check Lemma 3.2
near nonidentity kernel points, the passage from skew infinitesimal
actions to a positive spectral projection, and the representation
counts for SU(4). The uniform relative error and its optimal
exponent distinguish the result from a pointwise late-time expansion.
Compare any new work on sharp matrix Harnack estimates before submission.

#### The four-point heat inequality at large times on every compact connected Lie group

[Paper](paper/price-quotients.pdf) · [Source](paper/price-quotients.tex) · [Proof and checks](results/price-quotients.md)

I would combine the large-time results for alphaXiv. Lead with
the theorem for every compact connected Lie group and every
bi-invariant metric, including the equality cases. The new proof
is independent of the simpler proof for simple Lie algebras.
Keep the explicit SU(n) estimates and the sharp rate from that
paper as a quantitative second half. Keep the all-time work on rank-one local
factors separate from these large-time results.

Review the minimal factorizations in Section 2, the cost gap for
paths in Section 4 and the finite inclusion–exclusion in Lemma 5.1.
Check the matching of repeated labels with the spectral expansion.
The [earlier partition proof](https://github.com/chcaru/heat-kernel-monotonicity/blob/bba5959d3cea963235da4dc3876295ac59609880/paper/price-quotients.pdf)
is still available for comparison. The restriction on orthogonal
central frequencies has been removed.

### Equality in the Gaussian heat inequality and relative entropy at fixed covariance

[Paper](paper/gaussian-heat.pdf) · [Source](paper/gaussian-heat.tex) · [Proof and checks](results/gaussian-heat.md)

I would submit this as one independent paper after a probability
and complex geometry review. The Kummer embedding explains both
the all-time torus theorem and the strict relative entropy
comparison. The entropy comparison and its sharp fourth-order
stability are the main reasons to keep the two parts together.
This strengthens a [known inequality](https://arxiv.org/abs/1502.04796)
on tori. It is independent of the large-time argument for groups.

Check the polarization in Lemma 2.1, the squared parity weights
in Theorem 4.1, the distinction between precision and inverse
covariance in Proposition 5.1, and the marginal entropy correction
in Proposition 7.2. Compare the diagrammatic literature cited in
Section 8 before making any claim about priority for its expansion.
Keep the center restriction and the half-integer counterexample
in a submission.

### Positive interpolation of central heat values

[Paper](paper/central-heat.pdf) · [Source](paper/central-heat.tex) · [Proof and checks](results/central-heat.md)

A candidate for a separate paper on heat and finite subgroups.
The reflection proof on the flat torus and the strict jump rates
are self-contained. The SU(n) application needs the winding zero
theorem. Its quantitative gradient estimate uses the contraction
paper as well. Lead with the simplex and the Markov generator.
Check the literature on theta functions for root lattices,
interpolation by heat translates, and thermal comparison on
compact groups. Distinguish the flat constant in Corollary 5.1
from the group constant in Price's question.

### Heat kernel ratios on the center of SU(n)

[Paper](paper/su-central-order.pdf) · [Source](paper/su-central-order.tex) · [Proof and checks](results/su-central-order.md)

A candidate for a separate paper together with the winding zero
theorem. Its main result orders all central ratios strictly in
time. Review the gap comparison on the half-line, the folding of
the totally positive matrix and the constant term calculation
for the energy. Consider moving the last section into the
noncentral edge paper when consolidating the new proof.
Check the literature on heat-kernel ratios and integrable
systems before claiming priority.

### A phase inequality for neighboring heat determinants

[Paper](paper/su-phase.pdf) · [Source](paper/su-phase.tex) · [Proof and checks](results/su-phase.md)

Keep this argument with the noncentral edge work. It settles
the conditional mean of one component and bounds unweighted
blocks of the other. Review the projection at the singleton
pair, the boundary signs at the zeros and the effect of changing
a geometric parameter under conditioning. The [first-foot theorem](paper/su-mean.pdf)
now uses two phases, one on each side of the rectangle.

### Heat peaks on the center of SU(n)

[Positive fraction](paper/su-linear.pdf) · [Source](paper/su-linear.tex) · [Proof and checks](results/su-linear.md)

Combine the two central peak drafts as **one** independent follow-up
to the classical groups paper. Lead with uniqueness for 1 ≤ k ≤ εn
and the uniform cosine law on the whole center. Include the
ordering up to c₀√n and the inverse-time inequality at the cut
locus. Use the second draft for the finer expansion and the spatial transition
at the peak in its smaller range. Retain the short uniform proof
as supporting material for the classical groups paper.

Review the slope variable and the limiting power in Theorem 2.2.
In the positive fraction paper check the passage from four parity
factors to the strip estimate, the averaged bound in Lemma 4.1,
the cancellation at real zeros in Lemma 5.1, the normalization
at zero tilt in Lemma 5.2 and the return to an
individual Fourier coefficient in Section 6. Both drafts use
analytic inputs from the classical groups paper.

#### Successive central heat peaks

[Paper](paper/su-peaks.pdf) · [Source](paper/su-peaks.tex) · [Checks and scope](results/su-peaks.md)

Check the contour shift and the relative error after the oscillatory
Gaussian integral in Proposition 2.1. Review the geometric mean
normalization in Section 3 and the passage from small tilted variance
to second differences of coefficient logarithms. The winding law for
fixed supercritical duration and fixed winding is in
[Liechty and Wang, Theorem 1.2](https://arxiv.org/pdf/1312.7390#page=8).
The proof here needs uniform lower bounds with changing parameters
and an estimate for the Casimir-weighted sum. No explicit lower
cutoff in degree follows from the asymptotic argument.

### A unique time of geodesic heat kernel decrease on adjoint spaces of type C₃

[Paper](paper/psp3.pdf) · [Source](paper/psp3.tex) · [Group proof](verify/check_psp3.py) · [Integer calculation](verify/audit_psp3.py) · [Six cases](verify/check_c3.py) · [Polynomial audit](verify/audit_c3.py) · [Second sign calculation](verify/audit_c3_signs.py) · [Proof record](results/psp3.md)

Theorem 1.1 gives exactly one good time on a compact simple group.
Theorem 9.1 proves the same result on every irreducible adjoint
space of restricted type C₃. Keep these together. The earlier
[group draft](https://github.com/chcaru/heat-kernel-monotonicity/blob/dcecfbacf7f15882e4f67a1de47b150eb91f6252/paper/psp3.pdf)
is superseded. The geometric conclusion in Theorem 7.1
locates the exact maximizing endpoint for the increase in density
near the crossing. The group proof uses a singular Weyl quotient
and a Gaussian expansion. Keep it separate from the sphere theorem
if submitting both, with the shared angular calculation and its
code clearly acknowledged.

Have a Lie theorist check the metric, parity and the two derivatives
on the singular edge in Section 3, then the centralizer argument in
Theorem 6.2. Ask a numerical analyst to audit the Bernstein margin
with the infinite tail, the strict barycentric test and the two
Hessian calculations. The programs import the two subdivision
procedures from the sphere paper. Archive those two files and
the eight checks in the proof record. In Section 9 check the angular scale
in the Jacobi formulas, the projection to even sums and the normal
Hessian on singular orbits. The separate polynomial calculation
tests every retained spectral input. A second program proves the
time and space inequalities for all six cases using integer
arithmetic and a different triangulation. It shares the analytic
reduction and the tail bounds with the first.

Section 10 compares the two lifts for all six spaces through time
1/64. Check the weighted flux at intersecting walls, the matching
at squared distance 15 and the direction of the two derivative
inequalities. The [scalar estimates](verify/check_c3_bounds.py)
include the smallest margin, for EVII. In Section 11 the
[direct](verify/check_c3_early.py) and [transposed](verify/audit_c3_early.py)
recurrences cover the interval from 1/64 to 1/8. Both use the Jacobi
Pieri formula. Check the spectral shift, the extra one-step terms
and the tail beyond eigenvalue 36,000.

### A compact symmetric space with exactly one time of geodesic heat kernel decrease

[Paper](paper/isolated.pdf) · [Source](paper/isolated.tex) · [Verification details](results/isolated.md)

Prioritize this for a separate preprint alongside the classification.
The six-dimensional example gives a short way to state the discovery.
Even the convolution of two copies of a good heat kernel can lose
geodesic decrease. The paper proves a result in every sphere dimension
at least two and classifies the simultaneous flip at common radius.
Theorem 9.1 quantifies how failure returns on the two sides.
Theorem 10.1 proves rigidity for arbitrary radii at fixed sphere
dimension at least two. Keep both theorems with the example. Have
the analysis reviewer check the exponential comparison in Proposition
10.2 and the distinction between the two- and three-factor tests.

The main theorem can be read independently. Disclose the overlap of
Appendix A with the rank-one and moving-zeros papers, the scalar cut
test from Section 8 of the exceptional paper and the interpretation
of the crossing in the cold-spots paper. The flat paper gives a general result
for the circle component. Have a numerical analyst check the uniform
dimension bounds and the time-axis proof in Sections 5–7. Two
implementations verify the brackets and spatial inequality. A
[separate integer proof](verify/audit_isolated_times.py) checks
the time axis without using the brackets as inputs. Two programs
also verify the finite range in Section 11 by different derivatives.

[Theorem 1.3](paper/isolated.pdf#page=2) extends the classification
to every subgroup of coordinate flips at common radius or common
sphere dimension at least two. Review the shifted maximum principle
in §13, the two alternatives in Lemma 14.1 and the variation of three
equally short lifts in Lemma 15.2. The projection argument draws on
§23 of the flat paper. The new ingredient is the three-path test for
blocks containing several spheres. Keep the result with the isolated
time paper. [The verification note](results/isolated.md#subgroups-of-coordinate-antipodes)
describes three implementations of the finite parity inequalities
and the reach of the combinatorial checks.

### Geodesic heat kernel monotonicity on compact symmetric spaces

[Paper](paper/classification.pdf) · [Source](paper/classification.tex) · [Exact checks](verify/check_classification.py) · [Second calculation](verify/audit_classification.py)

Lead geometry candidate for independent review. The paper now treats
all compact connected globally symmetric spaces. Theorem 1.3 covers
flat tori without any symmetry assumption on their lattices. Prioritize
the triangle argument in Section 7, the midpoint Hessian constraint
in Section 8 and the regular versus conjugate comparison in Proposition
9.2. The [global checks](verify/check_global.py) test the multiple-lift
cases on binary quotients. Ask a symmetric-space specialist to check the global lattice
conventions, the folded order argument with zero multiplicities, the
rank-three eigenspace tie, the rank-four second level and the E-type
edge and quotient tests. The two programs reconstruct the exceptional
sums by different methods. Theorem 12.1 strengthens the time
quantifier to infinitely many distinct times. Seek a separate
analytic review of the differentiated remainder in Lemma 11.1
and the first correction on the oriented Grassmannian in ℝ⁸.
The spectral tie in ℝ⁹ occurs on a different space.

Keep the classification together as one paper. Its appendix repeats
the mixed derivative computation from the exceptional paper with
attribution. Before submitting both, consolidate that overlap. Reserve
the companion for the time comparison, critical manifolds and
single-time results. Keep the stronger individual-time failures on
special unitary groups in the classical paper.

### Where the heat kernel can increase at short times on compact symmetric spaces

[Paper](paper/short-rises.pdf) · [Source](paper/short-rises.tex) · [Checks with explicit Gaussian tails](results/short-rises.md)

I would circulate this separately for geometric analysis review.
It proves a finite criterion in the simply connected case and
explains why every fixed segment can have short-time decrease even
when the space fails the test at every time. It derives the leading
face amplitude independently. The classification paper still needs
its first correction when the leading tangent derivative vanishes.

Check the constancy of midpoint orbit volume, the uniform passage
to the tilted velocity covariance in Lemma 2.1, the cone estimate at
intersections of walls and the exclusion of earlier rises on the
same ray. Compare [Seco and Patrão](https://arxiv.org/abs/2204.11984)
for the geometry and [Neel](https://arxiv.org/abs/math/0605700)
for the midpoint method. Section 5 takes the short-time limit
before the large-degree limit. A joint estimate would be stronger.

Section 6 uses [the projection sign](paper/su-projections.pdf#page=2)
to pass from a moving ray to one fixed ray and one interval valid
above any given positive time. Its short-time derivative argument
and [Gaussian calculation](verify/check_edge_persistence.py) are
separate from the formal proof of the sign. The same section treats
mixtures with no lower time cutoff.

[Section 7](paper/short-rises.pdf#page=10) proves the
common-interval criterion with a quantitative lower bound for
the derivative in arclength. The [Lean formalization](lean/CommonStatement.lean)
includes the converse even for a single fixed comparison, the
short-time logarithmic rate at arbitrary pairs of points, and the
Green and fractional integral identities. A [second set of statements](lean/RegularityStatement.lean)
covers arbitrary subtractions, joint real analyticity and divergence
at the pole, including the critical Mellin order.

[Section 8](paper/short-rises.pdf#page=14) gives one list of rays
and intervals for every positive time cutoff and every admissible
mixture. Lean covers [both directions of Theorem 8.1](lean/WidthStatement.lean)
on the first edge and [the common order criterion](lean/OrderStatement.lean).
The two-term onset and width expansions and the general symmetric-space
estimates use the written proof. Review the traceless block of the
Hessian and the small-time uniformity when the prescribed width varies.

[Section 9](paper/short-rises.pdf#page=21) treats one complete ray
in degree four. Review cancellation at each endpoint, the [two-variable
sign calculation](verify/check_su4_ray.py) and its [independent check](verify/audit_su4_ray.py).
The order thresholds use [incomplete Gamma integrals](verify/check_su4_mellin.py)
and [a separate dyadic quadrature](verify/audit_su4_mellin.py).
Keep these examples with the general results.

### Geodesic heat kernel monotonicity on flat surfaces and two classes of tori with reflections

[Paper](paper/flat-surfaces.pdf) · [Source](paper/flat-surfaces.tex) · [Proof notes](results/flat-surfaces.md) · [Gaussian and Fourier checks](verify/audit_flat_surfaces.py)

High priority for an independent submission. This addresses
the two questions after Proposition 4.4 of
[Burchard and Martínez, page 18](https://arxiv.org/pdf/2502.08212#page=18).
The conclusion in dimension two has a single-time quantifier. The
diagonal argument for nontori works in any dimension. Section 7
locates a nonzero derivative at every farthest point of every
excluded two-torus. [Section 8](paper/flat-surfaces.pdf#page=8) locates
global minima for finite positive sums by two reflections and a
curvature test. The comparison with the preprint by
[Chen, Long and Zhang, Theorem 1.1](https://arxiv.org/pdf/2611.19067#page=4)
uses their critical point classification only for the last observation
on a single kernel. [The numerical checks](verify/check_flat_reflections.py)
test both mirror comparisons including the limiting boundary signs.

[Sections 9–18](paper/flat-surfaces.pdf#page=11) prove the analogous
single-time result under irreducible reflection symmetry and for
orthogonal products of these tori. The statement includes all
intermediate lattices between a simply laced root lattice and its
dual. Review the passage from primitive normals to a root system,
the [three-coordinate test](paper/flat-surfaces.pdf#page=18), both
[finite comparisons](results/flat-surfaces.md#the-three-coordinate-calculation)
and the [exceptional lattice signs](results/flat-surfaces.md#finite-sums-and-error-control).

[Theorem 1.6 and §§19–23](paper/flat-surfaces.pdf#page=23) give a
second classification under independent changes of coordinate signs.
In particular check the strict squared-radius ratio bound in
[Lemma 22.2](paper/flat-surfaces.pdf#page=29). It keeps the three-coordinate
test minimizing even when one outside period is shorter. In
[Lemma 23.1](paper/flat-surfaces.pdf#page=30), projection retains
**all** columns in the chosen binary subspace. The [two calculations](results/flat-surfaces.md#independent-changes-of-sign)
of the Hessian bound supplement these geometric arguments.
For arbitrary lattices the general classification requires infinitely
many distinct times.

Sections 5 and 6 use the three-sphere case of the rank-one argument.
The proof is included for independent reading. Disclose the overlap,
link the companion and coordinate the two versions before submission.
Keep the earlier dual checkerboard calculation with this paper or the
classification. Sections 9 and 13 give its argument in the flat setting.

### A sharp matrix heat inequality and a question of Price in compact rank one

[Paper](paper/rank-one.pdf) · [Source](paper/rank-one.tex)

A priority for independent review. The statement is short, the proof is
self-contained apart from the classical radial geometry and Jacobi theory,
and the connection with an explicit question in
[Price, Section 5](https://arxiv.org/pdf/1612.07306#page=7) is direct.
The paper proves the four-factor inequality in compact rank one,
including the equality cases and the optimal matrix bound. The
third-derivative calculation applies to continuous Jacobi parameters.
The comparison in Section 5 also gives a family of metrics converging
monotonically to the Riemannian distance.
For submission use the analytic part with the [extension to rank-one
local factors](paper/price-products.pdf). Keep the combined paper
independent of the Lie group estimates and computational certificates.

### An entropy comparison for finite Ising systems with arbitrary interaction signs

[Paper](paper/entropy.pdf) · [Source](paper/entropy.tex)

Send for a separate statistical mechanics review. The key question
is whether a published comparison already covers the entropy itself
at arbitrary signs, including equality for every positive finite
Rényi order. Distinguish this from the classical comparison of
spin correlations. Section 5 gives the effective coupling comparison
and an exact condition for strictness on finite graphs. Section 6
explains why ordinary majorization fails. The proof needs no heat
kernel theory. Equation (2) supplies the missing entropy estimate
for the antipodal paper. Keep the two papers cross-referenced.

### Heat profiles, critical manifolds and angular order on classical groups and Grassmannians

[Paper](paper/heat-profiles.pdf) · [Source](paper/heat-profiles.tex)

Submit independently. The central questions concern critical manifolds
and changes of the heat profile in time. The interior kernel inequality
has a sharp obstruction over the reals. This is distinct from a
counterexample for the ratio based at the pole. Keep the local proof
with the positive results, including the explicit cancellation of the
Gaussian factors. The finite grids in the repository are diagnostics.

### Normalized diffusion on antipodal quotients of products of spheres

[Paper](paper/antipodal.pdf) · [Source](paper/antipodal.tex)

Submit after the rank-one and entropy papers. Together they settle
the scaled-time comparison for every subgroup, including several
overlapping flips. This paper also exhibits one fixed geodesic
witnessing a rise at every heat time on a family of quotients.
For two unequal radii Section 5 shows how the roles of two
minimizing paths can reverse with heat time. Section 6 proves a
unique reversal for two round two-spheres of squared radii 3/4 and 1,
with failure of geodesic decrease even at the reversal time. The
manuscript cites the exact revisions of both companion proofs. Archive
both verification programs with any submission of Section 6.

### Moving zeros of Jacobi heat kernels and a comparison on the real Grassmannian of two-planes in four-space

[Paper](paper/moving-zeros.pdf) · [Source](paper/moving-zeros.tex)

Keep as a separate analysis paper. Lead with simplicity, strictly
negative velocity and interlacing of the zeros for the whole Jacobi
parameter range. Theorem 4.1 locates the nth zero, including the first
correction, by counting the windings of a limiting theta function.
The finite root equation coincides with
[Voit, Equation (5.1)](https://arxiv.org/pdf/2312.02685#page=24).
Theorem 4.2 gives interlacing across degrees and a fixed-index
approximation with a fifth-order remainder. Compare the polynomial
calculation with [Liggett and Vandenberg-Rodes, Section 4](https://arxiv.org/abs/1009.4899).
The infinite-kernel limit and the angular application each need review.
The latter uses concavity of the spherical slope in the rank-one paper.

This resolves the comparison for **all ordered principal angles** on
Gr₂(ℝ⁴) left open in the heat profiles and antipodal drafts. The
negative result about general transition densities in the heat profiles
paper still holds. Both earlier manuscripts now cite the later proof
and identify which cases remain open.

### Heat kernel order in the G₂ and F₄ alcoves and a family of flat tori

[Paper](paper/exceptional.pdf) · [Source](paper/exceptional.tex)

Review alongside [paper 03](paper/classification.pdf) before separating
it. The two papers share the enlarged reflection calculation. The
four-dimensional case explains the classification of dual checkerboard
tori. Decide whether to present the additional flat results in their
own right after checking this overlap. The same
coordinates give comparisons on two exceptional groups and spatial
decrease on five other symmetric spaces. Have a specialist check the
root normalizations, Lemma 3.1 for each root length and the use of
the polar slice at a vertex. The last section uses the rank-one paper.

The location of the minima for these tori has a
[prior all-scale proof](https://itsdavis.com/solved-conjectures/results/betermin-fcc-bcc-cold-spots/proof/).
Distinguish that result from geodesic decrease and the full list of
critical points. Disclose the shared order argument with Heat profiles.

### Critical manifolds and cold spots on simultaneous antipodal quotients

[Paper](paper/cold-spots.pdf) · [Source](paper/cold-spots.tex)

An independent paper on critical points. Lead with the one-equation
test per face for unequal factors and the complete list of indices for
equal factors. The explanation of which orbits move belongs here.
Explicitly credit the earlier [dual checkerboard minimum result](https://itsdavis.com/solved-conjectures/results/betermin-fcc-bcc-cold-spots/proof/)
and compare the [two-dimensional critical point classification](https://arxiv.org/abs/2611.19067).
The analytic sections use the Jacobi factorization. The flat four-torus
count can also be obtained by the exceptional alcove argument.

Keep the sign certificate in Section 5 with this manuscript. The unique collapse
of the circle of minima occurs around 0.26874. The earlier 0.07230
reversal is a separate event on the same space. Archive both checks
and the interval primitives they import.

## Questions to pursue

- Can the set of good heat times on a compact connected symmetric
  space be finite with at least two elements? Empty sets, singletons
  and the entire positive axis occur.
- Which other irreducible types can have an isolated good time?
- What bounds the number of changes in the minimum set on a product
  of two spheres of arbitrary dimensions and radii?
- Does the ordered comparison in time hold on the five nongroup spaces
  in the exceptional paper despite the obstruction in Proposition 7.1?
- Which subgroups of antipodal flips on identical spheres admit a good
  time when several generators have overlapping supports?
- Can the trace argument for Brownian cutoff profiles be extended
  to the Grassmannian and structure space families? When the scalar
  image of a central quotient is nontrivial, what is its separation
  profile before the uniform density window?
- The [comparison at every foot](paper/su-projections.pdf) controls
  E[Lⱼ] up to D = j/(n−1) on the left half.
  [Total positivity](paper/su-order.pdf) gives unique locations
  for all times. Can their [strict ordering and motion](paper/su-motion.pdf)
  be proved analytically in all degrees? The [growing-degree theorem](paper/su-saddle.pdf)
  covers a positive fraction of the edges above the scaled transition.
  Can the time inequality be extended through the transition?
  Can the first central transition be proved analytically in degrees 5–48?
  Is the threshold 4k < n for eventual decline also the exact
  threshold for a unique temporal peak in every degree?
  Does the order of the peaks persist for 1 ≤ k ≤ εn?
- Can the [central comparison](paper/central-heat.pdf) on SU(n)
  use the heat samples of the group itself in place of the flat
  torus samples? Does the [group four-point inequality](paper/price-groups.pdf)
  extend from large times to the whole positive axis in degrees
  n ≥ 4, even just at central shifts?
- Does the [large-time four-point theorem](paper/price-quotients.pdf)
  extend from all compact connected Lie groups to arbitrary
  compact symmetric spaces?
- Is the heat ratio at two distinct ordered sets of principal angles
  strictly increasing in time on the remaining higher-rank real
  Grassmannians beyond Gr₂(ℝ⁴)? Theorem 6.1 of the heat profiles
  paper rules out a proof using the stated transition-kernel minors.
- Beyond the example of Theorem 6.1 in the antipodal paper, does
  the whole sign-reversal regime in Theorem 5.1 have exactly one
  zero? At common dimension at least two, Theorem 10.1 of the
  isolated-time paper excludes geodesic decrease even at a zero.
- When sphere dimensions and radii both vary, can any remaining
  case beyond Corollary 12.1 of the isolated-time paper give a good
  time? In particular consider a larger sphere of higher dimension.
- Does the four-factor inequality extend to irreducible compact
  symmetric spaces of higher rank beyond [SU(3)](paper/price-su3.pdf)?
  The orbit-averaged inequality of
  the heat profiles paper and the pointwise four-factor inequality
  are distinct. Products follow from rank one.

## Before submission

I recommend specialist review of the arguments and author approval
of the text and attribution. The AI contributions include proof development,
substantial writing and programming. The current drafts belong on the
AI Track under the [alphaXiv submission policy](https://www.alphaxiv.org/docs/submission-policy).
Check the closest literature and link the exact repository revision
used for any computational claims. No alphaXiv submission is recorded here.
