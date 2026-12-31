# Paper 03 · Geodesic heat kernel monotonicity on compact symmetric spaces

**Chris Caruso · December 2026 · v2.0**

[Preprint](paper/classification.pdf) · [TeX](paper/classification.tex) · [Release](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v2.0) · [Verification guide](VERIFY.md)

Release heat at a point, wait, then walk away from the source along a shortest path. Can the temperature rise? On a flat two-torus a single source lifts to a whole lattice of sources. Walking away from the nearest one can bring several others closer.

Call a positive time *good* if the heat kernel never rises along any such path. **Infinitely many distinct good times imply strict decrease at every positive time** on a compact connected globally Riemannian symmetric space. This works even when the observed times tend to zero. Theorem 1.1 and Table 1 give the complete list of spaces. The list distinguishes global forms and includes specific quotients coupling pairs of factors.

Outside the list there are only finitely many good times. At each bad time, the derivative is positive on an open subinterval of some minimizing geodesic. For an excluded irreducible compact-type space or an excluded flat torus, a single geodesic works for all sufficiently large times.

## What is verified

The Lean proofs establish Theorems 1.1–1.3 and 12.1 from their geometric definitions. They also cover the differentiated face expansion of Lemma 11.1 and the first nonzero correction for oriented three-planes in ℝ⁸. The [v1.0 release](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v1.0) preserves the earlier conditional result.

* [`from_roots`](lean/ClassificationStatement.lean#L60) starts with the smooth metric and global point symmetries. It gives the intrinsic distance, the point-source heat kernel with probability volume, the root criterion, the product classification, the time quantifiers and the rise conclusions. [`from_volume`](lean/ClassificationStatement.lean#L105) uses ordinary Riemannian volume.
* [`from_lattice`](lean/ClassificationStatement.lean#L197) constructs the symmetric manifold for any full discrete lattice in a finite-dimensional real inner product space. The allowed lattices are orthogonal sums of scaled copies of ℤ, A₂ and D₄. The empty sum gives the point.
* [`from_face`](lean/ClassificationStatement.lean#L258) gives a uniform bound on the error and its first tangential derivative. [`from_cancellation`](lean/ClassificationStatement.lean#L310) evaluates the first correction. [`oriented_limit`](lean/ClassificationStatement.lean#L353) gives its positive sign on the oriented Grassmannian.

The [claim index](CLAIMS.md) links all 16 numbered results to their PDF pages and indexes all 196 reader theorems. To inspect the claims, read the [statement guide](STATEMENTS.md) and the [separate checks of the proposed types](verify/ReviewClaims.lean) and [geometric conventions](verify/ReviewModels.lean). To trace an argument, use the [hypothesis map](HYPOTHESES.md), [proof ledger](MANIFOLD.md) and [proof references](verify/reader-routes.tsv). The paper cites this [fixed revision of the proof and tests](https://github.com/chcaru/heat-kernel-monotonicity/tree/d88f91ad8838a7aa5eb24b8310699d0a93ff367c).

The [worked examples](verify/ReviewApplications.lean) show how to use the results with ordinary Riemannian volume. One compares different poles at the same time. The other starts from a full lattice and works directly on its metric quotient.

## Reading routes

| Question | Paper | Lean |
| --- | --- | --- |
| How are the heat kernel and minimizing curves defined? | §§1 and B | [Point source](lean/PolarHeat/LeviHeatEquation.lean), [length](lean/PolarHeat/LeastLengthEquation.lean), [four conditions](lean/PolarHeat/LeastLengthAlternative.lean) |
| Why can a covering change the answer? | §§2, 4–6 and 9 | [Curvature roots](lean/PolarHeat/RestrictedRootSet.lean), [table](lean/PolarHeat/RootShape.lean), [global forms](lean/PolarHeat/IntrinsicCartanOrder.lean) |
| Why must an arbitrary lattice split? | §7 | [Shortest vectors](lean/PolarHeat/SimplePeriods.lean), [induction](lean/PolarHeat/FlatAlternative.lean), [classification](lean/PolarHeat/TorusClaim.lean) |
| Which translations can couple factors? | §§8–10 | [Period separation](lean/PolarHeat/IntrinsicSeparation.lean), [intrinsic product](lean/PolarHeat/IntrinsicProduct.lean), [list](lean/PolarHeat/GeometricRootList.lean) |
| What detects failure near time zero? | §§11–12 | [Face expansion](lean/PolarHeat/FullStratum.lean), [cross terms](lean/PolarHeat/TripleCross.lean), [cancellation](lean/PolarHeat/GrassmannianLimit.lean) |

The arguments, manuscript, Lean development and computational checks were substantially AI-generated in Codex. Kernel verification checks the formal declarations. The interpretation of those declarations and the written proof still merit independent mathematical review. This preprint has not undergone peer review.

## Related papers

[Paper 01](https://doi.org/10.83249/0gr7-jn24) proves a rise on SU(n) for every n ≥ 4 at each positive time. [Paper 02](https://doi.org/10.83249/73f0-a712) studies individual times on compact classical groups and further properties of their level sets. Paper 03 classifies global symmetric forms by the set of good times. The individual-time obstruction in 01 is stronger on those groups. The mixed-derivative argument in Appendix A is adapted from the author's [earlier draft, Lemma 3.1](https://github.com/chcaru/heat-kernel-monotonicity/blob/78782b816f7dffdc1d1b956597e764970d433aba/paper/exceptional.pdf).

The focused archive on the [paper 03 release](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v2.0) contains the complete standalone Lean project, the preprint, the tests and the dependency locks. Papers 01 and 02 have a separate build and release.
