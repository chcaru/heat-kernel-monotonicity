# Geodesic heat kernel monotonicity

> **Historical planning document.** The two current editions, their [paper records](su-pair/papers.json) and [proof map](su-pair/VERIFY.md) are in [su-pair/](su-pair/). The seven-paper selection and the files in `submission/metadata/` below describe a previous plan. They are separate from the two-paper GitHub release.

**Start with [the proof on all central edges of SU(n)](paper/su-projections.pdf).**
For every $n\ge4$ and **each** $t>0$, there is a unit-speed minimizing
geodesic from each pole on which the heat kernel has strictly positive
derivative on an open interval. At fixed $n,t$ the same generator works
at every pole. For any $\tau>0$ one generator and one interval
work simultaneously at all $t\ge\tau$.
The [group paper](paper/su-n-heat-kernel.pdf) and
[Lean classification](lean/DegreeStatement.lean) give the converse.
For $n\ge2$, the degrees with decrease at even one positive time
are exactly two and three. In both, decrease is strict on every
nonconstant minimizing segment from the pole at every positive time.

The result is worth submitting. A single argument covers all degrees
and times, the obstruction occurs before the endpoint of a shortest
segment, and the main claim can be checked in Lean from the heat
equation. The distinction between a fixed ray and a ray chosen at
each time is essential. This is a preprint recommendation. It makes
no claim of priority or independent peer review.

## Which papers belong together

The seven papers total 233 pages. Extract the packet and open
`index.html` to view the numbered PDFs and copy the fields for each
one. Open `proof.html` for the four steps of the argument, the full
mathlib-only statements and eleven excerpts from the Lean proofs. Change the time in the SU(4) example
to see when the sign of an endpoint comparison can miss an interior
decrease. Two character calculations and a Gaussian sum check the
[612 values](submission/su4-profile.json) with
[interval arithmetic](submission/check_profile.py). The character
and Gaussian derivatives agree at each sample and at both ends of
all five brackets for interior minima.

Review **01** first, **02** for the full SU(n) classification and
**06** for the results on fixed intervals and inverse powers. The
remaining papers address different spaces and different time
hypotheses. Each row corresponds to one standalone PDF.

| Order | PDF and draft fields | Main result and limits |
|---|---|---|
| 01 | [Central edges](paper/su-projections.pdf) · [fields](submission/metadata/su-projections.json) | One proof of the strict winding bound for every degree and time, both signs and the middle equality, sharp slope ranges, and the geodesic rise. The principal formal result is here. |
| 02 | [Classical groups](paper/su-n-heat-kernel.pdf) · [fields](submission/metadata/su-n-heat-kernel.json) | The dichotomy for SU(n), strict decrease on SO(N) and Sp(r), and the central transition for $n\ge5$. The analytic proof by cases and the [second argument in low degrees](paper/su-n-heat-kernel.pdf#page=49) complement 01. Lean covers the SU(n) dichotomy. Lead with the classification and transition. |
| 03 | [Compact symmetric spaces](paper/classification.pdf) · [fields](submission/metadata/classification.json) | On a compact connected symmetric space, infinitely many distinct good times imply strict decrease at all times. Gives the classification including flat factors and coupled quotients. Relies on earlier positive cases. |
| 04 | [Flat surfaces and tori](paper/flat-surfaces.pdf) · [fields](submission/metadata/flat-surfaces.json) | Answers the two single-time questions in [Burchard and Martínez, p. 18](https://arxiv.org/pdf/2502.08212#page=18). [Two reflections](paper/flat-surfaces.pdf#page=8) locate minima on oblique tori. Two higher-dimensional classifications cover irreducible reflection symmetry and [independent changes of coordinate signs](paper/flat-surfaces.pdf#page=3), including orthogonal products. |
| 05 | [Sphere quotients](paper/isolated.pdf) · [fields](submission/metadata/isolated.json) | Exactly one good time for three identical round spheres of dimension at least two modulo simultaneous antipodes. [Theorem 1.3](paper/isolated.pdf#page=2) classifies arbitrary subgroups of coordinate antipodes at common radius or common dimension at least two. |
| 06 | [Short times](paper/short-rises.pdf) · [fields](submission/metadata/short-rises.json) | Each fixed minimizing ray decreases at sufficiently short times on simply connected compact symmetric spaces. For SU(n), $n\ge4$, the maximal logarithmic gain has order $t^4$. [One ray works above any positive cutoff](paper/short-rises.pdf#page=8). One interval also works for every positive power of the inverse Laplacian. Includes a sharp width test and the complete time and order comparison on one ray. |
| 07 | [Restricted type C₃](paper/psp3.pdf) · [fields](submission/metadata/psp3.json) | Exactly one good time on each of the six irreducible adjoint spaces, including EVII. For PSp(3) the time lies between 0.3720387024543639 and 0.3720387024543640. Two fixed paths suffice to rule out every other time. |

A good time means nonincrease along every minimizing geodesic from the
pole. The examples in 05 and 07 explain why the hypothesis of 03 cannot
be reduced to one time. They share an angular obstruction. Each paper
states its own geometric and computational argument.

Keep the earlier first-edge, all-edge, phase and fixed-point drafts with
01 and 02. The [inventory](submission/INVENTORY.md) groups all 57 PDFs
and the [research guide](PAPERS.md) identifies separate questions.
The [companion catalogue](submission/RELATED.md) extends the numbering
to all 57, adds draft fields for 38 papers and flags 12 to read with
other work. It includes both corrected title records, for the theta
transform and the winding flow.

## What the proof establishes

The earlier revision already contained a proof of the [uniform mean inequality in Lean](https://github.com/chcaru/heat-kernel-monotonicity/blob/9264392280ffebb16581cdd2193bc8345b6d2fd8/lean/FirstFootStatement.lean).
[Its formal proof ended](https://github.com/chcaru/heat-kernel-monotonicity/blob/9264392280ffebb16581cdd2193bc8345b6d2fd8/lean/README.md#scope-boundary)
with a rise in the traceless Gaussian series and shortest lifts in
turn coordinates. The identification with Riemannian heat and the
passage to geodesics were analytic arguments in the paper.
The new construction connects the inequality to the unique, normalized
classical fundamental solution on the matrix group, with a direct
comparison of lengths against piecewise $C^1$ competitors. The
[Riemannian statement](lean/MetricStatement.lean) verifies both
the generator and the intrinsic distance in the same metric.

To check the interpretation, read [the statements](submission/ReviewQuestions.lean)
first. They use sums over the integers, ordinary derivatives, matrix
exponentials, curve lengths and Haar probability. At the first projection
the proof constructs the law uniquely even among signed summable
candidates of total mass one. It proves existence and uniqueness for the
point-source equation and relates its slope to this law. The
[conversion on p. 50](paper/su-projections.pdf#page=50) explains
the determinant factors that cancel in the definition of the law.

1. Put $m=n-1$, $p=1/m$ and $T=\pi^2/t$. At the first perpendicular
   projection $D=p$, [equation (17), p. 6](paper/su-projections.pdf#page=6)
   expresses $1-\mathbb E L_1$ as
   $$\frac{\eta}{2n}\big((n-1)\overline V-(n+1)\overline H\big)+\sum_i d_i b_i.$$
   The term proportional to $1-mD$ vanishes. The first term is strictly
   positive because $\eta>0$ and $\overline H<0<\overline V$.
   [The phase bounds](paper/su-projections.pdf#page=19) and
   [the block comparison](paper/su-projections.pdf#page=24) are the
   key estimates. The weighted sum is nonnegative after grouping.
   Individual summands can have either sign.
2. At the projection the inverse-time derivative of the spatial log
   slope is $2(\mathbb E L_1-1)<0$. The slope tends to zero as
   $T\downarrow0$, so it is negative. In physical time its derivative
   is $2\pi^2(1-\mathbb E L_1)/t^2>0$. See
   [equations (8) and (9)](paper/su-projections.pdf#page=3).
   The Gaussian correction matters off the projection.
3. At $D=p$ the dilation derivative vanishes. Move a little to the
   left. The derivative becomes $(D-p)F_1'(D)>0$.
   Continuity gives an interval strictly before the cut.
   [§C.4](paper/su-projections.pdf#page=36) supplies the
   interior argument and [§C.8](paper/su-projections.pdf#page=41)
   compares lengths on every subsegment.
4. [Equation (52)](paper/su-projections.pdf#page=26) fixes the
   normalization for Haar probability. [Appendix F](paper/su-projections.pdf#page=47)
   constructs the kernel and proves uniqueness even among signed
   competitors with no symmetry assumption. The metric is negative
   trace on skew-Hermitian matrices and the generator is $\Delta$.
   Using $\Delta/2$ would rescale physical time.
5. [Appendix F.1](paper/su-projections.pdf#page=49) computes the metric
   tensor in centered exponential charts. It equals the identity at
   the center and is even, so the coordinate divergence formula
   reduces to the sum of exponential second derivatives. The same
   tensor measures the speed used in the length comparison. After
   rescaling by speed, the test segment is an isometric copy of
   a closed real interval for mathlib’s Riemannian distance.

For the converse, [Appendix C of 02](paper/su-n-heat-kernel.pdf#page=49)
uses finite heat evolutions of powers of $n+\operatorname{Re}\operatorname{tr}$.
Two derivatives multiplied by a time-dependent Weyl denominator
satisfy a coupled maximum principle on the closed triangle in degree
three. At the reflecting side the horizontal component is even and
the vertical one vanishes. In degree two there is just one component.
Normalization gives a point source in the limit. Analyticity and
strict maximality at the pole then exclude a constant subinterval.
An equality argument for lengths handles even isometric intervals
with no smoothness assumed.

For a concrete check, set $t=3/2$ and $u=(-1,11,-5,-5)/16$.
Along $\exp(2\pi i s\,\mathrm{diag}(u))$ in SU(4) the
[character calculation](verify/check_radial_values.py) gives the following
Haar densities, with an omitted tail below $2\cdot10^{-75}$.

| Fraction $s$ of the segment | Density, rounded |
|---|---:|
| 199/200 | 0.980141904774616 |
| 999/1000 | 0.980147722870810 |

Both points are strictly interior. In fact, on this one ray,
[Proposition C.7](paper/su-projections.pdf#page=42) gives
$$k_t'(s)>\frac{1}{2000}e^{-15(t-3/2)/4}
\quad\text{for }t\ge3/2,\quad 199/200\le s\le1.$$
The variable $s$ measures the fraction of the minimizing segment.
The last fortieth contains a unique local minimum, which moves
toward the pole as $t$ increases. The [formal statement](submission/SU4/Question.lean)
includes the distance formula for every subsegment, the derivative
bound and the motion of the minimum. The [proof](submission/SU4/Answer.lean)
uses the heat equation above. The separate numerical bounds locate
the minimum at $t=3/2$ between
$0.993431899454$ and $0.993431899455$.
The [rational bounds](verify/check_su4_interval.py) and the
[interval check](verify/audit_su4_interval.py) give
[two verifications](results/su-projections.md#a-fixed-ray-and-a-moving-minimum)
of the derivative signs. A [third calculation](verify/check_su4_pieri.py)
uses exterior powers to recover 1,771 characters. It encloses the
difference between the two displayed densities at
$5.818096194401019\cdot10^{-6}$ to within $10^{-21}$.
The same [calculation](submission/verification/su4-pieri.txt) checks
the signs at the ends of the [six radius brackets](results/su-projections.md#a-fixed-ray-and-a-moving-minimum)
and the three time brackets in 06. These point checks are separate from the uniform
proof for all $n,t$.

Paper 06 gives the exact time quantifier. For any nonempty set of
positive times, one ray with one common interval of increase exists
if and only if the infimum is positive. A countable set of rays covers
all times. On each edge in Theorem 6.1 the optimal shared terminal
width above a cutoff $\tau$ has order $\tau^3$ as the cutoff tends
to zero. The proof uses the sign in 01, the short-time expansion
and the leading pair of characters. The [time derivative check](verify/check_edge_persistence.py)
tests 12 fixed rays. [Corollary 6.2](paper/short-rises.pdf#page=9)
also applies to the Green kernel and to positive mixtures with
times tending to zero.

[Theorem 7.1](paper/short-rises.pdf#page=10) strengthens the interval
claim. At all $t\ge\tau$ the arclength derivative there exceeds
$c\exp(-(t-\tau)(n^2-1)/n)$ for some $c>0$ independent of the
pole and time. Conversely, if a set of positive times accumulates
at zero, even a single fixed pair with the farther point at least
as hot at all those times is impossible. The proof also gives
the [mean-zero normalization and the Green identity](paper/short-rises.pdf#page=13).

### A sequence of explicit directions

For $k+1>n-1$, put $u=1/(k+1)$, $D=1/(n-1)-u$ and
$z=(1+D)/n$. Take the turns

$$(D-z,\ 1-z,\ -z,\ldots,-z).$$

For every fixed lower bound $\tau>0$, all sufficiently large $k$
give strict increase on the whole interval $[1-u^2,1]$ simultaneously
for all $t\ge\tau$. The same sequence works eventually for every
nonzero positive mixture with an absolutely convergent integral
off the pole. See [the exact integral test](paper/short-rises.pdf#page=12)
and [Theorem 8.1](paper/short-rises.pdf#page=14).
The index threshold may depend on the lower bound or the measure.

More generally, for $u\downarrow0$ and a prescribed width $v>0$,
the condition $v=o(u)$ is necessary and sufficient. Necessity
already follows from weak comparison of just the two endpoints at
arbitrarily small fixed times, eventually along the list.
[Theorem 8.2](paper/short-rises.pdf#page=16) gives the first two
terms of the onset time and the optimal width. If one asks only for
a higher endpoint, the optimal width doubles through both terms.

[Theorem 8.3](paper/short-rises.pdf#page=19) allows the same index
for all positive powers of the inverse Laplacian, including the
Green kernel. For the centered Mellin integral (28), a set of real
orders admits a common rising interval exactly when it is bounded
below. The distance limit (31) also holds at the cut locus.

For $n=4$, $k=11$ gives the direction of Proposition C.7, up to
inversion and permutation. [Theorem 9.1](paper/short-rises.pdf#page=21)
tracks the minimum from its first motion near time $0.7936755$.
The endpoint overtakes the point at $143/144$ near time $1.211213$.
The whole interval $[143/144,1]$ increases strictly precisely from a
time $t_*$ with $1.534821781936 < t_* < 1.534821781937$. At equality
the derivative vanishes only at the left endpoint. The [rational
certificate](verify/check_su4_ray.py) and [second calculation](verify/audit_su4_ray.py)
cover every radius and time. [Corollary 9.2](paper/short-rises.pdf#page=24)
gives the largest interval on this ray that works for all positive
inverse powers. The [eight sign tests](results/short-rises.md#one-complete-ray-in-degree-four)
use two methods of integration.

## What was verified

The matrix proof and associated checks are pinned at
`0ba7b13fb840af2c9bfe97f05ca0786a91380467`.
The Riemannian extension is at
`75b6cf629690570b5582a5d1826d9048ae225455`.
The common interval, mixtures and Green identity are at
`60822e241713875875b97a3a3975feca6a1b5a50`.
The subsequent proof revisions are

| Result | Revision |
|---|---|
| SU(n) classification | `966f9815d89a356810500d24214a2b865cc396a3` |
| Joint analyticity and the diagonal | `a3dfc560e6cb8b2aeecca7234c04f27b882818e0` |
| Necessary and sufficient widths | `78d9ea240c7e7eee82cd8d4d33a5dc8dfeec8067` |
| Joint powers and full Lean audits | `bb034dd1af3dcbb90b8169fd31f7587b999e1a27` |
| Independent statements, their proofs and the explicit SU(4) example | `00655d100da6e966a652eea77ef932a69beb695c` |

Paper 07 uses the additional numerical sources at
`765e7b03a0466416eeb6ea7dfcac7303cd11ef7b`.
Paper 04 uses the [additional reflection check](verify/check_flat_reflections.py)
at `3ea4277881e1f049960759d2acf48a872ee21623`, the
[exceptional and dual calculations](results/flat-surfaces.md#finite-sums-and-error-control)
at `0c23cbe4d69b879d44faabe9d6f65ee94208e800` and the
[intermediate lattice tests](results/flat-surfaces.md#the-three-coordinate-calculation)
at `36ce9fd56141cd9d038f069cf88788fe82f8c909`.
The [coordinate reflection checks](results/flat-surfaces.md#independent-changes-of-sign)
are at `b3e97d0323ab0e4e21f8311c23151f593b48f39b`.
The [sphere comparisons](results/isolated.md#subgroups-of-coordinate-antipodes)
in paper 05 and the algebra audit are at
`dfe290caa639941f28e3806f36b1f5fbd810fa63`.
Paper 06 uses the additional derivative check at
`451a3e7d74466d1c28c1875dd55560f418644e58`.
The prescribed interval tests are in `60822e241713`
and `6df24f2bb62bfe1e59592060d524f7471f3898f0`.
The angle checks in paper 02 are at
`82661154391ef22ac234bfa53257ad48eac71234`.
The remaining comparisons on the fixed ray in 06 are at
`ef7e9f82f5a0ad7f16fae7711dce8bd869825830`.
The seven TeX/PDF pairs and their tables are pinned at
`09cb49584655d6a1911cefc92220f2b31dbe2e86`.
The additional character calculation and its transcript are at
`a0b49186c579873d835296da88e5920adc65f6fe`.
The [combined runner](verify/run_paper_checks.py) and
[printed table comparisons](verify/check_printed_tables.py)
are at `81b85155e1c64948a29de62a7844c1da5b7b9d7a`.
The distribution records its own commit in `START-HERE.txt`.
Short revision identifiers in the manuscripts refer to those source
trees. The release can be built and checked locally before any push.

| Check | Evidence and boundary |
|---|---|
| Independent statement of the problem | [ReviewQuestions.lean](submission/ReviewQuestions.lean) imports only mathlib. Its two questions and the physical-time identity are proved in [ReviewAnswers.lean](submission/ReviewAnswers.lean). [Transcript](submission/verification/review.txt) |
| Explicit SU(4) example | [Review.Four.answer](submission/SU4/Answer.lean) proves Proposition C.7 and the increase between the two interior points at every $t\ge3/2$. [Transcript](submission/verification/witness.txt) |
| Uniform bound | [FirstFootStatement.conclusion](lean/FirstFootStatement.lean) proves full support, total mass one, absolute integrability and the strict mean bound. [Transcript](submission/verification/first-foot.txt) |
| Classical heat equation | [KernelStatement.main](lean/KernelStatement.lean) gives existence, uniqueness and the rise in arclength. The same file expands the class of solutions under `characterization`. [Transcript](submission/verification/matrix-heat.txt) |
| Riemannian formulation | [MetricStatement.main](lean/MetricStatement.lean) constructs the coordinates and an increasing interval on a smooth minimizing geodesic. `equation` and `laplacian` display the PDE. `any_solution` rules out geodesic nonincrease at any one pole. [Transcript](submission/verification/metric-heat.txt) |
| Common interval and mixtures | [CommonStatement.main](lean/CommonStatement.lean) fixes the generator, interval and derivative bound uniformly above a cutoff. The same file covers the pointwise short-time limit at every pair, the rational sequence, the exact convergence criterion for positive mixtures and the effect of the fractional integral on every positive eigenmode. [Transcript](submission/verification/common-ray.txt) |
| SU(n) dichotomy | [DegreeStatement.main](lean/DegreeStatement.lean) derives the two equivalences and the strict rise. `all_segments` and `strict` include every isometric interval. [Transcript](submission/verification/small-ranks.txt) |
| Mixture regularity | [RegularityStatement.main](lean/RegularityStatement.lean) proves off-diagonal real analyticity, the order criterion and the continuous or divergent alternatives at the pole. [Transcript](submission/verification/analytic-mix.txt) |
| Widths | [WidthStatement.main](lean/WidthStatement.lean) gives both directions of the criterion on the first edge. `local_widths` includes the two different local crossings. [Transcript](submission/verification/foot-curvature.txt) |
| Common orders | [OrderStatement.interval](lean/OrderStatement.lean) fixes the same segment for every positive inverse power. `orders` treats real orders, and `distance` gives the limiting squared distance divided by four. [Transcript](submission/verification/joint-rays.txt) |
| Formal dependencies | The [joint audit](lean/README.md#build-and-audit) starts from 12,339 declarations across 1,177 project modules. It finds only `propext`, `Classical.choice` and `Quot.sound`. The [path check](verify/check_proof_paths.py) tests 1,577 direct references in the theorem proofs, including the use of the mean bound in both geodesic theorems. [Transcript](submission/verification/proof-paths.txt) |
| Three proof checkers | Lean and Lean4Lean accepted the joint import of the proof and all 19 readers. Nanoda accepted all 81,325 exported declarations and rejected a copy with an invalid proof of the mean inequality. [Transcript](submission/verification/external-kernels.txt) |
| Independent formulas and finite calculations | [The suite](verify/run_paper_checks.py) runs 80 commands with `--full`. It includes [a direct CDF calculation](verify/check_projection_mean.py), [absolute normalization](verify/check_heat_normalization.py) and the interval and integer checks. [The last command](verify/check_printed_tables.py) compares printed brackets, subdivision counts and lattice calculations against the proof data and logs. |
| Papers | [The PDF audit](submission/verification/preprints.txt) covers 57 papers and 867 pages. It compares rebuilt text, outline, link targets and every rendered page. It also verifies fonts, margins and historical Git paths. A link check in local Git does not establish public availability. |

Lean verifies that local $C^2$ regularity agrees with existence of
an ambient $C^2$ extension. The point-source problem also requires
joint continuity of the kernel and its generator at positive times,
the time derivative and weak convergence to a point mass. The proof
defines the Laplace–Beltrami operator by the coordinate divergence
formula. It does not invoke a separate Riemannian heat kernel library.
The moving-zero asymptotics, general fixed-ray theorem, persistence,
the joint onset and optimal width expansions and the calculations
on the complete SU(4) ray are outside the formal proof. The
formal constructions of common intervals use the first edge.
For paper 02, the SO and Sp comparisons, the central transitions
and the Morse–Bott results use the written arguments and the
stated checks. Papers 03–05 and 07 likewise use the analytic
arguments and any interval or integer checks specified in each.

Replaying a proof in a fresh Lean kernel uses the same kernel
implementation. Three fresh runs of the eight cumulative proof audits
and the direct dependency checks gave identical reports after
normalizing line endings. See the [verification records](submission/verification/README.md).
Lean4Lean follows Lean’s kernel closely. Nanoda uses a serialized
export from Lean. See [the external checker guide](verify/EXTERNAL.md)
for the differences in coverage. The three checkers test the same
proofs. Matching the mathematical intent still needs human review.

The review corrected two product descriptions in §10 of 05 and the
root normalization in §5 of 06. The corresponding displayed identities
were checked against the calculations. See [the detailed proof records](results/)
and the [formal scope](lean/README.md#scope-boundary).

### The exact scope of paper 04

All connected closed flat surfaces are covered. The diagonal argument
in [§2](paper/flat-surfaces.pdf#page=3) also excludes every closed
connected flat nontorus in any dimension. For tori in higher dimensions
there are two single-time results. The lattice reflections act
irreducibly, or the lattice admits independent changes of coordinate
signs in some orthonormal basis. Orthogonal products of tori of
either kind are allowed. In these classes the complete list consists
of sums of scaled $A_1,A_2,D_4$.

The [three-coordinate test](paper/flat-surfaces.pdf#page=18) reduces
both time ranges for the intermediate type A lattices to the same
weighted sum. Two [finite proofs](results/flat-surfaces.md#the-three-coordinate-calculation)
cover 438 ordered pairs in the remaining range after the uniform
bound. The [exceptional cases](results/flat-surfaces.md#finite-sums-and-error-control)
have three calculations using different lattice representations.
[The transcript](submission/verification/flat-roots.txt) also records
the sample comparisons.

[Theorem 1.6](paper/flat-surfaces.pdf#page=3) covers every quotient of
a rectangular torus by half-period translations. For a simultaneous
antipodal shift on $n\ge3$ circles, only $n=4$ with equal radii works.
This explains the circle exception to the sphere question in 05.
The [short record](submission/verification/flat-coordinates.txt)
contains the rational and Fourier checks and a finite test of the
[projection argument](paper/flat-surfaces.pdf#page=30). This last
classification concerns a single heat time. The finite-mixture
extension in §§7 and 18 has narrower hypotheses. The single-time
question for **all** higher-dimensional lattices remains open here.

### What changes for spheres in paper 05

[Theorem 1.3](paper/isolated.pdf#page=2) treats arbitrary groups
of coordinate antipodes under either of two hypotheses. All radii
agree, or all dimensions agree and are at least two. At a good time,
the factors of dimension at least two are unquotiented or split into
independent simultaneous flips on groups of at most three identical
spheres. Every triple must be at its own exceptional time. At common
radius circles must split off, and paper 04 decides their case.

The [three shortest lifts](paper/isolated.pdf#page=20) stay tied as
the common cost varies. This variation is essential for forcing all
three partial derivatives to vanish. The [slope comparison](paper/isolated.pdf#page=17)
then gives a contradiction in the last configuration with two
singletons and a double. See the [three calculations](results/isolated.md#subgroups-of-coordinate-antipodes)
and [recorded output](submission/verification/sphere-codes.txt).
The enumeration of 32,501 codes of lengths one through seven tests
the reduction. The proof applies in arbitrary length. Simultaneous
variation of both radii and dimensions is outside this classification.

### How paper 07 rules out every earlier time

The [C₃ calculation](results/psp3.md) initially left open the possibility
of additional good times below $1/8$ in the five nongroup cases. The
proof now covers all positive times in three ranges.

| Time range | Argument |
|---|---|
| $0<t\le1/64$ | [§10](paper/psp3.pdf#page=16) compares two lifts by the radial heat equation. Only one lift is conjugate. Hamilton's matrix estimate bounds a derivative using three values. The [constant check](verify/check_c3_bounds.py) verifies the rounding and residual bounds. |
| $1/64\le t\le1/8$ | [§11](paper/psp3.pdf#page=20) uses a direct and a transposed Pieri recurrence. They agree on the six spectral polynomials from 1,707,225 retained weights. Integer arithmetic and 640-bit balls each give 216,006 strict Bernstein bounds. Both calculations use the same Pieri identity and analytic tail bound. |
| $t\ge1/8$ | [§9](paper/psp3.pdf#page=11) isolates a single zero in each case. Two subdivisions with 52,684 and 27,453 terminal tetrahedra verify the sign in space at the candidate times. The group also has a separate proof in §§2–8. |

Whether more than one good time can occur in a finite set on a compact
connected symmetric space remains open here.

## Reproduce the release

Use Python 3.12, the pinned packages, pdfLaTeX and the Lean toolchain
selected by [elan](https://github.com/leanprover/elan). Start at the
repository root. On memory-constrained machines, limit concurrency.
The SU sweeps and full Lean builds can each take hours.

```text
python -m pip install -r verify/requirements-papers.txt
python verify/prepare_alphaxiv.py
python verify/run_paper_checks.py --full --jobs 3 --output ../heat-checks
python verify/check_preprints.py --rebuild ../heat-pdfs --compare --history
python submission/check_revisions.py
python submission/check_profile.py
cd lean
lake exe cache get
cd ..
python verify/check_first_foot.py --fresh
python verify/check_matrix_heat.py --fresh
python verify/check_metric_heat.py --fresh
python verify/check_common_ray.py --fresh
python verify/check_small_ranks.py --fresh
python verify/check_analytic_mix.py --fresh
python verify/check_foot_curvature.py --fresh
python verify/check_joint_rays.py --fresh
python verify/check_proof_paths.py
python submission/check_questions.py --fresh
python submission/check_witness.py --fresh
```

Use new directories for the numerical logs and PDF builds.
Without Git history, omit `--history` from the PDF command and
skip `check_revisions.py`. That [second check](submission/check_revisions.py)
matches the printed revision labels and the project bibliography to
the cited source trees. For the seven lead papers it also checks that
the code references point to the same files as in the release.
The Python check without `--full` omits both long SU sweeps and the
comparison with the full logs. With a clean, full Git checkout, the
following command validates the check records and produces a new local
ZIP, separate PDFs and form fields. It makes no network requests.

```text
python verify/prepare_alphaxiv.py --logs ../heat-checks --output output/pdf/alphaXiv
```

The outer ZIP opens with an offline `index.html`. The seven numbered
PDFs are in `submit/` and their matching text and JSON forms in
`fields/`. Use `verification/` for the short transcripts, including the
exterior-power calculation and higher-dimensional lattice tests.
The full numerical run is in
`checks/` when `--logs` was used. `SHA256SUMS` records the uncompressed
file hashes. The nested `sources.zip` holds the complete source tree,
the tracked PDFs and the verification scripts. Extract it and open
this guide inside that tree to use all the relative links. No alphaXiv
credentials are needed to reproduce the packet.

To check the finished ZIP with the Python standard library, run

```text
python submission/check_packet.py output/pdf/alphaXiv/heat-kernel-alphaxiv.zip --git .
```

The [packet check](submission/check_packet.py) compares the numbered
PDFs, fields and transcripts with their source copies. It checks each
numerical log and script against the run report. With `--git .` it
also compares every file in `sources.zip` to the recorded commit.
Omit that option when checking without a repository. For an independent
integrity check, obtain the ZIP digest separately from the sender.

## Before sending

1. Review the numbered PDF and the matching text form. The proposed
   byline is **Chris Caruso**. Confirm authorship, author consent,
   contact details, originality, rights and attribution.
2. Use the [AI Track](https://www.alphaxiv.org/docs/submission-policy).
   The drafts disclose AI-generated arguments, code and writing.
   The [form fields](submission/metadata/) follow alphaXiv’s
   [published metadata specification](https://www.alphaxiv.org/docs/mcp).
   They propose mixed problem selection and AI work on literature,
   experiments, analysis and writing. Confirm the individual contributions
   and the complete tool history, including earlier sessions, before use.
3. Make the proof and numerical revisions available to readers and
   check them from a clean checkout. If using the project repository,
   verify the public commit identifiers first. The local archive already contains the
   proof files. Search by title and byline for existing versions and
   resolve any overlap before submitting a paper.
4. Submit one PDF at a time. Use a new version for an existing paper.
   alphaXiv screening does not provide mathematical peer review.
   Earlier versions remain accessible. A direct submission grants
   permanent hosting and distribution rights under the
   [submission policy](https://www.alphaxiv.org/docs/submission-policy).
   No optional Creative Commons grant is selected by this packet.

The release program does not upload, publish, push or modify any online
account. Record the final public links only after a submission succeeds.
