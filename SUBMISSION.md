# Geodesic heat kernel monotonicity

**Start with [the proof on all central edges of SU(n)](paper/su-projections.pdf).**
For every $n\ge4$ and **each** $t>0$, there is a unit-speed minimizing
geodesic from each pole on which the heat kernel has strictly positive
derivative on an open interval. At fixed $n,t$ the same generator works
at every pole. For any $\tau>0$ one generator and one interval
work simultaneously at all $t\ge\tau$.

The result is worth submitting. A single argument covers all degrees
and times, the obstruction occurs before the endpoint of a shortest
segment, and the main claim can be checked in Lean from the heat
equation. The distinction between a fixed ray and a ray chosen at
each time is essential. This is a preprint recommendation. It makes
no claim of priority or independent peer review.

## Which papers belong together

The seven papers total 192 pages. The numbers match the files in the
local packet. Each row is one standalone PDF. Use the accompanying
fields for that paper only.

| Order | PDF and draft fields | Main result and limits |
|---|---|---|
| 01 | [Central edges](paper/su-projections.pdf) · [fields](submission/metadata/su-projections.json) | One proof of the strict winding bound for every degree and time, both signs and the middle equality, sharp slope ranges, and the geodesic rise. The principal formal result is here. |
| 02 | [Classical groups](paper/su-n-heat-kernel.pdf) · [fields](submission/metadata/su-n-heat-kernel.json) | The dichotomy for SU(n), strict decrease on SO(N) and Sp(r), and the central transition for $n\ge5$. Its separate proof by cases shares the negative SU(n) conclusion with 01. Lead with the classification and the transition. |
| 03 | [Compact symmetric spaces](paper/classification.pdf) · [fields](submission/metadata/classification.json) | On a compact connected symmetric space, infinitely many distinct good times imply strict decrease at all times. Gives the classification including flat factors and coupled quotients. Relies on earlier positive cases. |
| 04 | [Closed flat surfaces](paper/flat-surfaces.pdf) · [fields](submission/metadata/flat-surfaces.json) | Even one good time forces a rectangular or triangular torus. Answers the two single-time questions in [Burchard and Martínez, p. 18](https://arxiv.org/pdf/2502.08212#page=18). [Two reflections](paper/flat-surfaces.pdf#page=7) also locate the minima of positive sums on oblique tori. |
| 05 | [Three spheres](paper/isolated.pdf) · [fields](submission/metadata/isolated.json) | Exactly one good time for three identical round spheres of dimension at least two modulo simultaneous antipodes. Includes rigidity for radii and dimensions. |
| 06 | [Short times](paper/short-rises.pdf) · [fields](submission/metadata/short-rises.json) | Each fixed minimizing ray decreases at sufficiently short times on simply connected compact symmetric spaces. For SU(n), $n\ge4$, the maximal logarithmic gain has order $t^4$. [One ray works above any positive cutoff](paper/short-rises.pdf#page=8). It also gives a sequence of prescribed intervals and a two-term onset time. |
| 07 | [Restricted type C₃](paper/psp3.pdf) · [fields](submission/metadata/psp3.json) | Exactly one good time on each of the six irreducible adjoint spaces, including EVII. For PSp(3) the time lies between 0.3720387024543639 and 0.3720387024543640. Two fixed paths suffice to rule out every other time. |

A good time means nonincrease along every minimizing geodesic from the
pole. The examples in 05 and 07 explain why the hypothesis of 03 cannot
be reduced to one time. They share an angular obstruction. Each paper
states its own geometric and computational argument.

Keep the earlier first-edge, all-edge, phase and fixed-point drafts with
01 and 02. The [inventory](submission/INVENTORY.md) groups all 57 PDFs
and the [catalogue](PAPERS.md) identifies separate research questions.
The two corrected PDF titles for the theta transform and winding flow
are outside the numbered set.

## What the proof establishes

The [earlier revision](https://github.com/chcaru/heat-kernel-monotonicity/tree/9264392280ffebb16581cdd2193bc8345b6d2fd8)
already contained the uniform mean inequality and its formal proof.
The new construction connects the inequality to the unique, normalized
classical fundamental solution on the matrix group, with a direct
comparison of lengths against piecewise $C^1$ competitors. The
[Riemannian statement](lean/MetricStatement.lean) verifies both
the generator and the intrinsic distance in the same metric.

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
   [Appendix C](paper/su-projections.pdf#page=36) supplies the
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
toward the pole as $t$ increases. At $t=3/2$ it lies between
$0.993431899454$ and $0.993431899455$.
The [rational bounds](verify/check_su4_interval.py) and the
[interval check](verify/audit_su4_interval.py) give
[two verifications](results/su-projections.md#a-fixed-ray-and-a-moving-minimum)
of the derivative signs. This illustration is separate from the
uniform proof for all $n,t$.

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
the [mean-zero normalization and the Green identity](paper/short-rises.pdf#page=12).

### A sequence of explicit directions

For $k+1>n-1$, put $u=1/(k+1)$, $D=1/(n-1)-u$ and
$z=(1+D)/n$. Take the turns

$$(D-z,\ 1-z,\ -z,\ldots,-z).$$

For every fixed lower bound $\tau>0$, all sufficiently large $k$
give strict increase on the whole interval $[1-u^2,1]$ simultaneously
for all $t\ge\tau$. The same sequence works eventually for every
nonzero positive mixture with an absolutely convergent integral
off the pole. See [the exact integral test](paper/short-rises.pdf#page=12)
and [Theorem 8.1](paper/short-rises.pdf#page=13).
The index threshold may depend on the lower bound or the measure.

For $n=4$, $k=11$ gives the direction of Proposition C.7.
[Proposition 8.3](paper/short-rises.pdf#page=16) shows exactly
when this ray works on $[143/144,1]$. It starts working at a
unique $t_*$ with $1.534821781936 < t_* < 1.534821781937$.
At equality the derivative vanishes only at the left endpoint.
The [rational certificate](verify/check_su4_onset.py) and
[the second calculation](verify/audit_su4_onset.py) both rule
out the earlier times. Three series evaluations confirm the
bracket. The [two-term onset law](paper/short-rises.pdf#page=14)
is a separate asymptotic result.

## What was verified

The matrix proof and associated checks are pinned at
`0ba7b13fb840af2c9bfe97f05ca0786a91380467`.
The Riemannian extension is at
`75b6cf629690570b5582a5d1826d9048ae225455`.
The common-interval proof, mixtures, Green identity and joint
audits are at `60822e241713875875b97a3a3975feca6a1b5a50`.
Paper 07 uses the additional numerical sources at
`765e7b03a0466416eeb6ea7dfcac7303cd11ef7b`.
Paper 04 uses the [additional reflection check](verify/check_flat_reflections.py)
at `3ea4277881e1f049960759d2acf48a872ee21623`.
Paper 06 uses the additional derivative check at
`451a3e7d74466d1c28c1875dd55560f418644e58`.
The prescribed interval tests are in `60822e241713`
and `6df24f2bb62bfe1e59592060d524f7471f3898f0`.
The seven TeX/PDF pairs and their tables are pinned at
`d5e8f064b08438f564971b6405518471dbe45b63`.
The distribution records its own commit in `START-HERE.txt`.
Short revision identifiers in the manuscripts refer to those source
trees. The release can be built and checked locally before any push.

| Check | Evidence and boundary |
|---|---|
| Uniform bound | [FirstFootStatement.conclusion](lean/FirstFootStatement.lean) proves full support, total mass one, absolute integrability and the strict mean bound. [Transcript](submission/verification/first-foot.txt) |
| Classical heat equation | [KernelStatement.main](lean/KernelStatement.lean) gives existence, uniqueness and the rise in arclength. The same file expands the class of solutions under `characterization`. [Transcript](submission/verification/matrix-heat.txt) |
| Riemannian formulation | [MetricStatement.main](lean/MetricStatement.lean) constructs the coordinates and an increasing interval on a smooth minimizing geodesic. `equation` and `laplacian` display the PDE. `any_solution` rules out geodesic nonincrease at any one pole. [Transcript](submission/verification/metric-heat.txt) |
| Common interval and mixtures | [CommonStatement.main](lean/CommonStatement.lean) fixes the generator, interval and derivative bound uniformly above a cutoff. The same file covers the pointwise short-time limit at every pair, the rational sequence, the exact convergence criterion for positive mixtures and the effect of the fractional integral on every positive eigenmode. [Transcript](submission/verification/common-ray.txt) |
| Formal dependencies | The [joint audit](lean/README.md#build-and-audit) starts from 11,186 declarations across 1,048 project modules. It finds only `propext`, `Classical.choice` and `Quot.sound`. The [path check](verify/check_proof_paths.py) tests 435 direct references in the theorem proofs, including the use of the mean bound in both geodesic theorems. [Transcript](submission/verification/proof-paths.txt) |
| Three proof checkers | Lean and Lean4Lean accepted the joint import of the proof and all 15 readers. Nanoda accepted all 79,928 exported declarations and rejected a copy with an invalid proof of the mean inequality. [Transcript](submission/verification/external-kernels.txt) |
| Independent formulas and finite calculations | [The suite](verify/run_paper_checks.py) runs 54 commands with `--full`. It includes [a direct CDF calculation](verify/check_projection_mean.py), [absolute normalization](verify/check_heat_normalization.py) and the interval and integer checks. [The last command](verify/check_printed_tables.py) compares the printed brackets and subdivision counts against the logs. |
| Papers | [The PDF audit](submission/verification/preprints.txt) covers 57 papers and 826 pages. It compares rebuilt text, outline, link targets and every rendered page. It also verifies fonts, margins and historical Git paths. A link check in local Git does not establish public availability. |

Lean verifies that local $C^2$ regularity agrees with existence of
an ambient $C^2$ extension. The point-source problem also requires
joint continuity of the kernel and its generator at positive times,
the time derivative and weak convergence to a point mass. The proof
defines the Laplace–Beltrami operator by the coordinate divergence
formula. It does not invoke a separate Riemannian heat kernel library.
The degree-four calculation in Proposition C.7, moving-zero
asymptotics, the general fixed-ray theorem, the necessity of the
width criterion, the onset asymptotics, the optimal width and
the fixed-index calculation are outside the formal proof. Papers 02–05 and 07 rely on their
written arguments and the checks specified in each. The interval
and integer programs are separate from Lean. Replaying a proof in a
fresh Lean kernel uses the same kernel implementation. The three
fresh runs of the Riemannian proof gave identical reports.
Lean4Lean follows Lean’s kernel closely. Nanoda uses a serialized
export from Lean. See [the external checker guide](verify/EXTERNAL.md)
for the differences in coverage. The three checkers test the same
proofs. Matching the mathematical intent still needs human review.

The review corrected two product descriptions in §10 of 05 and the
root normalization in §5 of 06. The corresponding displayed identities
were checked against the calculations. See [the detailed proof records](results/)
and the [formal scope](lean/README.md#scope-boundary).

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
cd lean
lake exe cache get
cd ..
python verify/check_first_foot.py --fresh
python verify/check_matrix_heat.py --fresh
python verify/check_metric_heat.py --fresh
python verify/check_common_ray.py --fresh
python verify/check_proof_paths.py
```

Use new directories for the numerical logs and PDF builds.
Without Git history, omit only `--history` from the PDF command.
The Python check without `--full` omits both long SU sweeps and the
comparison with the full logs. With a clean, full Git checkout, the
following command validates the check records and produces a new local
ZIP, separate PDFs and form fields. It makes no network requests.

```text
python verify/prepare_alphaxiv.py --logs ../heat-checks --output output/pdf/alphaXiv
```

The packet contains `sources.zip` with the source tree, the tracked PDFs
and the verification scripts. Open this guide inside that tree to use
the relative links. The outer ZIP contains just the seven numbered PDFs
in `submit/`, their fields and supporting material. `SHA256SUMS` records
the uncompressed file hashes. No alphaXiv credentials are needed to
reproduce it.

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
   check them from a clean checkout. If using the project repository, verify the public
   commit identifiers first. The local archive already contains the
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
