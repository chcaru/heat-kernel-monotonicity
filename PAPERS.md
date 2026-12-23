# Paper guide

Research drafts, 23 December 2026. The PDFs in this repository are
working versions. Publication here records the arguments and code.
There is no claim of priority or independent peer review.

## Proposed alphaXiv papers

### Geodesic monotonicity at a single heat time on closed flat surfaces

[Paper](paper/flat-surfaces.pdf) · [Source](paper/flat-surfaces.tex)

First priority for independent review. This is a stand-alone answer to
the two questions after Proposition 4.4 of
[Burchard and Martínez, page 18](https://arxiv.org/pdf/2502.08212#page=18).
The conclusion in dimension two has a single-time quantifier. The
diagonal argument for nontori works in any dimension. The last section
also locates a nonzero derivative at every farthest point of every
excluded two-torus. In evaluating novelty, compare with work on
Gaussian cold spots and the location of torus critical points.

Sections 5 and 6 use the three-sphere case of the rank-one argument.
The proof is included for independent reading. Disclose the overlap,
link the companion and coordinate the two versions before submission.

### A sharp matrix heat inequality and a question of Price in compact rank one

[Paper](paper/rank-one.pdf) · [Source](paper/rank-one.tex)

Second priority for independent review. The statement is short, the proof is
self-contained apart from the classical radial geometry and Jacobi theory,
and the connection with an explicit question in
[Price, Section 5](https://arxiv.org/pdf/1612.07306#page=7) is direct.
The paper proves the four-factor inequality in compact rank one,
including the equality cases and the optimal matrix bound. The
third-derivative calculation applies to continuous Jacobi parameters.
The comparison in Section 5 also gives a family of metrics converging
monotonically to the Riemannian distance.
Keep this paper independent of both the Lie group work and the
computational certificates. The proof uses no experimental input.

### Geodesic monotonicity of heat kernels on compact classical groups

[Main text](paper/su-n-heat-kernel.pdf) · [Computational supplement](paper/higher-su.pdf)

Keep these as a single submission with the finite checks in a separate
appendix or linked supplement. The contrast between SU(4) and SO(6)
is a short way to state what is at stake. The analytic proof and the
supplement share their geometric obstruction. The supplement strengthens
the time quantifier in exactly three degrees.

In a combined version, state the all-time conclusion through SU(7) in
the abstract and first theorem. Mark the dependence on exact computation
for degrees five through seven, update the open range to n ≥ 8, and cite
the source revision of both checks. Preserve the analytic proof for SU(4).
[Revision 6c9c117](https://github.com/chcaru/heat-kernel-monotonicity/tree/6c9c117546455f2e9aa0c6ba0e23c907f70884ea)
fixes the numbering used in the follow-ups.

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

Keep as a companion to the rank-one results while the general
scaled-time problem is open. It establishes strict normalized
diffusion for all subgroups of antipodal flips and gives a family
where one fixed geodesic witnesses a rise at every heat time.
The two statements together justify a separate note. If submitted
on its own, include the two precise inputs from Section 5 of the
rank-one paper and a stable reference to its proof.

## Questions to pursue

- Does any exceptional time exist on SU(n) for n ≥ 8? A single argument
  uniform in the degree would supersede most of the supplement.
- Does the two-time comparison still hold from the pole on real
  Grassmannians of rank at least two? Theorem 6.1 rules out a general
  transition-kernel proof using the stated minor inequality. The
  antipodal note proves the comparison with the pole on Gr₂(ℝ⁴).
- Does the scaled log ratio in the antipodal note increase for an
  arbitrary subgroup? The last paragraph gives a sufficient condition.
- Does the four-factor inequality extend to irreducible compact
  symmetric spaces of higher rank? The orbit-averaged inequality of
  the heat profiles paper and the pointwise four-factor inequality
  are distinct. Products follow from rank one.

## Before submission

Have a human specialist check each manuscript and its attribution.
The AI contributions include proof development, substantial writing
and programming. Use the applicable authorship disclosure under the
[alphaXiv submission policy](https://www.alphaxiv.org/docs/submission-policy).
Check the closest literature and link the exact repository revision
used for any computational claims. No alphaXiv submission is recorded here.
