# Paper guide

Research drafts, 23 December 2026. The PDFs in this repository are
working versions. Publication here records the arguments and code.
There is no claim of priority or independent peer review.

## Proposed alphaXiv papers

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

## Questions to pursue

- Does any exceptional time exist on SU(n) for n ≥ 8? A single argument
  uniform in the degree would supersede most of the supplement.
- Does the two-time comparison still hold from the pole on real
  Grassmannians of rank at least two? Theorem 6.1 rules out a general
  transition-kernel proof using the stated minor inequality.
- How much of the four-factor heat inequality in
  [Price, Section 5](https://arxiv.org/pdf/1612.07306#page=7) follows
  from the shape of a single heat profile?

## Before submission

Have a human specialist check each manuscript and its attribution.
The AI contributions include proof development, substantial writing
and programming. Use the applicable authorship disclosure under the
[alphaXiv submission policy](https://www.alphaxiv.org/docs/submission-policy).
Check the closest literature and link the exact repository revision
used for any computational claims. No alphaXiv submission is recorded here.
