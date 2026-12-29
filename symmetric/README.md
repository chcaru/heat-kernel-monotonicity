# Paper 03 · Geodesic heat kernel monotonicity on compact symmetric spaces

**Chris Caruso · December 2026 · v1.0**

[Read the preprint](paper/classification.pdf) · [TeX](paper/classification.tex) · [Lean statements](lean/ClassificationStatement.lean) · [Verification guide](VERIFY.md)

Release heat at a point, wait for a fixed time, then follow a shortest path away from the source. Can the temperature rise along that path? A time is *good* when the answer is no for every minimizing segment.

On compact connected globally Riemannian symmetric spaces, the paper proves that infinitely many distinct good times force strict decrease at every positive time along every nonconstant minimizing segment. It classifies the spaces with this property, including quotients that couple different factors. Theorem 1.1 and Table 1 give the list. An excluded space has at most finitely many good times.

### How much does Lean prove?

* **Flat tori.** For every full discrete lattice in a finite-dimensional real inner product space, Lean verifies the classification including existence of the canonical kernel. The permitted lattices are orthogonal sums of scaled copies of the line lattice, the triangular lattice and the four-dimensional even-sum lattice. In every other case one fixed minimizing segment has a positive endpoint derivative at all sufficiently large times.
* **Curved spaces.** The general equivalence and the result for excluded irreducible blocks are conditional theorems. The checked arguments include the derivative and root calculations, order estimates, comparisons between shortest lifts and restrictions on couplings. The construction of the geometric and analytic inputs on all symmetric manifolds remains external. The differentiated face expansion in Lemma 11.1 is a written argument. Lean uses a different local estimate for the sign test.

See [the hypothesis map](HYPOTHESES.md) and Appendix B before interpreting checker output. All proofs, text and computational checks were developed with substantial AI generation in Codex. This is a preprint without independent peer review.

### Reading routes

| Question | Start in the paper | Lean entry point |
| --- | --- | --- |
| What does geodesic decrease mean? | §1 and Appendix B | [Distances and order](lean/PolarHeat/Segment.lean), [metric kernel](lean/PolarHeat/WalkKernel.lean) |
| Why can a covering change the answer? | §§2, 4–6 and 9 | [Cartan table](lean/PolarHeat/IrreducibleTable.lean), [eventual rise](lean/PolarHeat/IrreducibleRise.lean) |
| Why must an arbitrary lattice split? | §7 | [Shortest vectors](lean/PolarHeat/SimplePeriods.lean), [induction](lean/PolarHeat/FlatAlternative.lean), [flat theorem](lean/PolarHeat/FlatFailure.lean) |
| Which translations can couple factors? | §§8–10 | [Cover comparison](lean/PolarHeat/CoverReduction.lean), [period decomposition](lean/PolarHeat/SplitNecessity.lean) |
| How are sequences tending to zero handled? | §§11–12 | [First and second tests](lean/PolarHeat/SingularTest.lean), [Grassmannian](lean/PolarHeat/GrassmannianTest.lean) |
| What hypotheses remain? | Appendix B | [Global inputs](lean/PolarHeat/SymmetricInputs.lean) |

### Related papers

[Paper 01](https://doi.org/10.83249/0gr7-jn24) proves a rise on SU(n) for every n ≥ 4 at each positive time. [Paper 02](https://doi.org/10.83249/73f0-a712) studies individual times on compact classical groups and further properties of their level sets. Paper 03 addresses a different quantifier across all global symmetric forms. The individual-time obstruction in 01 is stronger on those groups. The mixed-derivative argument in Appendix A is adapted from the author's [earlier draft, Lemma 3.1](https://github.com/chcaru/heat-kernel-monotonicity/blob/78782b816f7dffdc1d1b956597e764970d433aba/paper/exceptional.pdf).

This edition has its [own release](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v1.0). Its Lean project stands alone. Reproduction also uses the three Python checks in the top-level `verify/` directory, included in the focused source archive.
