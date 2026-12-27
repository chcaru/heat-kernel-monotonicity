# Theorem-to-verification map

[01 · SU(n) increase](paper/su-projections.pdf) · [02 · Classical groups](paper/su-n-heat-kernel.pdf) · v1.0-rc1

**Lean** denotes a checked formal statement. **Written** denotes a mathematical argument requiring mathematical review. **Intervals** denotes a proof that also depends on analytic estimates, the interval programs and their arithmetic library. **Test** denotes supporting evidence. No numerical output is a premise of either headline Lean result.

## 01

| Claim | Evidence and entry points |
|---|---|
| Increase before the cut, pp. 1–3 and Prop. F.1 | **Lean.** [MetricStatement.main](lean/MetricStatement.lean) gives an isometric unit-speed exponential and a positive derivative on an open subinterval. [Review.Geodesic.answer](submission/ReviewAnswers.lean) includes the stronger common choice for each lower time bound. |
| Winding comparison, projected signs and sharp ranges, Thm. 1.1 and Cor. 1.2 | **Lean.** [Winding and projection questions](submission/ReviewQuestions.lean), [first foot](lean/FirstFootStatement.lean), [indexed segments](lean/IndexedStatement.lean), [cycle](lean/CycleStatement.lean), [central profiles](lean/CentralStatement.lean), [integer labels](lean/IntegerStatement.lean), [limits](lean/SharpStatement.lean). At positive time the spatial slope and its physical-time derivative have opposite signs at a nonmiddle projection. The inverse-time derivative reverses the latter sign. Away from the projection the segment inequalities use the Gaussian correction. |
| Moving zeros and determinant comparisons | **Lean and written.** [Gap](lean/GapStatement.lean) and [arc](lean/ArcStatement.lean) statements carry trajectory or motion hypotheses. The first-foot conclusion discharges the needed inputs. The full strict real-power determinant assertion in Prop. 4.2, the moving-zero asymptotics in Prop. 1.3, the uniform remainders in Prop. C.2, the alternative Peter–Weyl argument and Appendix E remain written. |
| Kernel identification and metric | **Lean.** [Matrix lengths](lean/MatrixStatement.lean), [spectral sum](lean/SpectralStatement.lean), [moments](lean/HeatStatement.lean), [class equation](lean/GeometricStatement.lean), [kernel construction](lean/KernelStatement.lean), [intrinsic equation](lean/MetricStatement.lean). A moment characterization alone would not identify the classical solution. |
| SU(4), Fig. 1 and Prop. C.7 | **Lean** for the path, minimum, derivative and gain above \(2\cdot10^{-6}\) at \(t=3/2\). See the [question](submission/SU4/Question.lean) and [answer](submission/SU4/Answer.lean). **Test** for the rounded values and 21 plotted points via [the figure check](verify/check_su4_figure.py). |

## 02

| Claim | Evidence and entry points |
|---|---|
| SU(n) dichotomy at each positive time, Thm. 1.1 and Appendix C | **Lean.** [DegreeStatement.main, shape, strict](lean/DegreeStatement.lean) and [Review.Geodesic.answer](submission/ReviewAnswers.lean). Every isometric interval is covered. The high-degree proof is shared with 01. |
| Proof by cases for SU(n) | **Written** in §§3–7, 17–18 and Appendix A, with the large-degree central argument in §§8–14. Includes finite inequalities. See [analytic bounds](verify/audit_su_analytic.py), [middle sizes](verify/audit_su_middle.py), [low degrees](verify/audit_su_low.py) and [rational checks](verify/audit_su_low_exact.py). Only selected auxiliary inequalities in [HeatKernel](lean/HeatKernel.lean) and [Bounds](lean/Bounds.lean) have separate Lean checks. |
| Additional edge proof in degrees 5–48, Prop. B.1 | **Intervals.** [Edge sweep](verify/check_su_edge.py), [records](results/su-edge.md). The short- and long-time estimates overlap the closed panels. This route is separate from the central calculation. |
| SO(N), Sp(r), cover, critical sets and level equivalence, §3 | **Written.** Angular inequalities, comparisons at walls and vertices, normal Hessians, equivariant flow and the lifting argument. |
| Central transition and nearby critical orbits, Thms. 1.3–1.4 | **Written** for degree 4 (Cor. 3.5) and degrees ≥49. **Written and intervals** for degrees 5–48. [Central sweep](verify/check_su_center.py), [records](results/su-center.md). Thirteen crossing brackets in degrees 5–17 also require strict derivative and cubic/quartic bounds. The degree-four computation is a cross-check. |
| Profile, zeros and bridge interpretation, Thms. 6.2 and 11.1 and Cor. 11.2 | **Written** with the cited sources. The centered determinant overlaps 01. The asymptotic calculation and the probabilistic interpretation need their own justification. |

## Conventions and limits

For SU(n), the real metric is \(-\operatorname{Re}\operatorname{tr}(XY)\), the generator is \(\Delta\), and the density uses Haar mass one. The curve definition uses the infimum of integrated Frobenius speed. The heat equation uses spatial slices with ambient \(C^2\) extensions, joint continuity of the solution and Laplacian, a pointwise time derivative and weak convergence against all continuous real tests. In 01 the special entry is last in print and first in Lean. Permutation does not change a class function. In 02 set \(D=nu-1\) on the first edge. Both use \(T=\pi^2/t\). A ray may depend on the chosen lower bound \(\tau>0\) for time.

[Run the proofs](lean/README.md) · [Replay the proof terms](verify/EXTERNAL.md) · [Run the numerical checks](verify/README.md) · [Second interval implementation](verify/recheck_su_panels.py)

The proof-term checkers inspect the same proofs. The two sign programs share the analytic estimates and FLINT. These checks do not establish originality, validate the mathematical specification or replace independent human review.
