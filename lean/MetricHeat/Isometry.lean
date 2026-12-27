/-
Standard isometry of the arclength interval into the group with its
intrinsic distance. The matrix norm on the ambient linear space should
not be used to measure the distance between the endpoints.
-/
import MetricHeat.Space
import Mathlib.Topology.MetricSpace.Isometry

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold MatrixHeat Real
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n} {X : Mat n}

theorem Axes.compatible (h : Axes B) :
    letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
    letI := h.atlasData
    letI := h.bundle
    IsRiemannianManifold 𝓘(ℝ,Params d) (SU n) :=
  h.isRiemannian

theorem Axes.isometry (h : Axes B) (a : SU n) (hX : PathInGroup X)
    (hT : Tangent X) (hm : Minimizing X) (hp : 0 < cost X) :
    letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
    Isometry (fun r : Set.Icc (0:ℝ) (√(cost X)) => arc a X hX r.val) := by
  letI := h.space.toPseudoMetricSpace
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro r s
  rw [Subtype.dist_eq,Real.dist_eq]
  rcases le_total r.val s.val with hrs | hsr
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hrs)]
    exact h.distance a hX hT hm hp r.property.1 hrs s.property.2
  rw [abs_of_nonneg (sub_nonneg.mpr hsr),dist_comm]
  exact h.distance a hX hT hm hp s.property.1 hsr r.property.2

end
end HeatKernel.FirstFoot.MetricHeat
