/-
Use mathlib's extended metric induced by the Riemannian structure.
It gives the original topology. Distances along the exponential can
therefore be expressed with the standard edist.
-/
import MetricHeat.Distance
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold MatrixHeat Real
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n} {X : Mat n}

theorem Axes.continuousMetric (h : Axes B) :
    letI := h.atlasData
    letI := h.manifold
    letI := h.bundle
    IsContinuousRiemannianBundle (Params d)
      (fun x : SU n => TangentSpace 𝓘(ℝ,Params d) x) := by
  letI := h.atlasData
  letI := h.manifold
  letI := h.bundle
  exact ⟨h.riemann.inner,h.riemann.contMDiff.continuous,fun _ _ _ => rfl⟩

@[implicit_reducible]
def Axes.emetric (h : Axes B) : EMetricSpace (SU n) := by
  letI := h.atlasData
  letI := h.manifold
  letI := h.bundle
  letI := h.continuousMetric
  exact EMetricSpace.ofRiemannianMetric 𝓘(ℝ,Params d) (SU n)

theorem Axes.isRiemannian (h : Axes B) :
    letI := h.emetric.toPseudoEMetricSpace
    letI := h.atlasData
    letI := h.bundle
    IsRiemannianManifold 𝓘(ℝ,Params d) (SU n) := by
  letI := h.emetric.toPseudoEMetricSpace
  letI := h.atlasData
  letI := h.bundle
  constructor
  intro x y
  rfl

theorem Axes.standardDistance (h : Axes B) (a : SU n) (hX : PathInGroup X)
    (hT : Tangent X) (hm : Minimizing X) (hp : 0 < cost X)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ √(cost X)) :
    letI := h.emetric.toPseudoEMetricSpace
    letI := h.emetric.toPseudoEMetricSpace.toEDist
    edist (arc a X hX r) (arc a X hX s) = ENNReal.ofReal (s-r) :=
  by
    letI := h.emetric.toPseudoEMetricSpace
    exact h.arcEDist a hX hT hm hp hr hrs hs

end
end HeatKernel.FirstFoot.MetricHeat
