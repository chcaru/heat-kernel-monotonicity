/-
Every subsegment of the rising exponential minimizes the Riemannian
distance defined by mathlib. The upper bound is attained by the given
smooth curve. For the lower bound every competitor enters the matrix
length comparison.
-/
import MetricHeat.Path
import MetricHeat.Arc

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold MatrixHeat MeasureTheory Real
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n} {X : Mat n}

theorem Axes.arcLength (h : Axes B) (a : SU n) (hX : PathInGroup X)
    (hT : Tangent X) (hp : 0 < cost X) (r s : ℝ) :
    letI := h.atlasData
    letI := h.bundle
    pathELength 𝓘(ℝ,Params d) (arc a X hX) r s = ENNReal.ofReal (s-r) := by
  letI := h.atlasData
  letI := h.bundle
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  simp only [h.speedArc a hX hT hp,setLIntegral_one,Real.volume_Ioo]

theorem Axes.arcEDist (h : Axes B) (a : SU n) (hX : PathInGroup X)
    (hT : Tangent X) (hm : Minimizing X) (hp : 0 < cost X)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ √(cost X)) :
    letI := h.atlasData
    letI := h.bundle
    riemannianEDist 𝓘(ℝ,Params d) (arc a X hX r) (arc a X hX s) =
      ENNReal.ofReal (s-r) := by
  letI := h.atlasData
  letI := h.bundle
  apply le_antisymm
  · rw [← h.arcLength a hX hT hp]
    exact riemannianEDist_le_pathELength
      ((h.smoothArc a hX).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contMDiffOn rfl rfl hrs
  rw [← arc_distance a hX hm hp hr hrs hs]
  exact h.distance_le _ _

end
end HeatKernel.FirstFoot.MetricHeat
