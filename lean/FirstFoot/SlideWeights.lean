/-
Undo the label shift on the arc before summing over one period.
-/
import FirstFoot.SlideAdjacent
import FirstFoot.ArcWeights

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open MeasureTheory
variable {n p : ℕ} (m : Motion n (p+1)) {T : ℝ} {g d : ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}

theorem original_weights (ha : ArcWeights (m.localX T) d μ x θ) :
    ArcWeights (m.X T) (fun i => d (i-p)) μ x θ := by
  have he (i : ℤ) : m.localX T (i-p) = m.X T i := by simp [localX,slide]
  refine ⟨ha.angle,fun i => ?_,fun i => ?_⟩
  · simpa only [he] using ha.integrable (i-p)
  simpa only [he] using ha.value (i-p)

theorem indexed_fold (ht : 0 < T) (g : ℤ → ℝ)
    (ha : ArcWeights (m.localX T) d μ x θ) (hd : Summable d) :
    HasSum (fun i => d i * m.siteCost T g i)
      (∫ z, ∑ i ∈ range n, Circle.K T (cos (θ z)) (m.X T i-x z) *
        m.residual T (restore p g) i ∂μ) := by
  have hh : Summable (fun i : ℤ => d (i-p)) := (Equiv.subRight (p:ℤ)).summable_iff.mpr hd
  have hs := (m.original_weights ha).fold (m.row T ht) hh (m.residual T (restore p g))
  have he := (Equiv.addRight (p:ℤ)).hasSum_iff.mpr hs
  refine he.congr_fun fun i => ?_
  symm
  change d (i+p-p)*m.siteCost T g i = d i * m.siteCost T g i
  rw [add_sub_cancel_right]

end Motion

end
end HeatKernel.FirstFoot
