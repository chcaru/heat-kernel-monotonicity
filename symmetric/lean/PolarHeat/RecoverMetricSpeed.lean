/-
Short segments in the centered parameter imply a complete metric geodesic.
-/
import PolarHeat.GluedMetricSpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace unitInterval

namespace PolarHeat.Riemann
noncomputable section
open Geometry Geometry.IntervalChart Metric

variable {X : Type} [MetricSpace X] {γ η : ℝ → X} {d t : ℝ}

namespace Affine

theorem of_segments (h : ∀ c : ℝ, ∃ r > (0:ℝ), Segment (γ ∘ win c r)) :
    ∃ d, Geodesic d γ := by
  apply glue
  intro c
  obtain ⟨r,hr,hg⟩ := h c
  refine ⟨r,hr,dist (γ (win c r 0)) (γ (win c r 1)) / (2*r),?_⟩
  intro a ha b hb
  have he := hg _ (Set.Ioo_subset_Icc_self (inside hr ha)) _
    (Set.Ioo_subset_Icc_self (inside hr hb))
  simp only [Function.comp_apply,left hr,normal_length hr] at he
  rwa [div_mul_eq_mul_div,mul_div_assoc] at he

end Affine

end
end PolarHeat.Riemann
