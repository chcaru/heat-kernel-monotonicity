/-
The energy differentiated at any interior point of a minimizing segment.
-/
import PolarHeat.PaperQuantifiers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X] {c : ℝ → X} {a : ℝ}

lemma interior_distance (hc : Segment c) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    dist (c 0) (c a) = a * dist (c 0) (c 1) := by
  rw [hc 0 (by simp) a ha,zero_sub,abs_neg,abs_of_nonneg ha.1]

lemma interior_energy (hc : Segment c) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => dist (c 0) (c (u+a))^2 / 2)
      (a * dist (c 0) (c 1)^2) 0 := by
  let d := dist (c 0) (c 1)
  have he : HasDerivAt (fun u => ((u+a)*d)^2/2) (a*d^2) 0 := by
    convert (((((hasDerivAt_id' (0:ℝ)).add_const a).mul_const d).pow 2).div_const 2) using 1 <;> first | rfl | ring
  apply he.congr_of_eventuallyEq
  have h : Tendsto (fun x : ℝ => x+a) (𝓝 0) (𝓝 a) := by
    simpa using (tendsto_id (x:=𝓝 (0:ℝ))).add_const a
  filter_upwards [h.eventually (Icc_mem_nhds ha.1 ha.2)] with u hu
  rw [interior_distance hc hu]
end
end PolarHeat.Riemann
