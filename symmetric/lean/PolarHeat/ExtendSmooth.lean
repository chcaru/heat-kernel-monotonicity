/-
Global extension of a smooth germ, retaining its values on a neighborhood.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


/-- Extend a smooth germ on a finite dimensional normed space. -/
lemma extend [FiniteDimensional ℝ E] {f : E → F} {a : E}
    (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  let b : ContDiffBump a := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨fun x => b x • f x,contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases hx : x ∈ closedBall a δ
    · exact (b.contDiff.contDiffAt).smul (hs hx)
    apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
    have h : δ < dist z a := lt_of_not_ge hz
    rw [b.zero_of_le_dist h.le,zero_smul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    rw [show b x = 1 from hx,one_smul]

end
end PolarHeat.Geometry
