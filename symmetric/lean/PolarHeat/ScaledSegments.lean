/-
Positive similarities preserve the parametrization of minimizing metric segments and complete geodesics.
-/
import PolarHeat.RescaledHeat
import PolarHeat.PaperQuantifiers

open Filter MeasureTheory Real
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {e : X ≃ₜ Y} {c s t : ℝ}

namespace Rescales
variable (h : Rescales e c)
include h

lemma inverse : Rescales e.symm c⁻¹ := by
  refine ⟨inv_pos.mpr h.pos,fun x y => ?_⟩
  rw [← inv_mul_cancel_left₀ h.pos.ne' (dist (e.symm x) (e.symm y)),← h.dist_eq,
    e.apply_symm_apply,e.apply_symm_apply]

lemma segment {γ : ℝ → X} (hs : Segment γ) : Segment (e ∘ γ) := by
  intro a ha b hb
  simp only [Function.comp_apply,h.dist_eq,hs a ha b hb]
  ring

lemma geodesic {γ : ℝ → X} (hg : Riemann.Geodesic (dist (γ 0) (γ 1)) γ) :
    Riemann.Geodesic (dist (e (γ 0)) (e (γ 1))) (e ∘ γ) := by
  intro t
  obtain ⟨r,hr,ht⟩ := hg t
  refine ⟨r,hr,fun a ha b hb => ?_⟩
  simp only [Function.comp_apply,h.dist_eq,ht a ha b hb]
  ring

end Rescales

end
end PolarHeat.Walk
