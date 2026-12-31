/-
The one-time comparison and strict and fixed-segment conclusions commute with scaling.
-/
import PolarHeat.ScaledSegments

open Filter MeasureTheory Real
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {e : X ≃ₜ Y} {c s t : ℝ}

open Riemann
variable {K : ℝ → X → X → ℝ} {F : ℝ → Y → Y → ℝ}

namespace Rescales
variable (h : Rescales e c) (a : ∀ t, 0 < t → ∀ x y, K t x y = F (c^2*t) (e x) (e y))
include h a

lemma good (ht : 0 < t) : Good K t ↔ Good F (c^2*t) := by
  refine ⟨fun k => ⟨mul_pos (pow_pos h.pos _) ht,?_⟩,fun k => ⟨ht,?_⟩⟩
  · intro γ hg
    simpa only [Function.comp_apply,a _ ht,e.apply_symm_apply] using
      k.2 _ (h.inverse.segment hg)
  intro γ hg
  simpa only [Function.comp_apply,a _ ht] using k.2 _ (h.segment hg)

lemma strict : Strict K → Strict F := by
  intro k t ht γ hg he
  have hc := pow_pos h.pos 2
  have hg' := h.inverse.segment hg
  have hn : 0 < dist ((e.symm ∘ γ) 0) ((e.symm ∘ γ) 1) := by
    rw [Function.comp_apply,Function.comp_apply,h.inverse.dist_eq]
    exact mul_pos h.inverse.pos he
  simpa only [a _ (div_pos ht hc),mul_div_cancel₀ _ hc.ne',Function.comp_apply,
    e.apply_symm_apply] using k _ (div_pos ht hc) _ hg' hn

lemma rise : FixedRise K → FixedRise F := by
  rintro ⟨γ,hg,hs,hd,u,hu,ht⟩
  have hc := pow_pos h.pos 2
  refine ⟨_,h.geodesic hg,h.segment hs,?_,_,mul_pos hc hu,fun t he => ?_⟩
  · rw [Function.comp_apply,Function.comp_apply,h.dist_eq]
    exact mul_pos h.pos hd
  have hp := lt_of_lt_of_le (mul_pos hc hu) he
  obtain ⟨d,h₁,h₂⟩ := ht (t / c^2) ((le_div_iff₀' hc).mpr he)
  exact ⟨d,h₁,by simpa only [a _ (div_pos hp hc),mul_div_cancel₀ _ hc.ne',
    Function.comp_apply] using h₂⟩

end Rescales

end
end PolarHeat.Walk
