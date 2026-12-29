/-
Cutoff error relative to the heat mass at the foot, uniformly over the interpolation time.
-/
import PolarHeat.AnnularError

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]


namespace Patch
variable {P : Patch V X} {R : ℝ → C(X,ℝ)} {D : ℝ}

lemma annular_exponent {u t r s : ℝ} (hr : 0 < r)
    (hu : 0 < u) (hh : u ≤ t/2) (he : (s+3)*u ≤ r^2/2*t) {d : ℝ} (hd : r ≤ d) :
    (r^2/2)/(4*u) + -d^2/(4*u) + 1/(4*(t-u)) ≤ (-s-1)/(4*t) := by
  have ht : 0 < t := by linarith
  have hv : 0 < t-u := by linarith
  have h₁ : 1/(4*(t-u)) ≤ 2/(4*t) := by field_simp;linarith
  have h₂ : (r^2/2)/(4*u) + -d^2/(4*u) ≤ -(s+3)/(4*t) := by
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_right (sq_le_sq₀ hr.le (hr.le.trans hd) |>.mpr hd) ht.le]
  linarith only [h₁,h₂, show -(s+3)/(4*t)+2/(4*t) = (-s-1)/(4*t) by ring]

lemma Annulus.small (h : P.Annulus R) (hb : P.Bounds) (hD : 0 < D) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ Set.Ioo 0 (ε*t), ∀ x,
      D*(1+1/u) * P.gaussian u x * |R (t-u) x| ≤ P.I t 0 := by
  obtain ⟨δ,hδ,hS⟩ := h.support
  have hq : 0 < ‖P.q‖^2+3 := by positivity
  have hp : 0 < δ^2/2/(‖P.q‖^2+3) := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with ε he he'
  filter_upwards [small_interval h.estimate,small_interval (scale_loss hb hD
      (show 0 < δ^2/2 by positivity)),hb.source 1 1 one_pos one_pos,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t hR hn hs ht ht' u hu x
  have ht₀ : 0 < t := ht
  have hm : u ≤ t/2 := by linarith only [hu.2,mul_lt_mul_of_pos_right he' ht₀]
  have hr : 0 < t-u := by linarith [hu.1]
  have h₀ := P.at_zero t ht₀
  rw [P.zero_I]
  by_cases hc : ‖P.y x‖ < δ
  · rw [hS (t-u) hr x hc,abs_zero,mul_zero];exact h₀.le
  have hv := hn _ hu.1 (by linarith)
  have ha := hR _ hr (by linarith [hu.1]) x
  have hl : (‖P.q‖^2+3)*u ≤ δ^2/2*t := by
    have hy := (lt_div_iff₀ hq).mp he
    linarith only [mul_lt_mul_of_pos_left hu.2 hq,mul_lt_mul_of_pos_right hy ht₀]
  unfold gaussian
  simp only [ContinuousMap.coe_mk]
  rw [← mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hv (exp_pos _).le) ha (abs_nonneg _)
    (by positivity)).trans ?_
  rw [← exp_add,← exp_add]
  rw [one_mul] at hs
  exact (exp_le_exp.mpr (annular_exponent hδ hu.1 hm hl (le_of_not_gt hc))).trans
    (hs.trans (mul_le_of_le_one_left h₀.le ht'.le))

end Patch
end
end PolarHeat.Face
