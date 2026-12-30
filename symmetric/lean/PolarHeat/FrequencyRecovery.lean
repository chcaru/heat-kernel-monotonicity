/-
Recover the unoriented linear frequency from the square of a sinc profile.
-/
import PolarHeat.JacobiFrame

open Filter Real Module Finset Submodule
open scoped Topology RealInnerProductSpace

namespace PolarHeat.JacobiFrame
noncomputable section
open PDE
attribute [local instance] normed inner finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
    {Q : ι → Factor V} (J : JacobiFrame Q) {x : V} {w : J.E}

lemma sinc_live {a : ℝ} (ha : |a| < 1) : sinc (π*a) ≠ 0 := by
  by_cases hz : π*a = 0
  · simp [hz]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  rw [sinc_of_ne_zero hz]
  exact div_ne_zero (fun h => hz ((sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith [pi_pos]) (by nlinarith [pi_pos])).mp h)) hz

lemma freq_le {a b : ℝ} (h : ∀ t : ℝ, sinc (π*(t*a))^2 = sinc (π*(t*b))^2) :
    |a| ≤ |b| := by
  by_contra! hh
  have ha := (abs_pos.mp ((abs_nonneg b).trans_lt hh))
  have he := h a⁻¹
  rw [inv_mul_cancel₀ ha,mul_one,sinc_of_ne_zero pi_pos.ne',sin_pi,zero_div,
    zero_pow (by decide : 2 ≠ 0)] at he
  have hi : |a⁻¹*b| < 1 := by
    rwa [abs_mul,abs_inv,inv_mul_lt_iff₀ (abs_pos.mpr ha),mul_one]
  exact (sq_pos_of_ne_zero (sinc_live hi)).ne he

lemma shape {a b : V} (h : ∀ x : V, |⟪a,x⟫| = |⟪b,x⟫|) :
    a = b ∨ a = -b := by
  have ha := h a
  have hb := h b
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),real_inner_comm] at ha
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg ‖b‖)] at hb
  rcases le_total 0 ⟪a,b⟫ with hp|hp
  · rw [abs_of_nonneg hp] at ha hb
    left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real a b]
  rw [abs_of_nonpos hp] at ha hb
  right
  apply eq_neg_of_add_eq_zero_left
  apply norm_eq_zero.mp
  nlinarith [norm_add_sq_real a b]

end
end PolarHeat.JacobiFrame
