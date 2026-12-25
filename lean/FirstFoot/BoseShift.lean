/-
Exact displacement identities for the logarithmic derivative and pressure.
-/
import FirstFoot.GapWork

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

variable {g d : ℝ}

theorem denominator (hg : 0 < g) (hd : 0 ≤ d) :
    0 < 1+bose g*loss d :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (bose_pos hg).le (loss_nonneg hd))

theorem shift (hg : 0 < g) (hd : 0 ≤ d) :
    bose (g+d) = bose g*(1-loss d)/(1+bose g*loss d) := by
  have hgd := add_pos_of_pos_of_nonneg hg hd
  rw [eq_div_iff (denominator hg hd).ne',bose_exp hgd,bose_exp hg]
  have h₁ : 0 < 1-exp (-(g+d)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hgd))
  have h₂ : 0 < 1-exp (-g) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hg))
  unfold loss
  field_simp
  rw [neg_add,exp_add]
  ring

theorem shift_one (hg : 0 < g) (hd : 0 ≤ d) :
    1+bose (g+d) = (1+bose g)/(1+bose g*loss d) := by
  rw [shift hg hd]
  have hp := denominator hg hd
  field_simp
  ring

theorem shift_pressure (hg : 0 < g) (hd : 0 ≤ d) :
    pressure (g+d) = pressure g*((1-loss d)/(1+bose g*loss d)^2) := by
  rw [pressure,shift_one hg hd,shift hg hd,pressure]
  have hp := denominator hg hd
  field_simp

theorem shift_bound (hg : 0 < g) (hd : 0 ≤ d)
    (he : pressure g - pressure (g+d) ≤ 1/8) :
    (1+bose g*loss d)^2 ≤ 2 := by
  have hu := (difference hg (le_add_of_nonneg_right hd)).trans he
  have hv : 1+bose g*loss d ≤ 9/8 := by
    have h₀ := bose_pos (add_pos_of_pos_of_nonneg hg hd)
    have hs := (eq_div_iff (denominator hg hd).ne').mp (shift_one hg hd)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+bose (g+d))
    linarith only [hs,hu,h₀]
  exact (pow_le_pow_left₀ (denominator hg hd).le hv 2).trans (by norm_num)

theorem work_eval (hg : 0 < g) (hd : 0 ≤ d) :
    work g d = 4*pressure g*((1+2*bose g)*d-1+(1-loss d)/(1+bose g*loss d)^2) := by
  rw [work, force_eq hg, shift_pressure hg hd]
  ring

end Pressure

end
end HeatKernel.FirstFoot
