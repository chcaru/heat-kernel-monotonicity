/-
The covariance bound with a free margin and the signed Fourier test at the first centre.
-/
import ClassicalGroups.AngularTests

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {t w q : ℝ}

theorem expense_ratio (hn : 2 ≤ n) (ht : 0 < t) :
    expense n t = 2*(n*t)*M2 n t*C n t := by
  have : 0 < n := by omega
  have := mean_positive hn ht
  rw [expense_eq,M2]
  field_simp

theorem criterion (hn : 49 ≤ n) (ht : 0 < t) (hb : 5.5 ≤ n*t)
    (hw : 0 < w) (he : w ≤ C n t/(n:ℝ)^2) :
    2*(n*t)*M2 n t ≤ fraction n t*(1+(0.266-0.499/(n*t))/w) := by
  have hj : 0 < n-1 := by omega
  have hl : 1+0 ≤ opposite (n-1) t := by
    linarith only [opposite_ge hj ht,(fraction_lt hj ht).1]
  have h := bump_bound hn ht le_rfl hl
    (translated (Nat.succ_pos _) ht (by push_cast;linarith))
  rw [add_zero,mul_one] at h
  have hd : 0 ≤ 0.266-0.499/(n*t) := by
    rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < n*t)]
    linarith
  have hu := expense_upper (by omega) ht hd hw he le_rfl h
  rw [expense_ratio (by omega) ht] at hu
  apply le_of_mul_le_mul_right _ (mul_pos (mean_positive (by omega : 2 ≤ n) ht) hw)
  rw [← mul_assoc]
  apply le_trans hu
  apply le_of_eq
  field_simp

def bandRatio (q : ℝ) := band q/(1+2*q^4)

theorem small_frequency (hn : 0 < n) (ht : 0 < t) (hu : n*t ≤ 17) :
    exp (-rate n t) ≤ 0.6 := by
  have hp : 0.55 ≤ rate n t := by
    rw [rate,le_div_iff₀ (by positivity)]
    nlinarith [pi_gt_three,pi_gt_d2]
  rw [exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (0.55:ℝ)/4+1)
    (add_one_le_exp (0.55/4)) 4
  rw [← exp_nat_mul, show (↑(4:ℕ):ℝ)*(0.55/4) = 0.55 by norm_num] at hh
  linarith only [hh,exp_le_exp.mpr hp]

theorem first_test (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t) (hu : n*t ≤ 17)
    (hq : exp (-rate n t) ≤ q)
    (hc : 2*bandRatio q < 1) (h : 4*rate n t*bandRatio q < 1-2*(n*t)*M2 n t) :
    deriv (ShortTime.F b) t < 0 := by
  have h0 := exp_pos (-rate n t)
  have h1 := h0.trans_le hq
  refine frequency_test hn b ht le_rfl (small_frequency (Fin.pos b) ht hu)
    (by unfold bandRatio band; positivity) hc.le ?_ ?_
  · have hB : band q = bandRatio q*(1+2*q^4) := by
      rw [bandRatio,div_mul_cancel₀ _ (by positivity)]
    unfold band at hB ⊢
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hq 4)
      (show 0 ≤ 4-2*bandRatio q by linarith)
    linarith only [hB,hl,pow_le_pow_left₀ h0.le hq 9]
  rw [expense_ratio hn ht]
  linarith only [mul_lt_mul_of_pos_right h (mean_positive hn ht)]
end
end HeatKernel.FirstFoot.Ensemble
