/-
Uniform analytic bounds for the short finite-degree series.
-/
import ClassicalGroups.ShellTruncation

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

theorem entry_bound (k z : ℂ) (q r : ℕ) :
    ‖B q r k z‖ ≤ (1/6+‖k‖)^r * 6^q * exp (‖z‖*‖k‖/3) := by
  rw [B,add_pow,sum_subset (range_mono (show r+1 ≤ max q r+1 by omega))
    (fun i _ hi => by simp [Nat.choose_eq_zero_of_lt (by simp at hi;omega : r < i)]),
    sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono (show q+1 ≤ max q r+1 by omega))
      (fun _ _ _ => by positivity)))
  intro i hi
  have hi' : i ≤ q := by simp at hi;omega
  rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_mul,norm_mul,norm_neg,
    Complex.norm_ofNat,Complex.norm_natCast,Complex.norm_natCast]
  have he := pow_div_factorial_le_exp (‖z‖*‖k‖/3) (by positivity) (q-i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [show (6:ℝ)^q = 6^i * 6^(q-i) by rw [← pow_add,Nat.add_sub_of_le hi'],
    show 2*‖z‖*‖k‖=6*(‖z‖*‖k‖/3) by ring,mul_pow,div_pow (1:ℝ) 6,one_pow]
  apply le_of_eq
  field_simp


theorem sixth (k : ℤ) :
    1/6 + ‖(k:ℂ)‖ ≤ 7/6*exp (((k:ℝ)^2-‖(k:ℂ)‖)/3) := by
  have hl := quadratic_le_exp_of_nonneg (div_nonneg (sub_nonneg.mpr (norm_square k))
    (by norm_num : (0:ℝ) ≤ 3))
  rw [show (k:ℂ) = ↑(k:ℝ) by simp,Complex.norm_real,Real.norm_eq_abs] at hl ⊢
  by_cases h : 3 ≤ |k|
  · have hu : (3:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast h
    nlinarith [sq_abs (k:ℝ),sq_nonneg (((k:ℝ)^2-|(k:ℝ)|)/3)]
  rw [not_le,abs_lt] at h
  obtain ⟨ha,hb⟩ := h
  interval_cases k <;> norm_num at hl ⊢ <;> linarith

theorem column_entry (k : ℤ) {z : ℂ} (hr : (r:ℝ) ≤ T) (hz : ‖z‖ ≤ T) :
    ‖B q r (k:ℂ) z‖ ≤ (7/6:ℝ)^r * 6^q * exp (T/3*(k:ℝ)^2) := by
  have ha := pow_le_pow_left₀ (by positivity) (sixth k) r
  refine (entry_bound ..).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)).trans ?_)
  rw [mul_pow,← exp_nat_mul,mul_right_comm _ _ ((6:ℝ)^q),mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (norm_square k)),
    mul_le_mul_of_nonneg_right hz (norm_nonneg (k:ℂ))]
end
end HeatKernel.FirstFoot.CentralCheck
