/-
Coefficient bounds on a fixed circle. Only the shifted column pays for orders above the matrix size.
-/
import ClassicalGroups.FiniteWindow

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


theorem entry_bound (k z : ℂ) (q r : ℕ) :
    ‖B q r k z‖ ≤ (1/12+‖k‖)^r * 12^q * exp (‖z‖*‖k‖/6) := by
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
  have he := pow_div_factorial_le_exp (‖z‖*‖k‖/6) (by positivity) (q-i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [show (12:ℝ)^q = 12^i * 12^(q-i) by rw [← pow_add,Nat.add_sub_of_le hi'],
    show 2*‖z‖*‖k‖=12*(‖z‖*‖k‖/6) by ring,mul_pow,div_pow (1:ℝ) 12,one_pow]
  apply le_of_eq
  field_simp

variable {k : ℤ} {j : ℕ}

theorem entry_rank (hk : k ≠ 0) (hq : q ≤ m+j) (hr : r ≤ m) (hz : ‖z‖ ≤ T+1) :
    ‖B q r (k:ℂ) z‖ ≤ 12^j * exp ((26/10*m+(T+1)/6)*(k:ℝ)^2) := by
  have hl := int_one hk
  have he : 1/12 + ‖(k:ℂ)‖ ≤ (13/12)*exp ((k:ℝ)^2-1) := by
    linarith [norm_square k,add_one_le_exp ((k:ℝ)^2-1)]
  have ha : (1/12 + ‖(k:ℂ)‖)^r ≤ ((13/12)*exp ((k:ℝ)^2-1))^m :=
    (pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀
      (by linarith [one_le_exp (sub_nonneg.mpr hl)]) hr)
  have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤12) hq
  have hc : ‖z‖ * ‖(k:ℂ)‖ / 6 ≤ (T+1)*(k:ℝ)^2/6 :=
    div_le_div_of_nonneg_right (mul_le_mul hz (norm_square k) (norm_nonneg _)
      ((norm_nonneg _).trans hz)) (by norm_num)
  refine (entry_bound ..).trans ((mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
    (exp_le_exp.mpr hc) (by positivity) (by positivity)).trans ?_)
  rw [pow_add,mul_pow,← mul_assoc,mul_right_comm _ ((exp _)^m) _,← mul_pow,
    show (13/12:ℝ)*12=13 by norm_num]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤13) base_le m
  rw [mul_right_comm _ ((12:ℝ)^j),mul_comm _ ((12:ℝ)^j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity)) ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ m by positivity)]
end
end HeatKernel.FirstFoot.EarlyPeak
