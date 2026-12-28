/-
A uniform complex majorant for nonzero lifts, with extra jet orders allowed.
-/
import ClassicalGroups.GroundTerm

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem int_one {k : ℤ} (hk : k ≠ 0) : 1 ≤ (k:ℝ)^2 := by
  suffices 1 ≤ k^2 by exact_mod_cast this
  rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with h|h <;> nlinarith

theorem norm_square (k : ℤ) : ‖(k:ℂ)‖ ≤ (k:ℝ)^2 := by
  rw [show (k:ℂ) = ↑(k:ℝ) by simp,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : k = 0
  · simp [h]
  nlinarith [sq_abs (k:ℝ),int_one h,sq_nonneg (|(k:ℝ)|-1)]

theorem power_bound (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    (4*a)^m / ↑m.factorial ≤ exp (6*m + a/16) := by
  rw [exp_add,mul_comm (6:ℝ),exp_nat_mul,show (4*a) = 64*(a/16) by ring,mul_pow,
    mul_div_assoc]
  refine mul_le_mul (pow_le_pow_left₀ (by norm_num) ?_ m)
    (pow_div_factorial_le_exp _ (by positivity) _) (by positivity) (by positivity)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) 6
  rw [← exp_nat_mul] at e
  norm_num at e
  exact e

theorem power_linear {k : ℤ} (ht : 0 < T) (hz : ‖z‖ ≤ 2*T) (m : ℕ) :
    ‖(-2*z*(k:ℂ))^m‖ / (m.factorial:ℝ) ≤ exp (6*m + T*(k:ℝ)^2/16) := by
  rw [norm_pow,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat]
  refine le_trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
    (power_bound _ (by positivity) _)
  rw [← mul_assoc]
  exact mul_le_mul (by linarith) (norm_square k) (norm_nonneg _) (by positivity)

theorem choose_bound (r l : ℕ) :
    (r.choose l:ℝ) ≤ exp r := by
  have he : (r.choose l:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast Nat.choose_le_two_pow r l
  refine he.trans ?_
  simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) r |>.trans_eq (exp_nat_mul 1 r).symm


theorem B_bound {q r : ℕ} {k : ℤ} (hk : k ≠ 0) (ht : 0 < T) (hz : ‖z‖ ≤ 2*T) :
    ‖B q r (k:ℂ) z‖ ≤ exp (((2*r+7*q:ℝ)+T/16)*(k:ℝ)^2) := by
  have h1 := int_one hk
  let h := (2*r+6*q:ℝ)*(k:ℝ)^2 + T*(k:ℝ)^2/16
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_card_nsmul _ _ (exp h) ?_) ?_)
  · intro l _
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,norm_pow,
      mul_div_assoc]
    have ha : ‖(k:ℂ)‖^(r-l) ≤ exp ((r:ℝ)*(k:ℝ)^2) := by
      refine (pow_le_pow_left₀ (norm_nonneg (k:ℂ))
        ((norm_square k).trans (le_trans (by linarith) (add_one_le_exp ((k:ℝ)^2)))) _).trans ?_
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le r l)
        (by positivity))
    refine (mul_le_mul (mul_le_mul (choose_bound r l) ha (by positivity) (by positivity))
      (power_linear ht hz (q-l)) (by positivity) (by positivity)).trans ?_
    rw [← exp_add,← exp_add]
    apply exp_le_exp.mpr
    have hq : ((q-l:ℕ):ℝ) ≤ q := by exact_mod_cast Nat.sub_le q l
    unfold h
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ q)]
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (add_one_le_exp q) (exp_pos h).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  unfold h
  nlinarith
end
end HeatKernel.FirstFoot.ShortTime
