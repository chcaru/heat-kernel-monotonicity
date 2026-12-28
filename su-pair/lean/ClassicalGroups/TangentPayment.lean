/-
A quadratic lower payment for the reversible coordinate move. This avoids a probabilistic Jensen step.
-/
import ClassicalGroups.MiddleGrid
import ClassicalGroups.EnergyCriterion

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open Moves
variable {b x z : ℝ}

def coupon (b z : ℝ) := (z-1)^2 + 3.6*(b-1)*exp (-b)*(z-1) - 3.6*exp (-b)

theorem exp_half : 240 < exp 5.5 := by
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 5.5 by norm_num) 13
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith

theorem paid_rate (hb : 5.5 ≤ b) : 3.6*b*exp (-b) ≤ 0.1 := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (b-5.5)) (exp_pos 5.5).le
  rw [← exp_add,sub_add_cancel] at he
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [hb,he,mul_le_mul_of_nonneg_left exp_half.le
    (show 0 ≤ b-5.5+1 by linarith)]

theorem coupon_neg (hb : 5.5 ≤ b) (hz : 0 ≤ z) : 3.6*z ≤ coupon b (-z) := by
  have h := mul_le_mul_of_nonneg_right (paid_rate hb) (show 0 ≤ z+1 by positivity)
  unfold coupon
  linarith only [h,sq_nonneg (z-1),mul_nonneg hz (exp_pos (-b)).le,
    sq_nonneg z,hz]

theorem valid_coupon (hb : 5.5 ≤ b) : Valid b (coupon b) := by
  intro z hz
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-b*(z-1)))
    (exp_pos (-b)).le
  rw [← exp_add,show -b*(z-1)+ -b = -b*z by ring] at hh
  have he := mul_le_mul_of_nonneg_left (coupon_neg hb hz) (exp_pos (-b*z)).le
  apply le_trans _ (add_le_add_right he (coupon b z))
  have hg := mul_le_mul_of_nonneg_right hh (show 0 ≤ 3.6*z by positivity)
  have hf := mul_le_mul_of_nonneg_right (paid_rate hb) (sq_nonneg (z-1))
  unfold coupon
  linarith only [hg,hf,sq_nonneg (z-1)]

def slope (x b : ℝ) := -2*x + x*3.6*(b-1)*exp (-b)
def base (x b : ℝ) := x^2*(1-3.6*b*exp (-b))

theorem scaled_coupon (hx : 0 < x) (b z : ℝ) :
    polynomial 1 (slope x b) (base x b) z = x^2*coupon b (z/x) := by
  unfold polynomial slope base coupon
  field_simp;ring

theorem scaled_valid (hx : 0 < x) (hb : 5.5 ≤ x*t) :
    Valid t (polynomial 1 (slope x (x*t)) (base x (x*t))) := by
  intro z hz
  rw [scaled_coupon hx,scaled_coupon hx,neg_div,mul_left_comm (exp _),← mul_add]
  have h := valid_coupon hb (z/x) (div_nonneg hz hx.le)
  rw [show -(x*t)*(z/x) = -t*z by field_simp] at h
  exact mul_nonneg (sq_nonneg x) h
end
end HeatKernel.FirstFoot.Ensemble
