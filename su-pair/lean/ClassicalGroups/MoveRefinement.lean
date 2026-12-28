/-
Use a slightly larger coefficient in the marked-site test for finite-size estimates.
-/
import ClassicalGroups.PressureLine

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open Moves

namespace Improved
variable {b x z : ℝ}

def coupon (b z : ℝ) := (z-1)^2 + 3.76*(b-1)*exp (-b)*(z-1) - 3.76*exp (-b)

theorem paid_rate (hb : 5.5 ≤ b) : 3.76*b*exp (-b) ≤ 0.1 := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (b-5.5)) (exp_pos 5.5).le
  rw [← exp_add,sub_add_cancel] at he
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [hb,he,mul_le_mul_of_nonneg_left exp_half.le
    (show 0 ≤ b-5.5+1 by linarith)]

theorem coupon_neg (hb : 5.5 ≤ b) (hz : 0 ≤ z) : 3.76*z ≤ coupon b (-z) := by
  have h := mul_le_mul_of_nonneg_right (paid_rate hb) (show 0 ≤ z+1 by positivity)
  unfold coupon
  linarith only [h,sq_nonneg (z-0.93),mul_nonneg hz (exp_pos (-b)).le,
    sq_nonneg z,hz]

theorem valid_coupon (hb : 5.5 ≤ b) : Moves.Valid b (coupon b) := by
  intro z hz
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-b*(z-1)))
    (exp_pos (-b)).le
  rw [← exp_add,show -b*(z-1)+ -b = -b*z by ring] at hh
  have he := mul_le_mul_of_nonneg_left (coupon_neg hb hz) (exp_pos (-b*z)).le
  apply le_trans _ (add_le_add_right he (coupon b z))
  have hg := mul_le_mul_of_nonneg_right hh (show 0 ≤ 3.76*z by positivity)
  have hf := mul_le_mul_of_nonneg_right (paid_rate hb) (sq_nonneg (z-1))
  unfold coupon
  linarith only [hg,hf,sq_nonneg (z-1)]

def slope (x b : ℝ) := -2*x + x*3.76*(b-1)*exp (-b)
def base (x b : ℝ) := x^2*(1-3.76*b*exp (-b))

theorem scaled_coupon (hx : 0 < x) (b z : ℝ) :
    polynomial 1 (slope x b) (base x b) z = x^2*coupon b (z/x) := by
  unfold polynomial slope base coupon
  field_simp;ring

theorem scaled_valid (hx : 0 < x) (hb : 5.5 ≤ x*t) :
    Moves.Valid t (polynomial 1 (slope x (x*t)) (base x (x*t))) := by
  intro z hz
  rw [scaled_coupon hx,scaled_coupon hx,neg_div,mul_left_comm (exp _),← mul_add]
  have h := valid_coupon hb (z/x) (div_nonneg hz hx.le)
  rw [show -(x*t)*(z/x) = -t*z by field_simp] at h
  exact mul_nonneg (sq_nonneg x) h


theorem move_price (hn : 0 < n) (ht : 0 < t) (hb : 5.5 ≤ n*t) : 0.94*n*(n*t)*exp (-(n*t)) - fraction n t/(2*n) ≤ currentPrice n t := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h := scaled_valid hp hb
  have he := (paid_sum n ht 1 (slope n (n*t)) (base n (n*t))).tsum_eq
  rw [Summable.tsum_finsetSum (fun i _ => price_sum ht _ _ i)] at he
  have hh := sum_nonneg (s := univ) (fun i _ => reward_nonneg ht h (n := n) i)
  rw [he,due,scaled_coupon hp,div_self hp.ne',coupon] at hh
  rw [currentPrice,fraction,C]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh hp.le]


end Improved
end
end HeatKernel.FirstFoot.Ensemble
