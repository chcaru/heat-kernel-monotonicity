/-
A pointwise cosine minorant after cancelling the common-translation Gaussian.
-/
import ClassicalGroups.ThetaBounds

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {b : ℝ}

theorem theta_minoration (hb : 13.5 ≤ b) (x : ℝ) :
    1-9*exp (b/4)*x^2 ≤ H 1 b 0 / H 1 b x * cos (2*π*x) := by
  have hp : 0 < b := by linarith
  have he : 20 ≤ exp (b/4) := by
    have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3.25 by norm_num) 8
    norm_num [sum_range_succ,Nat.factorial] at h
    apply le_trans _ (exp_le_exp.mpr (show 3.25 ≤ b/4 by linarith))
    linarith
  by_cases hx : |x| ≤ 1/4
  · have hc : 0 ≤ cos (2*π*x) := by
      apply cos_nonneg_of_mem_Icc
      constructor <;> nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2,pi_pos]
    apply le_trans _ (le_mul_of_one_le_left hc
      ((one_le_div (H_pos 1 hp x)).mpr (theta_extrema hp x).2))
    apply le_trans _ one_sub_sq_div_two_le_cos
    linarith only [mul_le_mul_of_nonneg_right
      (show 2*π^2 ≤ 9*exp (b/4) by linarith [pi_sq_range.2]) (sq_nonneg x)]
  have hx' : 1/16 ≤ x^2 := by nlinarith [sq_abs x,lt_of_not_ge hx]
  have hr : H 1 b 0 / H 1 b x ≤ 0.505*exp (b/4) := by
    rw [div_le_iff₀ (H_pos _ hp _)]
    have h := mul_le_mul_of_nonneg_left (theta_floor hp x) (show 0 ≤ 0.505*exp (b/4) by positivity)
    apply le_trans _ h
    rw [exp_neg]
    convert theta_ceiling (by linarith : 5.5 ≤ b) using 1 <;> try rfl
    field_simp;ring
  have hh := mul_le_mul_of_nonneg_left (neg_one_le_cos (2*π*x))
    (div_pos (H_pos 1 hp 0) (H_pos 1 hp x)).le
  linarith only [hr,hh,he,mul_le_mul_of_nonneg_left hx' (exp_pos (b/4)).le]

def thetaAdjust (b x : ℝ) := H 1 b 0 / H 1 b x * cos (2*π*x)

theorem theta_period (hb : 0 < b) (x : ℝ) (j : ℤ) :
    thetaAdjust b (j+x) = thetaAdjust b x := by
  have he : H 1 b (j+x) = H 1 b x := by
    rw [← (theta hb _).tsum_eq,← (theta hb x).tsum_eq,
      ← (Equiv.addRight j).tsum_eq (fun k : ℤ => g b (k+x))]
    exact tsum_congr fun k => by simp [add_assoc]
  rw [thetaAdjust,thetaAdjust,he,show 2*π*((j:ℝ)+x)=2*π*x+j*(2*π) by ring,
    cos_add_int_mul_two_pi]
end
end HeatKernel.FirstFoot.Ensemble
