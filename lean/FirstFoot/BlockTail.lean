/-
A bound independent of the depth for the remaining pair cost.
-/
import FirstFoot.BlockWeights

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace BlockCost

variable {z A B : ℝ}

def tail (z : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+3)*z^i*(1-z)^2+z^(i+1)

theorem tail_step (hz : 0 < z) (hu : z < 1) (i : ℕ) :
    tail z (i+1) ≤ tail z i := by
  have h : (((i:ℝ)+4)*z-(i+3))*(1-z) ≤ z := by
    have h₀ : (((i:ℝ)+4)*z-(i+3)) ≤ z := by
      nlinarith only [mul_nonneg (show 0 ≤ (i:ℝ)+3 by positivity) (sub_pos.mpr hu).le]
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (sub_pos.mpr hu).le,sq_nonneg z]
  simp only [tail, Nat.cast_add, Nat.cast_one, pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg
    (pow_nonneg hz.le i) (sub_pos.mpr hu).le)]

theorem tail_bound (hz : 0 < z) (hu : z < 1) (i : ℕ) :
    (1+z)^2*tail z i ≤ 4 := by
  induction i with
  | zero =>
    simp only [tail, Nat.cast_zero, Nat.zero_add, pow_zero, pow_one]
    have h₁ : 0 ≤ (1-z)*(1+4*z^2+3*z^3) :=
      mul_nonneg (sub_pos.mpr hu).le (by positivity)
    linarith only [h₁]
  | succ i ih =>
    exact (mul_le_mul_of_nonneg_left (tail_step hz hu i) (sq_nonneg _)).trans ih

theorem price_succ (hz : 0 < z) (hu : z < 1)
    (hp : B^2*(1+2*z) ≤ 48*z)
    (hA : 0 ≤ A) (ha : 8*z*A ≤ (1-z)^2) (i : ℕ) :
    B*weight z (i+1)*(((i:ℝ)+3)*A+1/8) ≤ 2 := by
  have hw : weight z (i+1) = (1+z)^2*z^i*z := by
    simp only [weight, Nat.succ_ne_zero, if_false, pow_succ]
    ring
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_le_four hz hu hp) (weight_nonneg hz.le _))
    (by positivity))
  rw [hw]
  have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1+z)^2*z^i*((i:ℝ)+3) by positivity)
  have h' := tail_bound hz hu i
  simp only [tail, pow_succ] at h'
  linarith only [h,h']

end BlockCost

end
end HeatKernel.FirstFoot
