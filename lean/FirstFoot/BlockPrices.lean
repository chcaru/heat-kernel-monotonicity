/-
Uniform cost of one nested block in the projection comparison.
The row parameter B is bounded by a quadratic inequality, so no
numerical bounds on square roots enter the proof.
-/
import FirstFoot.Motion

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace BlockCost

variable {z A B : ℝ}

def weight (z : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else (1+z)^2 * z^r

theorem weight_nonneg (hz : 0 ≤ z) (r : ℕ) : 0 ≤ weight z r := by
  unfold weight
  split <;> positivity

theorem price_le_four (hz : 0 < z) (hu : z < 1)
    (hp : B^2*(1+2*z) ≤ 48*z) : B ≤ 4 := by
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < 1+2*z by positivity)
  linarith

theorem price_le_linear (hz : 0 < z)
    (hp : B^2*(1+2*z) ≤ 256*z^2*(1+2*z)) : B ≤ 16*z := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 1+2*z by positivity)
  linarith

theorem price_two_linear (hz : 1/9 ≤ z)
    (hp : B^2*(1+2*z) ≤ 32*z) : B ≤ 16*z := by
  have hz' : 0 < z := by linarith
  apply price_le_linear hz' (hp.trans _)
  have h : 1 ≤ 8*z*(1+2*z) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h hz'.le]

theorem price_zero_two (hz : 0 < z) (hu : z < 1) (hb : 0 ≤ B)
    (hp : B^2*(1+2*z) ≤ 32*z) (hc : A ≤ 1)
    (ha : 8*z*A ≤ (1-z)^2) :
    B*(2*A+1/8) ≤ 4 := by
  rcases le_total z (1/8) with h|h
  · have h' : B ≤ 9/5 := by
      apply le_of_sq_le_sq _ (by norm_num)
      apply le_of_mul_le_mul_right _ (show 0 < 1+2*z by positivity)
      linarith
    nlinarith only [h',mul_le_mul_of_nonneg_left
      (show 2*A+1/8 ≤ (17:ℝ)/8 by linarith) hb]
  · have h' := price_two_linear (by linarith : 1/9 ≤ z) hp
    apply le_of_mul_le_mul_left _ hz
    nlinarith only [h',mul_le_mul_of_nonneg_left (show z*(2*A+1/8) ≤ 1/4 by
      nlinarith [mul_lt_mul_of_pos_left hu hz]) hb]

theorem price_zero_three (hz : 0 < z) (hu : z < 1) (hb : 0 ≤ B)
    (hp : B^2*(1+2*z) ≤ 48*z)
    {b : ℝ} (h : b ≤ 13/8) (h' : b ≤ 2*A+1/8)
    (ha : 8*z*A ≤ (1-z)^2) :
    B*b ≤ 4 := by
  rcases le_total z (1/6) with hu'|hl
  · have hB : B ≤ 49/20 := by
      apply le_of_sq_le_sq _ (by norm_num)
      apply le_of_mul_le_mul_right _ (show 0 < 1+2*z by positivity)
      linarith
    nlinarith only [hB,mul_le_mul_of_nonneg_left h hb]
  · have hB : B ≤ 16*z := by
      apply price_le_linear hz (hp.trans _)
      have h₁ : 3 ≤ 16*z*(1+2*z) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h₁ hz.le]
    apply le_of_mul_le_mul_left _ hz
    have hm : z*b ≤ 1/4 := by
      nlinarith [mul_le_mul_of_nonneg_left h' hz.le,mul_lt_mul_of_pos_left hu hz]
    nlinarith only [hB,mul_le_mul_of_nonneg_left hm hb]

end BlockCost

end
end HeatKernel.FirstFoot
