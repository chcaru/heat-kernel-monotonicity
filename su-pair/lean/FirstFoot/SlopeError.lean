/-
Estimating an individual corrected score from the full determinant without summing absolute moments.
-/
import FirstFoot.SlopeBalance

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y : ℝ}

theorem coarse (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (i j : ℤ) :
    adjusted m t y j - adjusted m t y i ≤ 2*t := by
  have hs := step_pos (Nat.succ_pos m) ht
  have he := step_eq (Nat.succ_pos m) t
  rw [Nat.cast_succ] at he
  exact (oscillation hm ht hy hu i j).trans
    ((mul_le_of_le_one_right (by positivity) (factor_lt (Nat.succ_pos m) ht).le).trans
      (by linarith only [hs,he]))

theorem score_error (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (i : ℤ) :
    |adjusted m t y i - bulk m y t| ≤ 3*t := by
  have hp := total_pos hm ht hy hu
  have hs := (total_sum m ht y).mul_left (3*t)
  have ha := (total_sum m ht y).mul_left (adjusted m t y i)
  have hb := average hm ht hy hu
  apply abs_sub_le_iff.mpr
  constructor
  · have hc := hs.add ((balance_sum m ht y (Or.inl (rfl : 2*t = 2*t))).div_const (m+1:ℝ))
    rw [zero_div,add_zero] at hc
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul]
    refine hasSum_le ?_ (ha.sub hb) hc
    intro j
    have he := coarse hm ht hy hu j i
    rw [show adjusted m t y j = level m t y j + step (m+1) t*(j+y) from rfl] at he
    have hg : adjusted m t y i - level m t y j ≤
        3*t + (exp ((j+y)*(2*t)-(m+1)*t)-1)/(m+1) := by
      linarith only [he,tilt_le m t (j+y)]
    rw [balance,mul_div_right_comm,← add_mul,← sub_mul]
    exact mul_le_mul_of_nonneg_right hg (Edge.coeff_pos hm ht hy hu j).le
  have hc := hs.add ((balance_sum m ht y (Or.inr (rfl : -(2*t) = -(2*t)))).div_const (m+1:ℝ))
  rw [zero_div,add_zero] at hc
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul]
  refine hasSum_le ?_ (hb.sub ha) hc
  intro j
  have he := coarse hm ht hy hu i j
  rw [show adjusted m t y j = level m t y j + step (m+1) t*(j+y) from rfl] at he
  have hg : level m t y j - adjusted m t y i ≤
      3*t + (exp ((j+y)*(-(2*t))-(m+1)*t)-1)/(m+1) := by
    linarith only [he,tilt_ge m t (j+y)]
  rw [balance,mul_div_right_comm,← add_mul,← sub_mul]
  exact mul_le_mul_of_nonneg_right hg (Edge.coeff_pos hm ht hy hu j).le

end SlopeLimit

end
end HeatKernel.FirstFoot
