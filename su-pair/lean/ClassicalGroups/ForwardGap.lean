/-
Eliminate the unknown forward gap before bounding the weighted covariance.
-/
import ClassicalGroups.TwoSlopes

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {a A c y : ℝ}

def fan (A x : ℝ) := (1-x)*(1+(A-1)*x)

theorem upper_end (hn : 0 < n) (ht : 0 < t) (ha : rate n t ≤ A) :
    opposite n t * ratio n t ^ 2 ≤ fan A (gap n t) := by
  have hh := (secant_up hn ht).trans (mul_le_mul_of_nonneg_right ha (gap_range hn ht).1.le)
  rw [fan,show 1-gap n t=ratio n t by rw [gap];ring,sq,← mul_assoc,mul_comm (opposite n t),
    mul_comm (ratio n t * _)]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos n ht).le
  unfold gap at *
  linarith

theorem roll (hn : 0 < n) (ht : 0 < t) (ha : rate n t ≤ A) (hy : y ≤ gap (n-1) t) :
    fraction n t ≤ fan A (gap n t)*(1-y)*ratio (n+1) t := by
  have hv : 0 ≤ opposite n t := by
    linarith only [opposite_ge hn ht,(fraction_lt hn ht).1]
  have hf := mul_nonneg hv (sq_nonneg (ratio n t))
  rw [ratio_identity hn ht]
  unfold gap at hy
  exact mul_le_mul_of_nonneg_right (mul_le_mul (upper_end hn ht ha) (by linarith)
    (ratio_pos _ ht).le (hf.trans (upper_end hn ht ha))) (ratio_pos _ ht).le

theorem forward_gap (hn : 2 ≤ n) (ht : 0 < t) (ha : rate n t ≤ A) (hy : y ≤ gap (n-1) t)
    (hc : share n*rate (n+1) t ≤ c) :
    fraction n t*credit n t ≤ c*(fan A (gap n t)*(1-y)-fraction n t) := by
  have hp : 0 < n := by omega
  have h := roll hp ht ha hy
  let f := fan A (gap n t)*(1-y)
  have hf : 0 < f := pos_of_mul_pos_left ((fraction_pos hp ht).trans_le h) (ratio_pos _ ht).le
  have hh : fraction n t ≤ f :=
    h.trans (mul_le_of_le_one_right hf.le (ratio_lt (by omega) ht).le)
  have hl : fraction n t * (opposite (n+1) t - 1) ≤
      rate (n+1) t * (f - fraction n t) := by
    have he : 0 ≤ opposite (n+1) t - 1 := by
      linarith [opposite_ge (Nat.succ_pos n) ht,(fraction_lt (Nat.succ_pos n) ht).1]
    have hz := secant_up (Nat.succ_pos n) ht
    rw [gap] at hz
    change fraction n t ≤ f*ratio (n+1) t at h
    linarith only [mul_le_mul_of_nonneg_right h he,mul_le_mul_of_nonneg_left hz hf.le,
      mul_le_mul_of_nonneg_right h (rate_pos (Nat.succ_pos n) ht).le]
  rw [credit,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hl (share_nonneg hn)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hh))
end
end HeatKernel.FirstFoot.Ensemble
