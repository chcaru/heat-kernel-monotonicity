/-
The oscillation of the corrected scores bounds every marked winding, without a tail cutoff.
-/
import FirstFoot.SharpTilt

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {m : ℕ} {t y : ℝ} {k : ℤ}

theorem shift_le (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hk : k ≠ 0) :
    |shift m t y k| ≤ 6*t*|(k:ℝ)| := by
  have hb : |SlopeLimit.adjusted m t y k - SlopeLimit.adjusted m t y 1| ≤ 2*t :=
    abs_sub_le_iff.mpr ⟨SlopeLimit.coarse hm ht hy hu 1 k,SlopeLimit.coarse hm ht hy hu k 1⟩
  have hs := SlopeLimit.step_pos (Nat.succ_pos m) ht
  have he := SlopeLimit.step_eq (Nat.succ_pos m) t
  rw [Nat.cast_succ] at he
  have hs' : SlopeLimit.step (m+1) t ≤ 2*t := by
    nlinarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs.le]
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
  have ha : |(k:ℝ)-1| ≤ |(k:ℝ)|+1 := by simpa using abs_sub (k:ℝ) 1
  have hd : shift m t y k = SlopeLimit.adjusted m t y k - SlopeLimit.adjusted m t y 1 -
      SlopeLimit.step (m+1) t * (k-1:ℝ) := by
    rw [shift,SlopeLimit.adjusted,SlopeLimit.adjusted,Int.cast_one]
    ring
  rw [hd]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hs]
  have hq := mul_le_mul hs' ha (abs_nonneg _) (by positivity)
  linarith only [hb,hq,mul_le_mul_of_nonneg_left h1 ht.le]

def diff (m : ℕ) (t y : ℝ) (k : ℤ) :=
  mass m t y (1-pace y) k - mass m t y (1-2*pace y) k

theorem mass_pos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (k : ℤ) (v : ℝ) :
    0 < mass m t y v k :=
  mul_pos (exp_pos _) (Edge.coeff_pos hm ht hy hu k)

theorem diff_nonneg (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hk : 0 ≤ k) :
    0 ≤ diff m t y k := by
  have hp : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left (pace_pos hu).le (abs_nonneg (k:ℝ))
  rw [abs_of_nonneg hp] at h
  rw [diff,sub_nonneg,mass,mass]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [h]) ht.le)) (Edge.coeff_pos hm ht hy hu k).le

theorem diff_nonpos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hk : k ≤ 0) :
    diff m t y k ≤ 0 := by
  have hp : (k:ℝ) ≤ 0 := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left (pace_pos hu).le (abs_nonneg (k:ℝ))
  rw [abs_of_nonpos hp] at h
  rw [diff,sub_nonpos,mass,mass]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [h]) ht.le)) (Edge.coeff_pos hm ht hy hu k).le

end Sharp

end
end HeatKernel.FirstFoot
