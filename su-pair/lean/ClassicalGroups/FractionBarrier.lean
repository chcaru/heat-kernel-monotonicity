/-
Center and left-neighbor estimates from three strict gap comparisons.
-/
import ClassicalGroups.SevenGaps

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def Caps (U x y r : ℝ) : Prop :=
  (U*(1-2*x) ≤ r ∧ (1-y)^2*(r+U*x)*(1-x) ≤ r) ∨
   (0 < U ∧ (1-y)^2*(U+r)^2 ≤ 4*U*r)

theorem Caps.le {U x y r v : ℝ} (h : Caps U x y r) (hu : 0 ≤ U) (hv : x ≤ v) :
    (1-y)^2*(r+U*v)*(1-v) ≤ r := by
  rcases h with ⟨h,hx⟩|⟨h,hx⟩
  · apply le_trans _ hx
    rw [mul_assoc,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h),
      mul_nonneg hu (sq_nonneg (v-x))]
  apply le_of_mul_le_mul_left _ (show 0 < 4*U by positivity)
  linarith only [hx,mul_nonneg (sq_nonneg (1-y)) (sq_nonneg (U-r-2*U*v))]

theorem Bounds.center {A q U D x y r : ℝ} (hn : 0 < n) (ht : 0 < t)
    (H : Bounds n t A q U D) (hx : x ≤ gap n t) (hy : y ≤ gap (n-1) t)
    (hz : y ≤ gap (n+1) t) (h0 : 0 ≤ y) (hr : Caps U x y r) (hp : 0 ≤ r) :
    fraction n t ≤ r := by
  have he : factor n t ≤ ratio n t*(1-y)^2 := by
    have hd := ratio_pos (n-1) ht
    rw [factor,mul_assoc,sq]
    unfold gap at hy hz
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith)
      (ratio_pos _ ht).le (by linarith)) (ratio_pos _ ht).le
  have ht' : factor n t < 1 := by
    apply he.trans_lt
    apply lt_of_le_of_lt _ (ratio_lt hn ht)
    refine mul_le_of_le_one_right (ratio_pos n ht).le (pow_le_one₀ ?_ ?_)
    · unfold gap at hy;linarith [ratio_pos (n-1) ht]
    linarith
  have hh : factor n t*(r+U*gap n t) ≤ r := by
    have := (gap_range hn ht).1
    have := H.positive
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    convert hr.le H.positive hx using 1 <;> try rfl
    unfold gap;ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
  linarith only [hh,Bounds.joint hn ht H]

theorem Bounds.neighbor {A q U D y v a : ℝ} (hn : 0 < n) (ht : 0 < t)
    (H : Bounds n t A q U D) (hy : y ≤ gap n t) (h0 : 0 ≤ y) (ha : a ≤ rate n t)
    (hv : 0 ≤ v) (h : v = 0 ∨ (1-y)*v ≤ a*y-D) :
    1+v ≤ Ensemble.opposite n t := by
  rcases h with rfl|h
  · linarith [(fraction_lt hn ht).1,opposite_ge hn ht]
  apply le_of_mul_le_mul_left _ (ratio_pos n ht)
  have hh := Bounds.opposite hn ht H
  have he := mul_le_mul ha hy h0 (rate_pos hn ht).le
  unfold gap at *
  linarith only [he,hh,h,mul_le_mul_of_nonneg_right hy hv]
end
end HeatKernel.FirstFoot.Ensemble
