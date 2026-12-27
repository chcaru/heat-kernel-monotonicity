/-
The mixed addition formula. It gives a fractional-linear relation
between any member of the periodized family and its endpoint at c = 1.
-/
import FirstFoot.CircleAddition

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def coeff (q d : ℝ) := (1-cosh d*q)/(cosh d-q)^2

def B (T q : ℝ) := ∑' m : ℤ, coeff q (m*(2*T))

variable {T p q : ℝ}

theorem Valid.flip (hq : Valid q) (hq' : q < 1) : Valid (-q) := by
  unfold Valid
  constructor <;> linarith only [hq.1,hq']

theorem coeff_bound (hq : Valid q) (hq' : q < 1) (d : ℝ) :
    |coeff q d| ≤ k (-q) d := by
  have hd : 0 < cosh d - q := sub_pos.mpr (hq'.trans_le (one_le_cosh d))
  rw [coeff, k, ← sub_eq_add_neg, abs_div, abs_of_pos (sq_pos_of_pos hd)]
  field_simp
  exact abs_le.mpr (by
    constructor <;> linarith only [
      mul_nonneg (sub_nonneg.mpr (one_le_cosh d)) (show 0 ≤ 1+q by linarith only [hq.1]),
      mul_nonneg (show 0 ≤ cosh d+1 by linarith only [one_le_cosh d]) (sub_nonneg.mpr hq.2)])

theorem B_sum (hq : Valid q) (hq' : q < 1) (ht : 0 < T) :
    HasSum (fun m : ℤ => coeff q (m*(2*T))) (B T q) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded ((hq.flip hq').series ht 0) ?_
  intro m
  rw [Real.norm_eq_abs, zero_add]
  exact coeff_bound hq hq' _

theorem B_zero (T : ℝ) : B T 0 = W T 0 0 := by
  simp [B, W, coeff, k]

theorem mixed_row (hq : Valid q) (hq' : q < 1) (ht : 0 < T) (x y : ℝ) (m : ℤ) :
    (cross T 1 q x m - cross T 1 q y m) + (cross T 1 q x (-m) - cross T 1 q y (-m)) =
    2*(coeff q (m*(2*T))*(K T q x-K T q y) - k (-q) (m*(2*T))*(K T 1 x-K T 1 y)) := by
  have h := cross_pair at_one hq ht x y m
  have hd : 0 < cosh (m*(2*T))-q := sub_pos.mpr (hq'.trans_le (one_le_cosh _))
  rw [show discr 1 q (cosh (m*(2*T))) = (cosh (m*(2*T))-q)^2 by unfold discr; ring] at h
  rw [coeff, k, ← sub_eq_add_neg]
  generalize cosh (m*(2*T)) = a at *
  field_simp
  linarith only [h]

/-- No analytic continuation is needed for the constant-product identity. -/
theorem mixed (hq : Valid q) (hq' : q < 1) (ht : 0 < T) (x y : ℝ) :
    (B T q-K T 1 x)*(K T q x+K T (-q) 0) =
    (B T q-K T 1 y)*(K T q y+K T (-q) 0) := by
  have h0 := (cross_sum at_one hq ht x).sub (cross_sum at_one hq ht y)
  have h1 := h0.add ((Equiv.neg ℤ).hasSum_iff.mpr h0)
  have h2 := (((B_sum hq hq' ht).mul_right (K T q x-K T q y)).sub
    (((hq.flip hq').sum ht 0).mul_right (K T 1 x-K T 1 y))).mul_left 2
  have he := h1.unique (h2.congr_fun (fun m => by
    rw [zero_add]
    exact mixed_row hq hq' ht x y m))
  linarith only [he]

theorem mixed_zero (ht : 0 < T) (x y : ℝ) :
    (W T 0 0-K T 1 x)*(K T 0 x+K T 0 0) =
    (W T 0 0-K T 1 y)*(K T 0 y+K T 0 0) := by
  simpa only [B_zero, neg_zero] using mixed at_zero (by norm_num) ht x y

end
end HeatKernel.FirstFoot.Circle
