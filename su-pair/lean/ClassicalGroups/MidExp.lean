/-
Uniform exponential approximation at the midpoint.
-/
import ClassicalGroups.PeakParameter

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}

namespace Fine
variable (W : Fine m T z C)
include W
theorem height_bound (hw : w ∈ Set.Icc (0:ℝ) 1) : |height m T w| ≤ 13*unit m := by
  have hp := W.u_pos
  have hi := Set.Icc_subset_Icc_right (b := 0) hw.2
  have hb (x : ℝ) (hx : x ∈ Set.Icc 0 w) : |gradient m T x/m| ≤ 13*unit m := by
    rw [scale,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (W.bound_v (hi hx)) hp.le
  have ht := control_change hw.1 (fun x hx => W.height_d (hi hx)) hb
  rw [W.zeroth,sub_zero] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) hw.2)

theorem exp_bound (hw : w ∈ Set.Icc (0:ℝ) 1) : exp (height m T w) ≤ 3 := by
  exact (exp_le_exp.mpr (show height m T w ≤ 1 by
    linarith [W.u_small,le_abs_self (height m T w),W.height_bound hw])).trans (by linarith [exp_one_lt_d9])

theorem exp_offset :
    |exp (height m T (1/2))-1| ≤ 26*unit m := by
  have h := W.height_bound half_in
  exact (abs_exp_sub_one_le (by linarith [W.u_small] :
    |height m T (1/2)| ≤ 1)).trans (by linarith)

theorem half_height :
    |height m T (1/2)+curvature z*unit m/8| ≤ (C+20)*unit m^2 := by
  have hv := W.U half_in
  have he : approx m z*(1/2)^2/(2*m) = (-curvature z+amplitude z*unit m)*unit m/8 := by
    rw [approx,unit]
    ring
  rw [he,scale,scale,abs_le] at hv
  have hp := W.u_pos
  obtain ⟨hl,hu⟩ := amp_bounds W.toScale
  rw [abs_le]
  constructor <;> linarith only [hv.1,hv.2,
    mul_le_mul_of_nonneg_right W.Cdt hp.le,
    mul_le_mul_of_nonneg_right hl (sq_nonneg (unit m)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (unit m)),
    mul_le_mul_of_nonneg_right W.cost (sq_nonneg (unit m)),sq_nonneg (unit m)]

theorem half_exp :
    |exp (height m T (1/2))-1+curvature z*unit m/8| ≤ (C+189)*unit m^2 := by
  have ht := W.height_bound half_in
  have h := abs_exp_sub_one_sub_id_le (by linarith [W.u_small] : |height m T (1/2)| ≤ 1)
  have hb := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hb
  have he := W.half_height
  rw [abs_le] at h he ⊢
  constructor <;> linarith only [h.1,h.2,he.1,he.2,hb]

end Fine
end
end HeatKernel.FirstFoot.Layer
