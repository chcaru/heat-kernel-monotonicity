/-
One-sided trace comparisons determine the signs at the saddle and the central minima.
-/
import ClassicalGroups.TriangleMinima

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

theorem left_corner {d R c : ℝ} {f w : ℝ → ℝ} (hd : HasDerivAt f d R) (h0 : f R = 0)
    (hR : 0 < R) (hc : 0 < c)
    (h : ∀ x ∈ Set.Icc 0 R, c*w x ≤ -f x ∧ min x (R-x) ≤ π * w x) :
    0 < d := by
  apply lt_of_lt_of_le (by positivity : 0 < c/π)
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show R/2 < R by linarith))] with u hu hv
  change u < R at hu
  change R/2 < u at hv
  obtain ⟨h1,h2⟩ := h u ⟨by linarith,hu.le⟩
  rw [min_eq_right (by linarith)] at h2
  rw [slope_def_field,h0,sub_zero,le_div_iff_of_neg (by linarith)]
  rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
  linarith [mul_le_mul_of_nonneg_left h2 hc.le,mul_le_mul_of_nonneg_left h1 pi_pos.le]

theorem right_corner {d R c : ℝ} {f w : ℝ → ℝ} (hd : HasDerivAt f d 0) (h0 : f 0 = 0)
    (hR : 0 < R) (hc : 0 < c)
    (h : ∀ x ∈ Set.Icc 0 R, c*w x ≤ -f x ∧ min x (R-x) ≤ π * w x) :
    d < 0 := by
  apply lt_of_le_of_lt _ (show -(c/π) < 0 by exact neg_neg_of_pos (by positivity))
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < R/2 by linarith))] with u hu hv
  change 0 < u at hu
  change u < R/2 at hv
  obtain ⟨h1,h2⟩ := h u ⟨hu.le,by linarith⟩
  rw [min_eq_left (by linarith)] at h2
  rw [slope_def_field,h0,sub_zero,sub_zero,div_le_iff₀ hu,← neg_div,div_mul_eq_mul_div,
    le_div_iff₀ pi_pos]
  linarith [mul_le_mul_of_nonneg_left h2 hc.le,mul_le_mul_of_nonneg_left h1 pi_pos.le]

theorem middle_x (ht : 0 < t) : 0 < dx (dx heat) t π 0 := by
  obtain ⟨c,hc,h⟩ := strict_closed ht
  apply left_corner (w := fun u => g u 0) (hxd ht π 0) (dx_pi ht 0) pi_pos hc
  intro u hu
  have h0 : cell true u 0 := ⟨le_rfl,by simpa using hu.1,hu.2,by simp⟩
  exact ⟨(h u 0 h0).1,near_g h0⟩

theorem vertical (ht : 0 < t) :
    dy (dy heat) t π 0 < 0 ∧ 0 < dy (dy heat) t π (π/3) := by
  obtain ⟨c,hc,h⟩ := strict_closed ht
  have h1 (u : ℝ) (hu : u ∈ Set.Icc 0 (π/3)) :
      c*k π u ≤ -dy heat t π u ∧ min u (π/3-u) ≤ π*k π u := by
    have h0 : cell true π u := ⟨hu.1,by linarith [hu.2],le_rfl,by simp⟩
    exact ⟨(h π u h0).2,near_k h0⟩
  exact ⟨right_corner (hyd ht π 0) (dy_zero ht π) (by positivity : 0 < π/3) hc h1,
    left_corner (hyd ht π (π/3)) (far ht) (by positivity) hc h1⟩
end
end HeatKernel.FirstFoot.Triangle
