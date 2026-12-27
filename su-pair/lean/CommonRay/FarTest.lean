/-
Test the exact large-time moment by a fixed pair of nonidentity
points. Its heat difference dominates the first spectral rate all
the way down to time one.
-/
import CommonRay.Mixture
import CommonRay.Arc

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MetricHeat

theorem far_test (hn : 4 ≤ n) :
    ∃ x y : SU n, x ≠ 1 ∧ y ≠ 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ t, 1 ≤ t → fast n t ≤ C * (density t y - density t x) := by
  have hp : 0 < n := by omega
  obtain ⟨B,h⟩ := coordinates_exist hp
  obtain ⟨X,hX,_,_,_,hc,b,hb,c,hc',hr⟩ := common hn zero_lt_one h
  obtain ⟨h0,_,hd,hm⟩ := hr 1
  let γ := arc (1:SU n) X hX
  let R := √(cost X)
  have hne (r : ℝ) (h₁ : 0 < r) (h₂ : r ≤ R) : γ r ≠ 1 := by
    have he := hd 0 r le_rfl h₁.le h₂
    rw [h0,sub_zero] at he
    change h.space.dist 1 (γ r) = r at he
    have hz : h.space.dist (1:SU n) 1 = 0 := by
      letI := h.space.toPseudoMetricSpace
      exact dist_self _
    intro hh
    rw [hh,hz] at he
    exact h₁.ne he
  have hR : 0 < R-b := sub_pos.mpr hb.2
  have hu : 0 < c * (R-b) := mul_pos hc' hR
  refine ⟨γ b,γ R,hne b hb.1 hb.2.le,hne R (sqrt_pos_of_pos hc) le_rfl,_,
    inv_pos.mpr hu,fun t ht => ?_⟩
  let F := fun r => heat t 1 (γ r)
  have hh (r) (hx : r ∈ Set.Icc b R) : c * fast n t < deriv F r := by
    refine lt_of_le_of_lt ?_ ((hm t ht).1 _ hx)
    have hf := gap_pos (show 2 ≤ n by omega)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc'.le
  have hf (r) (hx : r ∈ Set.Icc b R) : DifferentiableAt ℝ F r :=
    differentiableAt_of_deriv_ne_zero ((mul_pos hc' (exp_pos _)).trans (hh r hx)).ne'
  obtain ⟨r,hx,hd'⟩ := exists_deriv_eq_slope F hb.2
    (fun r hx => (hf _ hx).continuousAt.continuousWithinAt)
    (fun r hx => (hf _ (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt)
  have hl := hh r (Set.Ioo_subset_Icc_self hx)
  rw [hd',lt_div_iff₀ hR] at hl
  rw [le_inv_mul_iff₀ hu,mul_right_comm]
  simpa only [F,heat,inv_one,one_mul] using hl.le

end
end HeatKernel.FirstFoot.CommonRay
