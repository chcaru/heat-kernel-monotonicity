/-
Orthogonality, strict location and two-sided variation within the subgroup cell.
-/
import PolarHeat.CoupledPoint

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {z ξ : V}

namespace Cutting
variable (h : Cutting L H z ξ)
include h

theorem strict_ratio (hn : ξ ≠ 0) : ratio z ξ ∈ Set.Ioo (0:ℝ) (1/2) := by
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  exact ⟨h.range.1,(div_lt_iff₀ (by linarith [h.long] :
    0 < 2 * (‖z‖^2-‖ξ‖^2))).mpr (by linarith)⟩

theorem transverse : ⟪ξ,z-ξ⟫ = 0 := by
  rw [inner_sub_right,h.orth,real_inner_self_eq_norm_sq,sub_self]

theorem transverse_cell : InCell H (z-ξ) := by
  refine cell_iff.mpr fun w hw => ?_
  have hr := (h.reflected h.twice h.orth).bound (H.neg_mem hw)
  rw [inner_neg_right,inner_sub_left,real_inner_smul_left,norm_neg] at hr
  rw [inner_sub_left]
  linarith [h.bound hw]

theorem line_cell {s : ℝ} (hs : -ratio z ξ ≤ s) (hs' : s ≤ 1 - ratio z ξ) :
    InCell H (cutPoint z ξ + s • (z-ξ)) := by
  refine cell_iff.mpr fun w hw => ?_
  rw [point_line,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,inner_sub_left]
  have h₁ := mul_le_mul_of_nonneg_left (h.half_bound h.twice h.orth hw)
    (show 0 ≤ 1 - ratio z ξ - s by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (h.bound hw) (show 0 ≤ ratio z ξ + s by linarith)
  linarith

end Cutting
end
end PolarHeat
