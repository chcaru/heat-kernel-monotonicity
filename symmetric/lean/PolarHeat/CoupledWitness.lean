/-
All closest lifts at the cut, and the forced derivative identity.
In particular no reflection hypothesis on the function is needed.
-/
import PolarHeat.CoupledPoint
import PolarHeat.Ray

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

namespace Cutting

variable (h : Cutting L H z ξ)
include h

lemma near_twice : Nearest L (cutPoint z ξ) ((2 : ℝ) • ξ) := by
  rw [h.minimizing.nearest_iff (h.sub h.twice), cutPoint, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm ξ z, h.orth,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg two_pos.le]
  ring

lemma near_z : Nearest L (cutPoint z ξ) z := by
  rw [h.minimizing.nearest_iff h.mem, cutPoint, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, h.orth, real_inner_self_eq_norm_sq]
  linarith [h.ratio_eq]

lemma unique_outside (hw : Nearest L (cutPoint z ξ) w) (hn : w ∉ H) : w = z := by
  have he := (h.minimizing.nearest_iff hw.1).mp hw
  have hl := h.outside_gap hw.1 hn
  rw [he, sub_self] at hl
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [norm_nonneg (z-w), nonpos_of_mul_nonpos_right hl h.range.1]))).symm

lemma inside_orth (hw : Nearest L (cutPoint z ξ) w) (hh : w ∈ H) : ⟪z-ξ,w⟫ = 0 := by
  have he := (h.minimizing.nearest_iff hw.1).mp hw
  rw [cutPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left] at he
  have ha := h.half_bound h.twice h.orth hh
  have hb := h.bound hh
  have he1 : 2 * ⟪z,w⟫ = ‖w‖ ^ 2 := by
    apply hb.eq_or_lt.resolve_right
    intro e
    linarith [mul_lt_mul_of_pos_left e h.range.1, mul_le_mul_of_nonneg_left ha h.left.le]
  have he2 : 2 * ⟪ξ,w⟫ = ‖w‖ ^ 2 := by
    apply ha.eq_or_lt.resolve_right
    intro e
    linarith [mul_lt_mul_of_pos_left e h.left, mul_le_mul_of_nonneg_left hb h.range.1.le]
  rw [inner_sub_left]
  linarith

lemma equal_slope (hw : Nearest L (cutPoint z ξ) w) (hh : w ∈ H) :
    ⟪cutPoint z ξ - w,z-ξ⟫ = ratio z ξ * ‖z-ξ‖ ^ 2 := by
  rw [inner_sub_left, real_inner_comm (z-ξ) w, h.inside_orth hw hh, sub_zero, h.projected]

lemma forced {f : V → ℝ} {F : StrongDual ℝ V} (hm : Radial L f) (hp : Periodic L f)
    (hd : HasFDerivAt f F (cutPoint z ξ)) : F (z-ξ) = 0 := by
  have h0 := hm.normal hp hd h.minimizing
  have h1 := hm.normal hp hd h.near_twice
  have h2 := hm.normal hp hd h.near_z
  rw [back_line, map_smul, smul_eq_mul, neg_mul] at h2
  rw [sub_zero, point_line, map_add, map_smul, smul_eq_mul] at h0
  rw [point_line, map_sub, map_add, map_smul, smul_eq_mul, map_smul, smul_eq_mul] at h1
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith :
    ratio z ξ * F (z-ξ) ≤ 0) h.range.1)
    (nonneg_of_mul_nonneg_right (neg_nonpos.mp h2) h.left)

end Cutting
end
end PolarHeat
