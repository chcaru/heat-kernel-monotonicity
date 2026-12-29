/-
The cut construction uses only one period in the subgroup, one
shortest vector outside, and a strict length inequality.
-/
import PolarHeat.ShortestOutside

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

structure Cutting (L H : Submodule ℤ V) (z ξ : V) : Prop extends Outside L H z where
  twice : (2 : ℝ) • ξ ∈ H
  orth : ⟪ξ,z⟫ = ‖ξ‖ ^ 2
  long : 2 * ‖ξ‖ ^ 2 < ‖z‖ ^ 2

def ratio (z ξ : V) := (‖z‖ ^ 2 - 2 * ‖ξ‖ ^ 2) / (2 * (‖z‖ ^ 2 - ‖ξ‖ ^ 2))

def cutPoint (z ξ : V) := (1 - ratio z ξ) • ξ + ratio z ξ • z

namespace Cutting

variable (h : Cutting L H z ξ)
include h

lemma range : 0 < ratio z ξ ∧ ratio z ξ ≤ 1/2 := by
  have hl := h.long
  have hp : 0 < ‖z‖ ^ 2 - ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  exact ⟨div_pos (sub_pos.mpr hl) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith [sq_nonneg ‖ξ‖])⟩

lemma left : 0 < 1 - ratio z ξ := by linarith [h.range.2]

lemma ratio_eq : (1 - ratio z ξ) * (‖z‖ ^ 2 - 2 * ‖ξ‖ ^ 2) = ratio z ξ * ‖z‖ ^ 2 := by
  have hp : 0 < ‖z‖ ^ 2 - ‖ξ‖ ^ 2 := by linarith [h.long,sq_nonneg ‖ξ‖]
  have he : ratio z ξ * (2 * (‖z‖ ^ 2 - ‖ξ‖ ^ 2)) = ‖z‖ ^ 2 - 2 * ‖ξ‖ ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  linarith

omit h in
lemma point_line (z ξ : V) : cutPoint z ξ = ξ + ratio z ξ • (z-ξ) := by
  unfold cutPoint
  module

omit h in
lemma back_line (z ξ : V) : cutPoint z ξ - z = -(1-ratio z ξ) • (z-ξ) := by
  unfold cutPoint
  module

lemma norm_diff : ‖z-ξ‖ ^ 2 = ‖z‖ ^ 2 - ‖ξ‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm ξ z, h.orth]; ring

lemma pos_diff : 0 < ‖z-ξ‖ ^ 2 := by
  rw [h.norm_diff]
  linarith [h.long, sq_nonneg ‖ξ‖]

lemma projected : ⟪cutPoint z ξ,z-ξ⟫ = ratio z ξ * ‖z-ξ‖ ^ 2 := by
  rw [point_line, inner_add_left, real_inner_smul_left, inner_sub_right ξ z ξ, h.orth,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_self, zero_add]

lemma outside_gap (hw : w ∈ L) (hn : w ∉ H) :
    ratio z ξ * ‖z-w‖ ^ 2 ≤ ‖w‖ ^ 2 - 2 * ⟪cutPoint z ξ,w⟫ := by
  rw [norm_sub_sq_real, cutPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hb := mul_le_mul_of_nonneg_left (h.outer_bound h.twice hw hn) h.left.le
  linarith [h.ratio_eq]

lemma inside_gap (hw : w ∈ H) :
    2 * ⟪cutPoint z ξ,w⟫ ≤ ‖w‖ ^ 2 := by
  rw [cutPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left (h.half_bound h.twice h.orth hw) h.left.le,
    mul_le_mul_of_nonneg_left (h.bound hw) h.range.1.le]

lemma minimizing : InCell L (cutPoint z ξ) := by
  apply cell_iff.mpr
  intro y hy
  by_cases hh : y ∈ H
  · exact h.inside_gap hh
  exact sub_nonneg.mp ((mul_nonneg h.range.1.le (sq_nonneg _)).trans (h.outside_gap hy hh))

end Cutting
end
end PolarHeat
