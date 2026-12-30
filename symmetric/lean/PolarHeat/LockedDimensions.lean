/-
A locked pair has equal ambient dimensions and equal spherical radii.
-/
import PolarHeat.IsolatedSphere
import PolarHeat.SummandDistance

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

open Deck Real
variable {j : M.Root F}

theorem radius_axis (i : M.Root F) :
    ‖axis (M.roots h) i‖ = ‖M.weight h i‖⁻¹ * π := by
  have hn : (M.roots h i).a ≠ 0 := by
    intro e
    exact M.weight_ne h i (by rw [← M.normalization,e,smul_zero])
  have hp := norm_pos_iff.mpr hn
  rw [axis,norm_smul,Real.norm_of_nonneg (by positivity),← M.normalization,
    norm_smul,Real.norm_of_nonneg pi_pos.le]
  field_simp

variable (hk : Lock (M.roots h) (M.periods h) i j)
include hk

theorem radius_locked : ‖M.weight h i‖ = ‖M.weight h j‖ := by
  rw [← M.normalization,← M.normalization h j,norm_smul,norm_smul,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk.length]

theorem rank_locked : finrank ℝ (M.tangentBlock h i) = finrank ℝ (M.tangentBlock h j) := by
  have he : (finrank ℝ (M.joint i.val) : ℝ) = finrank ℝ (M.joint j.val) := hk.multiplicity
  rw [M.solo_dimension h hk.left,M.solo_dimension h hk.right]
  exact congrArg (1 + ·) (Nat.cast_injective (R := ℝ) he)

end SymmetricPair
end
end PolarHeat
