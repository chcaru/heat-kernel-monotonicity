/-
The two short-root directions in each active block of the odd group.
-/
import PolarHeat.BladeAction
import PolarHeat.RotationPeriods
import PolarHeat.RotationModes

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

def outerBlade (i : Fin (n+1)) (d : Fin k) (b : Bool) : Alg (Row n k) :=
  blade (.inl (i,b)) (.inr d)

lemma outer_frame (i : Fin (n+1)) (d : Fin k) : Frame (outerBlade i d) := by
  constructor
  · intro b
    rw [outerBlade,blade_sq (by simp)]
    norm_num
  intro a b e
  rw [outerBlade,outerBlade,blade_pair]
  simp [Ne.symm e]

lemma outer_mode (i : Fin (n+1)) (d : Fin k) (b) :
    Mode (toral n k) (dualStep n i) (outerBlade i d b) := by
  have h : ∀ x : W n, ⁅(toral n k x).val,(outerBlade i d true).val⁆ =
      (2 * Real.pi * ⟪dualStep n i,x⟫) • (outerBlade i d false).val := by
    intro x
    rw [outerBlade,act_blade,(block_columns x i _).2,fixed_column,map_smul,
      alt_unit,map_zero,sub_zero,angle_eq]
    rfl
  have g : ∀ x : W n, ⁅(toral n k x).val,(outerBlade i d false).val⁆ =
      - ((2 * Real.pi * ⟪dualStep n i,x⟫) • (outerBlade i d true).val) := by
    intro x
    rw [outerBlade,act_blade,(block_columns x i _).1,fixed_column,map_neg,map_smul,
      alt_unit,map_zero,sub_zero,angle_eq]
    rfl
  cases b
  · exact (plane_modes h g).2
  exact (plane_modes h g).1

end
end PolarHeat.RotationGroup
