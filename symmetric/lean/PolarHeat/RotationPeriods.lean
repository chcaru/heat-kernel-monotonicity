/-
The full period lattice and the reciprocal coordinates of the rotation group.
-/
import PolarHeat.RotationChart
import PolarHeat.ScalarBlocks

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

def dualStep (n : ℕ) (i : Fin (n+1)) : W n := rescale (turnLength^2) (steps n i)

lemma angle_eq (x : W n) (i) : 2 * Real.pi * ⟪dualStep n i,x⟫ = angle x i := by
  rw [dualStep,← ClassicalType.entry,steps_entry,turnLength,angle]
  field_simp

lemma angle_whole (x : W n) (i) : Real.cos (angle x i) = 1 ↔
    ∃ b : ℤ, ClassicalType.entry (turnLength^2) (steps n) x i = b := by
  rw [Real.cos_eq_one_iff,← angle_eq]
  apply exists_congr
  intro b
  rw [mul_comm (b : ℝ),mul_right_inj' (by positivity : 2 * Real.pi ≠ 0),eq_comm]
  rfl

lemma periods (k : ℕ) (x : W n) : exp (toral n k x).val = 1 ↔ x ∈ cube (steps n) := by
  rw [block_unit]
  simp only [angle_whole]
  exact ⟨(steps_chart n).cube_of,fun h i => (steps_chart n).cube_entry h i⟩

end
end PolarHeat.RotationGroup
