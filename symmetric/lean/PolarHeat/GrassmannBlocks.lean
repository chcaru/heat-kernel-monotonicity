/-
Skew off-diagonal blocks and the reflection in the first three coordinates.
-/
import PolarHeat.GrassmannMatrixTriple

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

def block (Z : Tangent s) : Full s := fromBlocks 0 (-Zᵀ) Z 0
def pole (s : ℕ) : Full s := fromBlocks 1 0 0 (-1)

theorem block_inj : Function.Injective (block (s := s)) := by
  intro X Y h
  simpa [block] using congrArg toBlocks₂₁ h

lemma block_single (p : Row s) (i : Fin 3) : block (single p i 1) = horizontal p i := by
  ext (a|a) (b|b) <;> simp [block,horizontal,turn,single_apply]

lemma block_add (X Y : Tangent s) : block (X+Y) = block X + block Y := by
  simp [block,fromBlocks_add,add_comm (-Xᵀ)]

lemma block_smul (c : ℝ) (X : Tangent s) : block (c • X) = c • block X := by
  simp [block,fromBlocks_smul]

lemma block_star (X : Tangent s) : star (block X) = -block X := by
  rw [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  simp [block,fromBlocks_transpose,fromBlocks_neg]

end ThreePlane
end
end PolarHeat
