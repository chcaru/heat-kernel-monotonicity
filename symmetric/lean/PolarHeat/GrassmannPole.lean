/-
Orthogonality, parity and trace of the reflection.
-/
import PolarHeat.GrassmannBlocks

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

lemma pole_star (s : ℕ) : star (pole s) = pole s := by
  rw [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  simp [pole,fromBlocks_transpose]

lemma pole_square (s : ℕ) : pole s * pole s = 1 := by
  simp [pole,fromBlocks_multiply,fromBlocks_one]

lemma pole_odd (X : Tangent s) : pole s * block X = -(block X * pole s) := by
  simp [pole,block,fromBlocks_multiply,fromBlocks_neg]

lemma pole_trace (s : ℕ) : (pole s).trace = -(s:ℝ) := by
  simp [Matrix.trace,Fintype.sum_sum_type,pole,diag_apply,Row]

lemma pole_orthogonal (s : ℕ) : oper (Index s) (pole s) ∈ unitary (Op (Space s)) := by
  have h : star (oper (Index s) (pole s)) = oper (Index s) (pole s) := by
    rw [← map_star,pole_star]
  constructor <;> rw [h,← map_mul,pole_square,map_one]

end ThreePlane
end
end PolarHeat
