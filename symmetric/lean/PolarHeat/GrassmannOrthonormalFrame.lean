/-
The first three columns are orthonormal, and determine the transported reflection.
-/
import PolarHeat.GrassmannAmbientMatrix

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {A B : Op (Space s)}

def frame (A : Op (Space s)) := mat A * first s

lemma frame_one (s : ℕ) : frame (1 : Op (Space s)) = first s := by
  rw [frame,mat_one,Matrix.one_mul]

lemma frame_stiefel (h : A ∈ unitary (Op (Space s))) : Stiefel (frame A) := by
  rw [Stiefel,frame,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (mat A)ᵀ,
    (mat_orthogonal h).1,Matrix.one_mul]
  exact first_stiefel _

lemma conjugated_pole (h : A ∈ unitary (Op (Space s))) :
    mat A * pole s * (mat A)ᵀ = (2:ℝ) • (frame A * (frame A)ᵀ) - 1 := by
  rw [reflection_formula,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,(mat_orthogonal h).2,frame,transpose_mul]
  simp only [Matrix.mul_assoc]

end ThreePlane
end
end PolarHeat
