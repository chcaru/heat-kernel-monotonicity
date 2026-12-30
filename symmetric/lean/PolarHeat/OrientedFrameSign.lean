/-
The orientation sign is the determinant of the first principal block.
-/
import PolarHeat.GrassmannOrthonormalFrame
import PolarHeat.OrientedFrameChange

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {A B : Op (Space s)}

def sign (A : Op (Space s)) := ((first s)ᵀ * frame A).det

lemma sign_one (s : ℕ) : sign (1 : Op (Space s)) = 1 := by
  rw [sign,frame_one,show (first s)ᵀ * first s = 1 from first_stiefel _,det_one]

lemma sign_continuous (s : ℕ) : Continuous (sign (s := s)) :=
  (continuous_const.matrix_mul ((mat_continuous s).matrix_mul continuous_const)).matrix_det

lemma sign_relative (A B : Op (Space s)) : sign (star A * B) = ((frame A)ᵀ * frame B).det := by
  rw [sign,frame,mat_mul,mat_star,frame,frame,transpose_mul]
  simp only [Matrix.mul_assoc]

lemma sign_unit (ha : A ∈ unitary (Op (Space s)))
    (he : frame A * (frame A)ᵀ = first s * (first s)ᵀ) : sign A = 1 ∨ sign A = -1 := by
  have h := congrArg Matrix.det ((first_stiefel s).transition (frame_stiefel ha) he.symm)
  rw [Matrix.det_mul,det_transpose,det_one,← sq] at h
  exact sq_eq_one_iff.mp h

end ThreePlane
end
end PolarHeat
