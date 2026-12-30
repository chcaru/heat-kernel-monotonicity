/-
Ordered orthonormal three-frames, their projection and the standard frame.
-/
import PolarHeat.GrassmannPole

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

def Stiefel (A : Frame s) : Prop := Aᵀ * A = 1
def Same (A B : Frame s) : Prop := A*Aᵀ = B*Bᵀ ∧ (Aᵀ * B).det = 1
def first (s : ℕ) : Frame s := Matrix.of fun k i => if k = .inl i then 1 else 0

lemma first_stiefel (s : ℕ) : Stiefel (first s) := by
  unfold Stiefel
  ext i j
  simp [Matrix.mul_apply,first,Matrix.one_apply,eq_comm (a := i) (b := j)]

lemma reflection_formula (s : ℕ) :
    pole s = (2:ℝ) • (first s * (first s)ᵀ) - 1 := by
  ext (i|i) (j|j) <;>
    simp [pole,Matrix.mul_apply,first,Matrix.one_apply]
  split <;> norm_num

lemma first_column (A : Full s) (i : Index s) (j : Fin 3) :
    (A * first s) i j = A i (.inl j) := by
  simp [Matrix.mul_apply,first]

end ThreePlane
end
end PolarHeat
