/-
Ambient orthogonal operators in the standard Euclidean basis.
-/
import PolarHeat.GrassmannOrigin
import PolarHeat.GrassmannLinearBlocks

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

def mat (A : Op (Space s)) : Full s := (oper (Index s)).symm A

lemma mat_inj : Function.Injective (mat (s := s)) := (oper (Index s)).symm.injective

lemma mat_oper (A : Full s) : mat (oper (Index s) A) = A :=
  (oper (Index s)).symm_apply_apply _

lemma mat_mul (A B : Op (Space s)) : mat (A*B) = mat A * mat B :=
  map_mul (oper (Index s)).symm _ _

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 500000 in
lemma mat_star (A : Op (Space s)) : mat (star A) = (mat A)ᵀ := by
  rw [mat,map_star,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  rfl

lemma mat_one (s : ℕ) : mat (1 : Op (Space s)) = 1 := map_one (oper (Index s)).symm

lemma mat_orthogonal {A : Op (Space s)} (h : A ∈ unitary (Op (Space s))) :
    (mat A)ᵀ * mat A = 1 ∧ mat A * (mat A)ᵀ = 1 := by
  rw [← mat_star,← mat_mul,← mat_mul,h.1,h.2,mat_one];exact ⟨rfl,rfl⟩

lemma mat_continuous (s : ℕ) : Continuous (mat (s := s)) :=
  (oper (Index s)).symm.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

end ThreePlane
end
end PolarHeat
