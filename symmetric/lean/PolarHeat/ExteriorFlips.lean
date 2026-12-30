/-
Project onto the copies of one coordinate in exterior degree three.
-/
import PolarHeat.RotationGenerators

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {M : Submodule ℝ (J → ℝ)} {v : J → ℝ} {D : G} {S T : J}

def Stable (M : Submodule ℝ (J → ℝ)) : Prop :=
  ∀ D ∈ specialOrthogonalGroup Nine ℝ, ∀ v ∈ M, exterior 3 D *ᵥ v ∈ M

theorem Stable.orthogonal (h : Stable M) (hd : D ∈ orthogonalGroup Nine ℝ) (hv : v ∈ M) :
    exterior 3 D *ᵥ v ∈ M := by
  rcases orient hd with e|e
  · exact h D e v hv
  have hn : exterior 3 (-D) = -exterior 3 D := by
    ext S T
    change (-(D.submatrix (rows S) (rows T))).det = -(D.submatrix (rows S) (rows T)).det
    rw [det_neg]; norm_num
  have := h _ e _ hv
  rwa [hn, Matrix.neg_mulVec,Submodule.neg_mem_iff] at this

theorem sign_action (i : Nine) (v : J → ℝ) (S : J) :
    (exterior 3 (reflect i) *ᵥ v) S = if i ∈ S.val then -v S else v S := by
  rw [reflect, exterior_diagonal,mulVec,dotProduct,sum_eq_single S]
  · rw [diagonal_apply_eq]
    have him : Set.InjOn (rows S) ↑(univ : Finset (Fin 3)) := (rows S).injective.injOn
    rw [← prod_image (f := fun j => if i = j then (-1:ℝ) else 1) him, rows_image]
    simp [prod_ite_eq,ite_mul]
  · intro T _ ha
    simp [ha.symm]
  · simp

end
end PolarHeat.Grassmann
