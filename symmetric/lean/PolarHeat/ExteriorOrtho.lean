/-
Diagonal minors and preservation of the exterior inner product.
-/
import PolarHeat.ExteriorAction

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {n : Type} [LinearOrder n] [Fintype n] {k : ℕ}

theorem exterior_diagonal (a : n → ℝ) :
    exterior k (diagonal a) = diagonal (fun S => ∏ i : Fin k, a (rows S i)) := by
  ext S T
  rw [diagonal_apply]
  change ((diagonal a).submatrix (rows S) (rows T)).det = _
  split_ifs with e
  · subst T
    have h : (diagonal a).submatrix (rows S) (rows S) = diagonal (a ∘ rows S) := by
      ext i j
      simp [diagonal_apply, (rows S).injective.eq_iff]
    rw [h,det_diagonal]; rfl
  · have hx : ¬ S.val ⊆ T.val :=
      fun h => e (Subtype.ext (eq_of_subset_of_card_le h (by simp [size])))
    obtain ⟨i,hi,hn⟩ := not_subset.mp hx
    rw [← rows_image S] at hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    refine det_eq_zero_of_row_eq_zero j fun l => ?_
    have ne : rows S j ≠ rows T l := fun h => hn (h.symm ▸ T.val.orderEmbOfFin_mem (size T) l)
    simp [ne]

theorem exterior_one : exterior k (1 : Matrix n n ℝ) = 1 := by
  simpa using (exterior_diagonal (k := k) (fun _ : n => (1:ℝ)))

theorem exterior_orthogonal {D : Matrix n n ℝ} (h : D ∈ orthogonalGroup n ℝ) :
    exterior k D ∈ orthogonalGroup (Index n k) ℝ := by
  rw [mem_orthogonalGroup_iff, exterior_transpose, ← exterior_mul,
    (mem_orthogonalGroup_iff _ _).mp h, exterior_one]

end
end PolarHeat.Grassmann
