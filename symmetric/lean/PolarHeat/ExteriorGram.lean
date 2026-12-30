/-
Cauchy–Binet over the reals and invariance under orientation-preserving frame changes.
-/
import PolarHeat.MinorPartition

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {n : Type} [LinearOrder n] [Fintype n] {k : ℕ}

def wedge (A : Matrix n (Fin k) ℝ) (S : Index n k) : ℝ :=
  (A.submatrix (rows S) id).det

theorem wedge_mul (A : Matrix n (Fin k) ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (S : Index n k) : wedge (A * C) S = wedge A S * C.det :=
  det_mul _ C

theorem gram (A B : Matrix n (Fin k) ℝ) :
    (Aᵀ * B).det = ∑ S, wedge A S * wedge B S := by
  rw [columns, sum_injective]
  · refine sum_congr rfl fun S _ => ?_
    unfold wedge
    rw [det_apply' (B.submatrix _ _), Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have e : A.submatrix (rows S ∘ σ) id = (A.submatrix (rows S) id).submatrix σ id := rfl
    rw [e, det_permute]
    simp only [submatrix_apply, Function.comp_apply, id]
    ring
  intro f hn
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,he,hne⟩ := hn
  exact mul_eq_zero_of_left (det_zero_of_row_eq hne (by ext l; simp [he])) _

end
end PolarHeat.Grassmann
