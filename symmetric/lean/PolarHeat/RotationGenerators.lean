/-
Odd ambient dimension allows any orthogonal action up to sign. Record permutations and coordinate reflections.
-/
import PolarHeat.ExteriorOrtho
import Mathlib.Logic.Equiv.Fintype

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

abbrev Nine := Fin 9
abbrev G := Matrix Nine Nine ℝ
abbrev J := Index Nine 3

theorem orient {D : G} (h : D ∈ orthogonalGroup Nine ℝ) :
    D ∈ specialOrthogonalGroup Nine ℝ ∨ -D ∈ specialOrthogonalGroup Nine ℝ := by
  have he := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).mp h)
  rw [det_mul,det_transpose,det_one] at he
  rw [mem_specialOrthogonalGroup_iff,mem_specialOrthogonalGroup_iff]
  rcases (mul_self_eq_one_iff.mp he) with h'|h'
  · exact .inl ⟨h,h'⟩
  right
  exact ⟨(mem_orthogonalGroup_iff _ _).mpr (by
    rw [transpose_neg,neg_mul_neg]; exact (mem_orthogonalGroup_iff _ _).mp h),
    by rw [det_neg,h']; norm_num [Nine]⟩

def reflect (i : Nine) : G := diagonal (fun j => if i = j then -1 else 1)

theorem reflection (i : Nine) : reflect i ∈ orthogonalGroup Nine ℝ := by
  rw [mem_orthogonalGroup_iff, reflect,diagonal_transpose,diagonal_mul_diagonal]
  ext j k
  simp only [diagonal_apply,one_apply]
  split_ifs <;> norm_num

def perm (σ : Equiv.Perm Nine) : G := (1 : G).submatrix σ id

theorem permutation (σ : Equiv.Perm Nine) : perm σ ∈ orthogonalGroup Nine ℝ := by
  rw [mem_orthogonalGroup_iff, perm,transpose_submatrix,transpose_one]
  have h := one_submatrix_mul σ (Equiv.refl Nine) ((1 : G).submatrix id σ)
  refine h.trans ?_
  ext i j
  simp [Matrix.one_apply]

end
end PolarHeat.Grassmann
