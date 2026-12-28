/-
Elementary centralizer symmetries separate the two toral axes from the two remaining normal directions.
-/
import ClassicalGroups.PauliAxes

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

open Complex (I)

def flip : Mat 3 := Matrix.diagonal ![-1,1,1]
def exchange : Mat 3 := !![0,0,1;0,1,0;1,0,0]

theorem flip_unitary : flip ∈ unitary (Mat 3) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flip,Matrix.diagonal_mul,Matrix.star_apply,Matrix.diagonal_apply,Matrix.one_apply]

theorem exchange_unitary : exchange ∈ unitary (Mat 3) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exchange,Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,
      Fin.sum_univ_three,Matrix.cons_val_two]

theorem ab_zero (ht : 0 < t) : H t P0 A B = 0 := by
  rw [H_sym ht]
  apply mix_one (U := ⟨exchange,exchange_unitary⟩) ht
  · rw [middle]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exchange,Matrix.mul_diagonal,Matrix.diagonal_mul]
  · rw [matrix_B]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exchange,Matrix.mul_diagonal,Matrix.diagonal_mul]
  · rw [matrix_A,mul_neg]
    ext i j
    simp only [Matrix.neg_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> norm_num [exchange]

theorem flip_mixed (ht : 0 < t) (hx : X=A ∨ X=B) (hy : Y=C ∨ Y=D) :
    H t P0 X Y = 0 := by
  apply mix_one (U := ⟨flip,flip_unitary⟩) ht
  · rw [middle]
    change _ * flip = flip * _
    rw [flip,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  · change _ * flip = flip * _
    rcases hx with rfl|rfl <;>
      simp only [flip,matrix_A,matrix_B,Matrix.diagonal_mul_diagonal,mul_comm]
  · change _ * flip = flip * _
    rw [mul_neg]
    rcases hy with rfl|rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [flip,C,D,Matrix.mul_diagonal,Matrix.diagonal_mul]
end
end HeatKernel.FirstFoot.Triangle
