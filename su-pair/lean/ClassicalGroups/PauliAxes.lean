/-
An explicit basis for the four-dimensional normal algebra at diag(-1,1,-1).
-/
import ClassicalGroups.HessianConjugacy

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

open Complex (I)

def C : Mat 3 := !![0,0,1; 0,0,0; -1,0,0]
def D : Mat 3 := !![0,0,I; 0,0,0; I,0,0]

theorem matrix_A : A = Matrix.diagonal ![I,0,-I] := by
  apply congrArg Matrix.diagonal
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext i
  fin_cases i <;> norm_num [triple] <;> field_simp

theorem matrix_B : B = Matrix.diagonal ![I,-2*I,I] := by
  apply congrArg Matrix.diagonal
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext i
  fin_cases i <;> norm_num [triple] <;> field_simp

theorem tangent_C : Tangent C := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C,Matrix.star_apply]
  · rw [Matrix.trace,Fin.sum_univ_three]
    change (0:ℂ) + 0 + 0 = 0
    simp

theorem tangent_D : Tangent D := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D,Matrix.star_apply,Complex.star_def]
  · rw [Matrix.trace,Fin.sum_univ_three]
    change (0:ℂ) + 0 + 0 = 0
    simp

theorem cent_A : centralizes P0 A := by
  rw [centralizes,matrix_A,middle,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

theorem cent_B : centralizes P0 B := by
  rw [centralizes,matrix_B,middle,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

theorem cent_C : centralizes P0 C := by
  rw [centralizes,middle]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [C,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem cent_D : centralizes P0 D := by
  rw [centralizes,middle]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [D,Matrix.mul_diagonal,Matrix.diagonal_mul]
end
end HeatKernel.FirstFoot.Triangle
