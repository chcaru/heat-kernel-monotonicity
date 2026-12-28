/-
Equal positive curvature on the three traceless normal axes.
-/
import ClassicalGroups.MiddleSymmetry

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

open Complex (I)

def turn : Mat 3 := Matrix.diagonal ![-I,1,1]

theorem turn_unitary : turn ∈ unitary (Mat 3) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,Matrix.diagonal_mul,Matrix.star_apply,Matrix.diagonal_apply,
      Matrix.one_apply,Complex.star_def,Complex.I_mul_I]

theorem cd_pair (ht : 0 < t) :
    H t P0 C C = H t P0 D D ∧ H t P0 C D = 0 := by
  let V : unitary (Mat 3) := ⟨turn,turn_unitary⟩
  have h : P0.val * V.val = V.val * P0.val := by
    rw [middle]
    change _ * turn = turn * _
    rw [turn,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have h1 : C * V.val = V.val * D := by
    change _ * turn = turn * _
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [C,D,turn,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.I_mul_I]
  have h2 : D * V.val = V.val * (-C) := by
    rw [mul_neg]
    change _ * turn = -(turn * _)
    ext i j
    simp only [turn,Matrix.neg_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> norm_num [C,D,Complex.I_mul_I]
  refine ⟨diag_transport ht h h1,?_⟩
  have hh := transport ht h h1 h2
  rw [map_neg,H_sym ht P0 D C] at hh
  linarith

def w : ℂ := (1+I)/2

def had : Mat 3 := !![w,0,w; 0,1,0; w,0,-w]

theorem had_unitary : had ∈ unitary (Mat 3) := by
  have hw : w * conj w = 1/2 := by
    norm_num [w,map_ofNat]
    ring_nf
    norm_num [Complex.I_sq]
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  simp only [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_three,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [had,Matrix.cons_val_two,hw]

theorem ad_same (ht : 0 < t) : H t P0 A A = H t P0 D D := by
  apply diag_transport (U := ⟨had,had_unitary⟩) ht
  · rw [middle]
    ext i j
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> norm_num [had]
  · rw [matrix_A]
    change _ * had = had * _
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [had,D,Matrix.cons_val_two,mul_comm]
end
end HeatKernel.FirstFoot.Triangle
