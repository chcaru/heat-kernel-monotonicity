/-
Explicit trace Hessian entries on the centralizer of the middle involution.
-/
import ClassicalGroups.PathDefinite

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


open Complex

theorem tr_A (X : Mat 3) : (P0.val * X * A).trace.re = 2 * alpha X := by
  rw [middle,matrix_A]
  norm_num [Matrix.trace,Fin.sum_univ_three,Matrix.mul_diagonal,Matrix.diagonal_mul,alpha,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  ring

theorem tr_B (hx : Tangent X) : (P0.val * X * B).trace.re = -2 * beta X := by
  have he := hx.sum
  rw [Fin.sum_univ_three] at he
  rw [middle,matrix_B]
  norm_num [Matrix.trace,Fin.sum_univ_three,Matrix.mul_diagonal,Matrix.diagonal_mul,beta,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  linarith

theorem tr_C (hx : Tangent X) : (P0.val * X * C).trace.re = 2 * gamma X := by
  rw [middle]
  norm_num [C,Matrix.trace,Fin.sum_univ_three,Matrix.mul_apply,Matrix.diagonal_mul,gamma,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have he := hx.entry 2 0
  rw [he]
  simp
  ring

theorem tr_D (hx : Tangent X) : (P0.val * X * D).trace.re = 2 * delta X := by
  rw [middle]
  norm_num [D,Matrix.trace,Fin.sum_univ_three,Matrix.mul_apply,Matrix.diagonal_mul,delta,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have he := hx.entry 2 0
  rw [he]
  simp
  ring


theorem tr_normal (hx : Tangent X) (a b c d : ℝ) :
    (P0.val * X * normal a b c d).trace.re =
      2 * (alpha X*a + gamma X*c + delta X*d) - 2 * beta X*b := by
  simp only [normal,mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,tr_A,tr_B hx,tr_C hx,tr_D hx]
  ring

theorem H_normal_right (ht : 0 < t) (hx : Tangent X) (a b c d : ℝ) :
    H t P0 X (normal a b c d) =
      H t P0 A A * (alpha X*a + gamma X*c + delta X*d) + H t P0 B B * (beta X*b) := by
  have he := off_first ht ((MetricHeat.directions 3).sub_mem hx (tangent_block _)) (off_block hx)
    (normal_tangent a b c d)
  rwa [map_sub,_root_.sub_apply,sub_eq_zero,block,H_normal ht] at he
end
end HeatKernel.FirstFoot.Triangle
