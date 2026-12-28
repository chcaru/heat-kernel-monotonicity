/-
Turn the confluent determinant into a power series in the separated coordinate.
-/
import ClassicalGroups.EdgeShift

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


def changeOf (m : ℕ) (T D : ℝ) :=
  Matrix.of fun i j : Fin (m+1) =>
    if i = 0 then (if j = 0 then exp (T*D^2) else 0)
    else if j = 0 then 0 else U T (index m i) (index m j)

theorem change_det (m : ℕ) (T D : ℝ) :
    (changeOf m T D).det = exp (T*D^2) * (factorials m)⁻¹ := by
  rw [Matrix.det_of_lowerTriangular,Fin.prod_univ_succ,factorials,← transform_det m T]
  · rw [Matrix.det_of_lowerTriangular]
    · simp [changeOf,index,transform]
    intro i j hij
    change i.val < j.val at hij
    exact U_lower (by unfold consecutive;omega) T
  intro i j hij
  change i.val < j.val at hij
  have hj : j ≠ 0 := by rintro rfl; simp at hij
  cases i using Fin.cases with
  | zero => simp [changeOf,hj]
  | succ i =>
    cases j using Fin.cases with
    | zero => contradiction
    | succ j =>
      simp only [changeOf,index,Matrix.of_apply,Fin.succ_ne_zero,if_false,Fin.cons_succ]
      exact U_lower (by simp only [Fin.val_succ] at hij; unfold consecutive;omega) T

def column (T D : ℝ) (j : Fin (m+1)) (r : ℕ) (k : ℤ) :=
  if j = 0 then ((k:ℝ)+D)^r * exp ((-2*T*k)*D) else B (index m j) r (k:ℝ) T

def openJets (v : Fin (m+1) → ℤ) (T D : ℝ) :=
  Matrix.of fun i j => column T D j (consecutive (m+1) i) (v j)

theorem open_series (i j : Fin (m+1)) (ht : 0 < T) (x D : ℝ) :
    HasSum (fun k : ℤ => exp ((k + raw m D j)*x + -T*k^2) *
      column T D j (consecutive (m+1) i) k)
      ((stripped 0 (index m) (raw m D) T x * changeOf m T D) i j) := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero =>
    simp only [stripped,Matrix.of_apply,raw,split,Fin.cons_zero,index,changeOf,if_true,
      Fin.succ_ne_zero,if_false,mul_zero,sum_const_zero,add_zero]
    refine ((entry_sum 0 0 _ ht D x).mul_right (exp (T*D^2))).congr_fun fun k => ?_
    simp [column,weight,wave,entry]
    rw [show (k + D)*x + -(T*k^2) = ((k:ℝ) + D)*x + -(T*((k:ℝ)+D)^2) + T*D^2 - -(2*T*k*D) by ring]
    rw [exp_sub,exp_add,exp_add]
    field_simp
  | succ j =>
    simp only [stripped,Matrix.of_apply,raw,split,Fin.cons_succ,index,changeOf,if_true,
      Fin.succ_ne_zero,if_false,mul_zero,zero_add,add_zero,column]
    exact column_series (index_lt j) _ ht _


theorem bank_series (m : ℕ) (ht : 0 < T) (x D : ℝ) :
    HasSum (fun v : Fin (m+1) → ℤ => exp (((∑ i, v i:ℤ)+∑ i, raw m D i)*x) *
      (exp (-T*cost v) * (openJets v T D).det))
      ((moments 0 (index m) (raw m D) T x).det * (exp (T*D^2) * (factorials m)⁻¹)) := by
  rw [strip 0 (index_complete m D),← change_det m T D,← Matrix.det_mul]
  refine (Lattice.expand (fun i j => open_series i j ht x D)).congr_fun fun v => ?_
  have h := Matrix.det_mul_row (fun j => exp ((v j+raw m D j)*x + -T*(v j:ℝ)^2))
    (openJets v T D)
  rw [← exp_sum,sum_add_distrib,← sum_mul,← mul_sum,sum_add_distrib,exp_add,mul_assoc,
    ← Int.cast_sum] at h
  exact h.symm

def bank (m : ℕ) (T D : ℝ) (j : ℤ) :=
  ∑' v : Fiber (m+1) j, exp (-T*cost v.val) * (openJets v.val T D).det

theorem bank_expansion (m : ℕ) (ht : 0 < T) (D : ℝ) :
    Expansion 0 (index m) T (raw m D)
      (fun j => bank m T D j * (factorials m / exp (T*D^2))) := by
  intro x
  have he := ((bank_series m ht x D).tsum_fiberwise (fun v => ∑ i, v i)).mul_right
    (factorials m / exp (T*D^2))
  have hp := factorials_pos m
  rw [mul_assoc _ (exp (T*D^2) * (factorials m)⁻¹),
    show exp (T*D^2) * (factorials m)⁻¹ * (factorials m / exp (T*D^2)) = 1 by field_simp,
    mul_one] at he
  refine he.congr_fun fun j => ?_
  rw [← mul_assoc,bank,← tsum_mul_left]
  congr 1
  exact tsum_congr fun v => by rw [v.property]
end
end HeatKernel.FirstFoot.EdgeJets
