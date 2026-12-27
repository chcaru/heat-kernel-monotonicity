/-
Newton interpolation without division. Multiplication by the variable
acts on node evaluations by a bidiagonal matrix, also at coincidences.
-/
import FirstFoot.WeylPeriodic

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix
open Turns (Mat)

def nodes (u : Vec n) : Mat n :=
  Matrix.of fun i j => ∏ l ∈ Ioi i, (zeta (u j) - zeta (u l))

def stepMatrix (u : Vec n) : Mat n :=
  Matrix.diagonal (zeta ∘ u) + Matrix.of fun i j => if j.val + 1 = i.val then 1 else 0

theorem nodes_det (u : Vec n) : (nodes u).det = delta u := by
  let D := Matrix.of fun i j => oscillation (staircase n i) (u j)
  have he : nodes u = basis (zeta ∘ u) * D := by
    ext i j : 1
    rw [Matrix.mul_apply]
    simpa only [D,Matrix.of_apply,nodes,rowPoly] using congrFun (row_expansion u i) (u j)
  rw [he,Matrix.det_mul,det_basis,one_mul]
  rfl

theorem prev_nodes (u : Vec n) (i j : Fin n) :
    (∑ k : Fin n, (if k.val + 1 = i.val then (1:ℂ) else 0) * nodes u k j) =
      (zeta (u j) - zeta (u i)) * nodes u i j := by
  by_cases hi : i.val = 0
  · have hm : j ∈ insert i (Ioi i) := by simp; omega
    simp only [hi,Nat.succ_ne_zero,Nat.add_one,if_false,zero_mul,sum_const_zero,nodes,
      Matrix.of_apply]
    rw [← prod_insert (f := fun l => zeta (u j) - zeta (u l)) notMem_Ioi_self]
    exact (prod_eq_zero hm (sub_self _)).symm
  let k : Fin n := ⟨i.val-1,by omega⟩
  have hk : k.val + 1 = i.val := by change i.val-1+1=i.val; omega
  have he : Ioi k = insert i (Ioi i) := by
    ext l
    simp
    omega
  rw [sum_eq_single k,if_pos hk,one_mul,nodes,Matrix.of_apply,he,
    prod_insert notMem_Ioi_self]
  · rfl
  · intro l _ hl
    rw [if_neg (by omega : ¬ l.val + 1 = i.val),zero_mul]
  · simp

theorem step_nodes (u : Vec n) : stepMatrix u * nodes u = nodes u * Matrix.diagonal (zeta ∘ u) := by
  rw [stepMatrix,add_mul]
  ext i j : 1
  rw [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.mul_apply]
  simp only [Function.comp_apply,Matrix.of_apply,prev_nodes]
  ring

theorem step_row (u : Vec n) (k : ℕ) (i j : Fin n) :
    (stepMatrix u ^ k * nodes u) i j = zeta (u j)^k * nodes u i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc,step_nodes,← mul_assoc,Matrix.mul_diagonal,ih,pow_succ]
    simp only [Function.comp_apply]
    ring

end
end HeatKernel.FirstFoot.Weyl
