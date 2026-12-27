/-
Two determinant identities. A lower bidiagonal matrix subtracts a multiple
of each preceding row. Multilinearity then expands rows of finite sums.
-/
import ClassicalGroups.Newton

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ} {R : Type*} [CommRing R]

def rowDiff (w : Fin r → R) : Matrix (Fin (r+1)) (Fin (r+1)) R :=
  Matrix.of <| Fin.cons (α := fun _ => Fin (r+1) → R) (fun j => if j = 0 then 1 else 0)
    (fun i j => (if j = i.succ then 1 else 0) - (if j = i.castSucc then w i else 0))

theorem det_rowDiff (w : Fin r → R) : (rowDiff w).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · apply prod_eq_one
    intro i _
    cases i using Fin.cases with
    | zero => simp [rowDiff]
    | succ i => simp [rowDiff, (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne']
  · intro i j h
    change i < j at h
    cases i using Fin.cases with
    | zero => simp [rowDiff,h.ne']
    | succ i => simp [rowDiff,h.ne',((show i.castSucc < i.succ from Fin.castSucc_lt_succ).trans h).ne']

theorem rowDiff_first (w : Fin r → R) (A : Matrix (Fin (r+1)) (Fin (r+1)) R)
    (j : Fin (r+1)) : (rowDiff w * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply,rowDiff,ite_mul]

theorem rowDiff_next (w : Fin r → R) (A : Matrix (Fin (r+1)) (Fin (r+1)) R)
    (i : Fin r) (j : Fin (r+1)) :
    (rowDiff w * A) i.succ j = A i.succ j - w i * A i.castSucc j := by
  simp [Matrix.mul_apply,rowDiff,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem det_reduced (w : Fin r → R) (A : Matrix (Fin (r+1)) (Fin (r+1)) R)
    (h : ∀ i : Fin r, w i * A i.castSucc 0 = A i.succ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin r => A i.succ j.succ -
        w i * A i.castSucc j.succ).det := by
  calc
    A.det = (rowDiff w * A).det := by rw [Matrix.det_mul,det_rowDiff,one_mul]
    _ = _ := by
      rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
      simp only [rowDiff_next,h,sub_self,mul_zero,zero_mul,sum_const_zero,add_zero,
        rowDiff_first,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
      congr 2
      ext i j
      exact rowDiff_next w A i j.succ

theorem det_sum_expansion (w : Fin r → ℕ → R) (A : ℕ → Fin r → R)
    (S : Fin r → Finset ℕ) :
    (Matrix.of fun i j => ∑ k ∈ S i, w i k * A k j).det =
    ∑ K ∈ Fintype.piFinset S, (∏ i, w i (K i)) * (Matrix.of (A ∘ K)).det := by
  let d := (Matrix.detRowAlternating (R := R) (n := Fin r)).toMultilinearMap
  have H := d.map_sum_finset (α := fun _ => ℕ) (fun i k => w i k • A k) S
  simp only [d.map_smul_univ,smul_eq_mul] at H
  have e : (fun i j => ∑ k ∈ S i, w i k * A k j) =
      (fun i => ∑ k ∈ S i, w i k • A k) := by
    funext i j
    simp [Finset.sum_apply]
  rw [e]
  exact H
end
end HeatKernel.ClassicalGroups
