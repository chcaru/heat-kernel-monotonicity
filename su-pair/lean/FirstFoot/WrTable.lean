/-
Determinants with the functions and derivative orders both listed in reverse order.
-/
import FirstFoot.CoolUnique

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Table (n : ℕ) := Fin n → Vec n

def det {n : ℕ} (p : Table n) := (Matrix.of p).det
def head {n m : ℕ} (a : Vec m) (B : Fin n → Vec m) : Fin (n+1) → Vec m := Fin.cons a B
def strip {n : ℕ} (a : Vec (n+1)) : Vec n := fun j => a j.succ

variable {n m : ℕ}

@[simp] theorem first (a : Vec m) (B : Fin n → Vec m) : head a B 0 = a :=
  Fin.cons_zero _ _

@[simp] theorem rest (a : Vec m) (B : Fin n → Vec m) (i : Fin n) :
    head a B i.succ = B i := Fin.cons_succ _ _ _

theorem replace (a b : Vec m) (B : Fin n → Vec m) :
    Function.update (head a B) 0 b = head b B := by
  funext i
  cases i using Fin.cases <;> simp

theorem replace_next (a : Vec m) (B : Fin n → Vec m) (i : Fin n) (b : Vec m) :
    Function.update (head a B) i.succ b = head a (Function.update B i b) := by
  funext j
  cases j using Fin.cases
  · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm,first,first]
  · simp [Function.update_apply]

theorem alternate (a b : Vec (n+2)) (B : Fin n → Vec (n+2)) :
    det (head a (head b B)) = -det (head b (head a B)) := by
  let p := head b (head a B)
  let j := (0 : Fin (n+1)).succ
  have hw : (0 : Fin (n+2)) ≠ j := (Fin.succ_ne_zero _).symm
  have he : p ∘ Equiv.swap 0 j = head a (head b B) := by
    funext i
    cases i using Fin.cases
    · simp only [Function.comp_apply,p,j,Equiv.swap_apply_left,first,rest]
    next i =>
      cases i using Fin.cases
      · simp only [Function.comp_apply,p,j,Equiv.swap_apply_right,first,rest]
      next i => simp only [Function.comp_apply,p,j,Equiv.swap_apply_def,
          Fin.succ_ne_zero,Fin.succ_inj,if_false,rest]
  rw [← he]
  exact Matrix.detRowAlternating.map_swap p hw

/-- Cramer's polynomial identity, also at singular matrices. -/
theorem cramer (B : Table n) (x : Vec n) :
    det B • x = ∑ i, det (Function.update B i x) • B i := by
  have h := Matrix.mulVec_cramer (Matrix.of B).transpose x
  rw [Matrix.det_transpose, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum] at h
  simp_rw [Matrix.cramer_transpose_apply] at h
  exact h.symm

end Wronskians

end
end HeatKernel.FirstFoot
