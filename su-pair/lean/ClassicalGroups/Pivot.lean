/-
The elementary determinant step over a commutative ring. The candidate pivot inverse is checked.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

variable {R : Type} [CommRing R]

def clear (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (f : Fin (n+1) → R)
    (s : Finset (Fin (n+1))) := Matrix.of fun i j =>
  A i j + if j ∈ s then f j * A i 0 else 0

theorem clear_eq (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (f : Fin (n+1) → R)
    (s : Finset (Fin (n+1))) (hs : 0 ∉ s) : (clear A f s).det = A.det := by
  induction s using Finset.induction_on with
  | empty => simp [clear];rfl
  | @insert j s hj ih =>
    have hz : 0 ∉ s := fun e => hs (mem_insert_of_mem e)
    have hn : j ≠ 0 := by rintro rfl;exact hs (mem_insert_self _ _)
    rw [← ih hz,← Matrix.det_updateCol_add_smul_self (clear A f s) hn (f j)]
    congr 1
    ext a b
    by_cases h : b = j
    · subst b;simp [clear,hz,hj]
    simp [clear,h]

theorem pivot (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (b : R) (hb : A 0 0 * b = 1) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 * (b * A 0 j.succ)).det := by
  let f := fun j => -(b * A 0 j)
  let D := clear A f (univ.erase 0)
  calc
    A.det = D.det := (clear_eq A f _ (notMem_erase _ _)).symm
    _ = _ := by
      rw [Matrix.det_succ_row_zero, sum_eq_single_of_mem 0 (mem_univ _)]
      · rw [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
        have h0 : D 0 0 = A 0 0 := by simp [D,clear]
        rw [h0]
        congr 2
        ext i j
        simp [D,clear,f]
        ring
      intro j _ hj
      have hz : D 0 j = 0 := by
        simp [D,clear,hj,f]
        linear_combination -(A 0 j) * hb
      rw [hz,mul_zero,zero_mul]
end
end HeatKernel.FirstFoot.CentralCheck
