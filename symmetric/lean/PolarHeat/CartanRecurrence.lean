/-
Expansion at the last node gives the rank recurrence for the determinant.
-/
import PolarHeat.CartanCofactor

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Matrix

theorem trunk (hn : 3 ≤ n) : (matrix (n+2)).det =
    2 * (matrix (n+1)).det - (matrix n).det := by
  have e : matrix (n+2) (Fin.last (n+1)) (Fin.last (n+1)) = 2 := by simp [matrix,cartan]
  rw [det_succ_row _ (Fin.last (n+1)),Fin.sum_univ_castSucc,e]
  simp only [leaf hn,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq',mem_univ,if_true,
    Fin.succAbove_last,prune,Fin.val_castSucc,Fin.val_last,sign_same,sign_next]
  rw [← side,side_det hn]
  ring

theorem seed_three : (matrix 3).det = 6 := by
  rw [det_fin_three]; decide +kernel

theorem seed_four : (matrix 4).det = 5 := by
  rw [det_succ_row_zero]
  simp only [det_fin_three]
  decide +kernel

theorem determinant (n : ℕ) : (matrix (n+3)).det = 6 - n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using seed_three
  | one => simpa using seed_four
  | more n ih jh =>
    rw [show n+2+3 = n+3+2 by omega,trunk (by omega), ih]
    rw [show n+3+1 = n+1+3 by omega,jh]
    push_cast
    ring

end
end PolarHeat.Exceptional
