/-
The last simple root is a leaf attached to its predecessor.
-/
import PolarHeat.ExceptionalChecks
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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

def matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := of cartan

theorem symmetric (i j : Fin n) : matrix n i j = matrix n j i := by
  simp only [matrix,of_apply,cartan]
  rw [Bool.or_comm]
  split_ifs <;> grind

theorem prune (n : ℕ) : (matrix (n+1)).submatrix Fin.castSucc Fin.castSucc = matrix n := by
  ext i j
  simp [matrix,cartan]

theorem leaf (hn : 3 ≤ n) (i : Fin (n+1)) :
    matrix (n+2) (Fin.last (n+1)) i.castSucc = if i = Fin.last n then -1 else 0 := by
  simp only [matrix,of_apply,cartan,bond,Fin.ext_iff,Fin.val_last,Fin.val_castSucc,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  split_ifs <;> grind

theorem sign_same (n : ℕ) : (-1:ℤ)^(n+n) = 1 := by rw [← two_mul,pow_mul];norm_num

theorem sign_next (n : ℕ) : (-1:ℤ)^(n+1+n) = -1 := by
  rw [add_right_comm,pow_succ,sign_same,one_mul]

end
end PolarHeat.Exceptional
