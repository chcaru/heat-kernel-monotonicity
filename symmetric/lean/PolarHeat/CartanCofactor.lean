/-
The off-diagonal cofactor at the leaf reduces to the diagram two sizes smaller.
-/
import PolarHeat.CartanLeaf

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

def side (n : ℕ) := (matrix (n+2)).submatrix Fin.castSucc (Fin.last n).castSucc.succAbove

theorem chop (n : ℕ) : (side n).submatrix Fin.castSucc Fin.castSucc = matrix n := by
  ext i j
  have he := Fin.succAbove_of_castSucc_lt (Fin.last n).castSucc j.castSucc
    (Fin.castSucc_lt_castSucc_iff.mpr j.castSucc_lt_last)
  simp only [side,submatrix_apply,he]
  exact congrFun (congrFun (prune (n+1)) i.castSucc) j.castSucc |>.trans
    (congrFun (congrFun (prune n) i) j)

theorem side_det (hn : 3 ≤ n) : (side n).det = -(matrix n).det := by
  have he (i) : side n i (Fin.last n) = if i = Fin.last n then -1 else 0 := by
    rw [side,submatrix_apply,Fin.succAbove_castSucc_self, symmetric]
    exact leaf hn _
  rw [det_succ_column _ (Fin.last n),Fin.sum_univ_castSucc]
  simp only [he,if_true,if_neg (Fin.castSucc_ne_last _),mul_zero,zero_mul,sum_const_zero,
    zero_add,Fin.val_last,sign_same,one_mul,Fin.succAbove_last,chop]
  ring

end
end PolarHeat.Exceptional
