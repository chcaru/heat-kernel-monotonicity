/-
The standard off-diagonal rotation blocks have the intrinsic row and column triple product.
-/
import PolarHeat.GrassmannMatrixAxes

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

lemma row_bracket (p q l : Row s) (k : Fin 3) :
    ⁅row p q,horizontal l k⁆ = (if p = l then horizontal q k else 0) -
      (if q = l then horizontal p k else 0) := by
  simp [row,horizontal,turn_bracket]

lemma column_bracket (l : Row s) (i j k : Fin 3) :
    ⁅column s i j,horizontal l k⁆ = (if i = k then horizontal l j else 0) -
      (if j = k then horizontal l i else 0) := by
  simp [column,horizontal,turn_bracket]

theorem matrix_triple (p q l : Row s) (i j k : Fin 3) :
    ⁅⁅horizontal p i,horizontal q j⁆,horizontal l k⁆ =
      (if i = j then (if p = l then horizontal q k else 0) -
        (if q = l then horizontal p k else 0) else 0) +
      (if p = q then (if i = k then horizontal l j else 0) -
        (if j = k then horizontal l i else 0) else 0) := by
  rw [horizontal_bracket,Bracket.add_left]
  by_cases h : i = j <;> by_cases g : p = q <;>
    simp only [h,g,if_true,if_false,Bracket.zero_left,row_bracket,column_bracket]

end ThreePlane
end
end PolarHeat
