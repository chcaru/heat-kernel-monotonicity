/-
Diagonal tangent blocks and their two-plane actions.
-/
import PolarHeat.RotationColumn

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

def axes (s : ℕ) (z : Fin 3 → ℝ) : Tangent s :=
  Matrix.of fun p i => if p = .inl i then z i else 0

abbrev top (s : ℕ) (i : Fin 3) : Index s := .inl i
abbrev bottom (s : ℕ) (i : Fin 3) : Index s := .inr (.inl i)

lemma act_top (s : ℕ) (z : Fin 3 → ℝ) (i : Fin 3) :
    oper (Index s) (block (axes s z)) (unit (top s i)) = z i • unit (bottom s i) := by
  ext (a|a)
  · rw [oper_apply];simp [top,bottom,block,unit_apply]
  rw [oper_apply]
  simp [top,bottom,block,axes,unit_apply]

lemma act_bottom (s : ℕ) (z : Fin 3 → ℝ) (i : Fin 3) :
    oper (Index s) (block (axes s z)) (unit (bottom s i)) = -(z i • unit (top s i)) := by
  ext (a|a)
  · rw [oper_apply]
    simp [top,bottom,block,axes,unit_apply]
    split_ifs with h g <;> simp_all
  rw [oper_apply];simp [top,bottom,block,unit_apply]

end ThreePlane
end
end PolarHeat
