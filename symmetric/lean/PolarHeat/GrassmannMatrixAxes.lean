/-
Split the ambient real space as three distinguished directions and their orthogonal complement.
-/
import PolarHeat.PlaneCommutators

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

abbrev Row (s : ℕ) := Fin 3 ⊕ Fin s
abbrev Index (s : ℕ) := Fin 3 ⊕ Row s
abbrev Space (s : ℕ) := EuclideanSpace ℝ (Index s)
abbrev Full (s : ℕ) := Matrix (Index s) (Index s) ℝ
abbrev Tangent (s : ℕ) := Matrix (Row s) (Fin 3) ℝ
abbrev Frame (s : ℕ) := Matrix (Index s) (Fin 3) ℝ

def horizontal (p : Row s) (i : Fin 3) : Full s := turn (.inl i) (.inr p)
def row (p q : Row s) : Full s := turn (.inr p) (.inr q)
def column (s : ℕ) (i j : Fin 3) : Full s := turn (.inl i) (.inl j)

lemma horizontal_bracket (p q : Row s) (i j : Fin 3) :
    ⁅horizontal p i,horizontal q j⁆ =
      (if i = j then row p q else 0) + (if p = q then column s i j else 0) := by
  have he : turn (.inl j : Index s) (.inl i) = -column s i j := turn_flip _ _
  simp [horizontal,turn_bracket,he,row]
  split <;> simp

end ThreePlane
end
end PolarHeat
