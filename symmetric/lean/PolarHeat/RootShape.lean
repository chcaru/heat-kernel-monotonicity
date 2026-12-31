/-
An unweighted version of Table 1. An entry uses only the set of root vectors, the metric, the period lattice and the covering degree.
-/
import PolarHeat.RankTwoEntry
import PolarHeat.SimplexWeights
import PolarHeat.UnweightedSignedTable
import PolarHeat.FourFromLabels

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

/-- Both signs of each root are included in S. In the three coordinate rows,
the displayed frames are dual to root coordinates. The E diagrams use
the orbit of their simple roots. -/
inductive Shape (S : Set V) : Type
  | low (h : Module.finrank ℝ V ≤ 2)
  | simplex {m : ℕ} {ρ : ℝ} {p : Fin m → V} (d : TypeA.Frame ρ p)
      (e : Differences S ρ p)
  | signed {n : ℕ} {ρ : ℝ} {p : Fin (n+1) → V} (d : ClassicalType.Chart ρ p)
      (e : Signed.Pattern S (rescale ρ ∘ p))
  | four {ρ : ℝ} {p : Fin 4 → V} (d : ClassicalType.Chart (n:=3) ρ p)
      (e : Grid.F4.Pattern S (rescale ρ ∘ p))
  | exceptional {m : ℕ} {ρ : ℝ} {p : Fin m → V} (c : ESeries m)
      (d : Exceptional.Diagram ρ p) (e : EShapes.Pattern S ρ p)

/-- The table as a test of the actual covering degree and periods. -/
def Shape.Listed (k : Shape S) (L : Submodule ℤ V) (degree : ℕ) :=
  match k with
  | .low _ | .four .. => True
  | .simplex (m:=m) _ _ => m = 4 ∧ degree = 2
  | .signed (ρ:=ρ) (p:=p) _ _ => Signed.Positive S ρ p L
  | .exceptional .. => False

end
end PolarHeat.Dynkin
