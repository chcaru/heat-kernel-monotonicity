/-
Integral lines, trace-zero triples and even-sum quadruples in Euclidean coordinates. The dilation squared is r.
-/
import PolarHeat.EvenGrid
import PolarHeat.FlatBlockFactors

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

def sumZero (f : Fin 3 → V) (x : V) : Prop :=
  ∃ z : Fin 3 → ℤ, ∑ i, z i = 0 ∧ ∑ i, z i • f i = x

def sumEven (f : Fin 4 → V) (x : V) : Prop :=
  ∃ z : Fin 4 → ℤ, Even (∑ i, z i) ∧ ∑ i, z i • f i = x

def traceForm (f : Fin 3 → V) (r : ℝ) : Prop :=
  ∀ t : Fin 3 → ℝ, ∑ i, t i = 0 → ‖∑ i, t i • f i‖^2 = r * ∑ i, (t i)^2

def axes (f : Fin 4 → V) (r : ℝ) : Prop :=
  ∀ i j, ⟪f i,f j⟫ = if i = j then r else 0

def Standard (L : Submodule ℤ V) : Prop :=
  (∃ u : V, u ≠ 0 ∧ ∀ v, v ∈ L ↔ ∃ n : ℤ, n • u = v) ∨
  (∃ f : Fin 3 → V, ∃ r > 0, traceForm f r ∧ ∀ v, v ∈ L ↔ sumZero f v) ∨
  (∃ f : Fin 4 → V, ∃ r > 0, axes f r ∧ ∀ v, v ∈ L ↔ sumEven f v)
end FlatBlocks
end
end PolarHeat
