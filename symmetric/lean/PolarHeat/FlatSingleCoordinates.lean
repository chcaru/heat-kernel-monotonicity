/-
Relate the individual flat factors in the Riemannian product to the same three coordinate models.
-/
import PolarHeat.FlatStandardSum

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

theorem single_iff {X : Type} [MetricSpace X] :
    Single X ↔ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (A : Submodule ℤ E) (_ : DiscreteTopology A)
      (_ : IsZLattice ℝ A), Standard A ∧ Nonempty (X ≃ᵢ Flat A) := by
  unfold Single
  simp_rw [standard]
end FlatBlocks
end
end PolarHeat
