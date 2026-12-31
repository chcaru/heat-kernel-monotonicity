/-
The flat torus obtained from a single orthogonal block.
-/
import PolarHeat.FlatBlockRestriction
import PolarHeat.FlatBlockQuotient

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {L : Submodule ℤ V} {S : ι → Submodule ℤ V}

def Single (X : Type) [MetricSpace X] :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (A : Submodule ℤ E) (_ : DiscreteTopology A)
    (_ : IsZLattice ℝ A), Block A ∧ Nonempty (X ≃ᵢ Flat A)

theorem intrinsic (b : Block L) : Block (group L) := by
  apply restrict _ b
  rw [group,periodsIn,Submodule.map_comap_eq_self]
  intro x hx
  exact ⟨⟨x,Submodule.subset_span hx⟩,rfl⟩

theorem single [FiniteDimensional ℝ V] [DiscreteTopology L] [DiscreteTopology (group L)] (b : Block L) :
    Single (Flat (group L)) :=
  ⟨hull L,inferInstance,inferInstance,inferInstance,group L,inferInstance,hull_full L,
    intrinsic b,⟨IsometryEquiv.refl _⟩⟩
end FlatBlocks
end
end PolarHeat
