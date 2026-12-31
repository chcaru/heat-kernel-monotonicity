/-
The quotient of a listed lattice is a finite metric product of the individual flat tori in Theorem 1.1.
-/
import PolarHeat.FlatBlockFactors
import PolarHeat.FiniteMetricFactors

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {L : Submodule ℤ V} {S : ι → Submodule ℤ V}

theorem factors [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : FlatList L) : Factors Single (Flat L) := by
  obtain ⟨κ,k,T,p⟩ := family h
  letI : ∀ i, DiscreteTopology (T i) := fun i => discrete_subperiod (p.le i)
  letI : ∀ i, DiscreteTopology (group (T i)) := fun i => periodsIn_discrete _
  obtain ⟨e⟩ := p.products
  exact ⟨κ,k,_,_,e,fun i => single (p.block i)⟩
end FlatBlocks
end
end PolarHeat
