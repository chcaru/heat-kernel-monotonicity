/-
Flat factors are classified by their period geometry alone.
-/
import PolarHeat.FlatIntrinsic
import PolarHeat.Canonical

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


/-- A genuine isometry to a quotient equipped with its quotient norm. -/
def FlatPiece (X : Type) [MetricSpace X] :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (L : Submodule ℤ V) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), FlatList L ∧ Nonempty (X ≃ᵢ Flat L)

variable {X : Type} [MetricSpace X] [Nonempty X] [CompactSpace X]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

theorem flat_dichotomy (e : X ≃ᵢ Flat L) : Dichotomy X (FlatList L) := by
  letI := borel (Flat L)
  haveI : BorelSpace (Flat L) := ⟨rfl⟩
  obtain ⟨F,h,-⟩ := FlatLaw.exists_intrinsic L
  exact Dichotomy.transfer e ⟨F,h,FlatLaw.classify L h⟩

theorem FlatPiece.order (h : FlatPiece X) : Dichotomy X True := by
  obtain ⟨E,_,_,_,M,_,_,hm,⟨e⟩⟩ := h
  simpa only [hm] using flat_dichotomy e
end
end PolarHeat
