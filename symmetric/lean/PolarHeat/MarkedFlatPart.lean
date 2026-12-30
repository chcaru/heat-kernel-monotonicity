/-
Isolate the Euclidean factor of a marked product, with the lattice of the pure periods.
-/
import PolarHeat.MarkedOrbit
import PolarHeat.FlatMetricCover

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace MarkedProduct
variable (b : MarkedProduct X Q Λ a)
attribute [local instance] MarkedProduct.metric

abbrev flatPiece (Q : ι → Factor V) (Λ : Submodule ℤ V) : Piece Q Λ :=
  ⟨(curved Q)ᗮ,Or.inl rfl⟩

theorem euclidean (hc : CentralForm Q Λ) :
    let L := periodsIn Λ (curved Q)ᗮ
    ∃ (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Nonempty (b.factor (flatPiece Q Λ) ≃ᵢ Flat L) := by
  obtain ⟨B,_,_,_,_,_,s,q,_⟩ := b.space (flatPiece Q Λ)
  haveI : IsEmpty (Members Q (flatPiece Q Λ).val) := ⟨fun i => by
    have hx : (Q i.1).a ∈ (curved Q)ᗮ := i.2
    exact hc.nonzero i.1 (inner_self_eq_zero.mp
      (hx _ (Submodule.subset_span (Set.mem_range_self i.1))))⟩
  exact q.empty_roots s

end MarkedProduct
end
end PolarHeat.Riemann
