/-
Full rank and discreteness of the pure Euclidean periods, including when either part is zero.
-/
import PolarHeat.UniversalFibre

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CompactModel
variable (m : CompactModel X Q Λ)
attribute [local instance] CompactModel.metric MarkedProduct.metric
attribute [local instance] UniversalLeaf.metric

include m in
theorem pure_lattice :
    ∃ (_ : DiscreteTopology (periodsIn Λ (curved Q)ᗮ)), IsZLattice ℝ (periodsIn Λ (curved Q)ᗮ) := by
  let i : Index Q Λ := ⟨(curved Q)ᗮ,Or.inl rfl⟩
  have he : periodsIn Λ (curved Q)ᗮ = periodsIn (compactPeriods Q Λ) i.val := by
    refine le_antisymm ?_ ?_
    · intro v hv
      exact Submodule.mem_sup_right (show v.val ∈ within Λ (curved Q)ᗮ from ⟨hv,v.2⟩)
    exact fun v hv => (periods_compact m.central).sub hv
  rw [he]
  obtain ⟨B,_,_,_,_,_,s,q,_⟩ := m.factors.space i
  obtain ⟨g,_⟩ := q.presentation s
  haveI := s.compact
  haveI := g.discrete
  exact ⟨g.discrete,g.full⟩

end CompactModel
end
end PolarHeat.Riemann
