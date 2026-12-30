/-
Every factor of the compact product cover admits the indicated simply connected lifted coordinates.
-/
import PolarHeat.FactorAlternatives
import PolarHeat.CompactProductCover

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

abbrev Index (Q : ι → Factor V) (Λ : Submodule ℤ V) := Piece Q (compactPeriods Q Λ)

include m in
theorem separated : Uncoupled Q (compactPeriods Q Λ) := by
  apply le_antisymm _ (periods_compact (by
    obtain ⟨B,_,_,_,_,_,s,q,_⟩ := m.up
    obtain ⟨_,_,_,h,_⟩ := q.presentation s
    exact h.central)).sub
  refine sup_le le_sup_left (le_trans ?_ le_sup_right)
  exact fun _ hy => ⟨Submodule.mem_sup_right hy,hy.2⟩

abbrev Lift (i : Index Q Λ) :=
  UniversalLeaf (m.factors.factor i) (rootsIn Q i.val) (m.factors.flat i)

theorem component (i : Index Q Λ) : Nonempty (m.Lift i) := by
  obtain ⟨B,_,_,_,_,_,s,q,_⟩ := m.up
  obtain ⟨_,_,_,h,_⟩ := q.presentation s
  rcases m.separated.piece h.central i.property with he|⟨j,he⟩
  · haveI : IsEmpty (Members Q i.val) := ⟨fun j => by
      have hx := he.le (show (Q j.1).a ∈ i.val from j.2)
      exact h.central.nonzero j.1 (inner_self_eq_zero.mp
        (hx _ (Submodule.subset_span (Set.mem_range_self j.1))))⟩
    exact (m.factors.space i).flat_leaf
  apply (m.factors.space i).curved_leaf _ (m.separated.periods h.central he)
  rw [he]
  exact connected_block h.central.nonzero j

end CompactModel
end
end PolarHeat.Riemann
